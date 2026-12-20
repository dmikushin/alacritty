//! The main event loop which performs I/O on the pseudoterminal.

use std::borrow::Cow;
use std::collections::VecDeque;
use std::fmt::{self, Display, Formatter};
use std::fs::File;
use std::io::{self, ErrorKind, Read, Write};
use std::mem;
use std::num::NonZeroUsize;
use std::process::ExitStatus;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, Sender, TryRecvError};
use std::thread::JoinHandle;
use std::time::Instant;

use log::error;
use polling::{Event as PollingEvent, Events, PollMode, Poller};

use crate::event::{self, Event, EventListener, WindowSize};
use crate::sync::FairMutex;
use crate::term::Term;
use crate::{thread, tty};
use vte::ansi;

/// Max bytes to read from the PTY before forced terminal synchronization.
pub(crate) const READ_BUFFER_SIZE: usize = 0x10_0000;

/// Max bytes to read from the PTY while the terminal is locked.
const MAX_LOCKED_READ: usize = u16::MAX as usize;

/// Messages that may be sent to the `EventLoop`.
#[derive(Debug)]
pub enum Msg {
    /// Data that should be written to the PTY.
    Input(Cow<'static, [u8]>),

    /// Indicates that the `EventLoop` should shut down, as Alacritty is shutting down.
    Shutdown,

    /// Instruction to resize the PTY.
    Resize(WindowSize),

    /// The terminal was unfrozen, process the PTY output held while it was frozen.
    Thaw,
}

/// The main event loop.
///
/// Handles all the PTY I/O and runs the PTY parser which updates terminal
/// state.
pub struct EventLoop<T: tty::EventedPty, U: EventListener> {
    poll: Arc<Poller>,
    pty: T,
    rx: PeekableReceiver<Msg>,
    tx: Sender<Msg>,
    terminal: Arc<FairMutex<Term<U>>>,
    event_proxy: U,
    drain_on_exit: bool,
    ref_test: bool,
}

impl<T, U> EventLoop<T, U>
where
    T: tty::EventedPty + event::OnResize + Send + 'static,
    U: EventListener + Send + 'static,
{
    /// Create a new event loop.
    pub fn new(
        terminal: Arc<FairMutex<Term<U>>>,
        event_proxy: U,
        pty: T,
        drain_on_exit: bool,
        ref_test: bool,
    ) -> io::Result<EventLoop<T, U>> {
        let (tx, rx) = mpsc::channel();
        let poll = Poller::new()?.into();
        Ok(EventLoop {
            poll,
            pty,
            tx,
            rx: PeekableReceiver::new(rx),
            terminal,
            event_proxy,
            drain_on_exit,
            ref_test,
        })
    }

    pub fn channel(&self) -> EventLoopSender {
        EventLoopSender { sender: self.tx.clone(), poller: self.poll.clone() }
    }

    /// Drain the channel.
    ///
    /// Returns `false` when a shutdown message was received.
    fn drain_recv_channel(&mut self, state: &mut State) -> bool {
        while let Some(msg) = self.rx.recv() {
            match msg {
                Msg::Input(input) => state.write_list.push_back(input),
                Msg::Resize(window_size) => self.pty.on_resize(window_size),
                Msg::Thaw => state.thawed = true,
                Msg::Shutdown => return false,
            }
        }

        true
    }

    #[inline]
    fn pty_read<X>(
        &mut self,
        state: &mut State,
        buf: &mut [u8],
        mut writer: Option<&mut X>,
    ) -> io::Result<()>
    where
        X: Write,
    {
        // Start with the output held back while the terminal was frozen.
        let mut unprocessed = mem::take(&mut state.held);
        state.frozen = false;
        let mut processed = 0;

        // Reserve the next terminal lock for PTY reading.
        let _terminal_lease = Some(self.terminal.lease());
        let mut terminal = None;

        loop {
            // Read from the PTY.
            match self.pty.reader().read(&mut buf[unprocessed..]) {
                // This is received on Windows/macOS when no more data is readable from the PTY.
                Ok(0) if unprocessed == 0 => break,
                Ok(got) => unprocessed += got,
                Err(err) => match err.kind() {
                    ErrorKind::Interrupted | ErrorKind::WouldBlock => {
                        // Go back to mio if we're caught up on parsing and the PTY would block.
                        if unprocessed == 0 {
                            break;
                        }
                    },
                    // Parse the output read so far before reporting the error, it might have
                    // been held back while the terminal was frozen, before the child hung up.
                    _ if unprocessed > 0 => (),
                    _ => return Err(err),
                },
            }

            // Attempt to lock the terminal.
            let terminal = match &mut terminal {
                Some(terminal) => terminal,
                None => terminal.insert(match self.terminal.try_lock_unfair() {
                    // Force block if we are at the buffer size limit.
                    None if unprocessed >= READ_BUFFER_SIZE => self.terminal.lock_unfair(),
                    None => continue,
                    Some(terminal) => terminal,
                }),
            };

            // Hold the output back without parsing it while the terminal is frozen. Reading
            // stops until the terminal is thawed, so the child blocks once the PTY is full.
            if terminal.frozen {
                state.held = unprocessed;
                state.frozen = true;
                break;
            }

            // Write a copy of the bytes to the ref test file.
            if let Some(writer) = &mut writer {
                writer.write_all(&buf[..unprocessed]).unwrap();
            }

            // Parse the incoming bytes.
            state.parser.advance(&mut **terminal, &buf[..unprocessed]);

            processed += unprocessed;
            unprocessed = 0;

            // Assure we're not blocking the terminal too long unnecessarily.
            if processed >= MAX_LOCKED_READ {
                break;
            }
        }

        // Queue terminal redraw unless all processed bytes were synchronized.
        if state.parser.sync_bytes_count() < processed && processed > 0 {
            self.event_proxy.send_event(Event::Wakeup);
        }

        Ok(())
    }

    #[inline]
    fn pty_write(&mut self, state: &mut State) -> io::Result<()> {
        state.ensure_next();

        'write_many: while let Some(mut current) = state.take_current() {
            'write_one: loop {
                match self.pty.writer().write(current.remaining_bytes()) {
                    Ok(0) => {
                        state.set_current(Some(current));
                        break 'write_many;
                    },
                    Ok(n) => {
                        current.advance(n);
                        if current.finished() {
                            state.goto_next();
                            break 'write_one;
                        }
                    },
                    Err(err) => {
                        state.set_current(Some(current));
                        match err.kind() {
                            ErrorKind::Interrupted | ErrorKind::WouldBlock => break 'write_many,
                            _ => return Err(err),
                        }
                    },
                }
            }
        }

        Ok(())
    }

    pub fn spawn(mut self) -> JoinHandle<(Self, State)> {
        thread::spawn_named("PTY reader", move || {
            let mut state = State::default();
            let mut buf = [0u8; READ_BUFFER_SIZE];

            let poll_opts = PollMode::Level;
            let mut interest = PollingEvent::readable(0);

            // Register TTY through EventedRW interface.
            if let Err(err) = unsafe { self.pty.register(&self.poll, interest, poll_opts) } {
                error!("Event loop registration error: {err}");
                return (self, state);
            }

            let mut registered = true;

            let mut events = Events::with_capacity(NonZeroUsize::new(1024).unwrap());

            let mut pipe = if self.ref_test {
                Some(File::create("./alacritty.recording").expect("create alacritty recording"))
            } else {
                None
            };

            'event_loop: loop {
                // Wakeup the event loop when a synchronized update timeout was reached. A frozen
                // terminal must not be updated, so the timeout is postponed until it is thawed.
                let handler = state.parser.sync_timeout();
                let timeout = handler
                    .sync_timeout()
                    .filter(|_| !state.frozen)
                    .map(|st| st.saturating_duration_since(Instant::now()));

                events.clear();
                if let Err(err) = self.poll.wait(&mut events, timeout) {
                    match err.kind() {
                        ErrorKind::Interrupted => continue,
                        _ => {
                            error!("Event loop polling error: {err}");
                            break 'event_loop;
                        },
                    }
                }

                // Handle synchronized update timeout.
                if events.is_empty() && self.rx.peek().is_none() && !state.frozen {
                    let mut terminal = self.terminal.lock();
                    if terminal.frozen {
                        state.frozen = true;
                    } else {
                        state.parser.stop_sync(&mut *terminal);
                        self.event_proxy.send_event(Event::Wakeup);
                    }
                    continue;
                }

                // Handle channel events, if there are any.
                if !self.drain_recv_channel(&mut state) {
                    break;
                }

                for event in events.iter() {
                    match event.key {
                        tty::PTY_CHILD_EVENT_TOKEN => {
                            if let Some(tty::ChildEvent::Exited(status)) =
                                self.pty.next_child_event()
                            {
                                state.child_exit = Some(status);
                            }
                        },

                        tty::PTY_READ_WRITE_TOKEN => {
                            if event.is_interrupt() {
                                // Don't try to do I/O on a dead PTY.
                                continue;
                            }

                            if event.readable {
                                if let Err(err) = self.pty_read(&mut state, &mut buf, pipe.as_mut())
                                {
                                    // On Linux, a `read` on the master side of a PTY can fail
                                    // with `EIO` if the client side hangs up.  In that case,
                                    // just loop back round for the inevitable `Exited` event.
                                    // This sucks, but checking the process is either racy or
                                    // blocking.
                                    #[cfg(target_os = "linux")]
                                    if err.raw_os_error() == Some(libc::EIO) {
                                        continue;
                                    }

                                    error!("Error reading from PTY in event loop: {err}");
                                    break 'event_loop;
                                }
                            }

                            if event.writable {
                                if let Err(err) = self.pty_write(&mut state) {
                                    error!("Error writing to PTY in event loop: {err}");
                                    break 'event_loop;
                                }
                            }
                        },
                        _ => (),
                    }
                }

                // Process the output held while the terminal was frozen.
                if mem::take(&mut state.thawed) && state.frozen {
                    if let Err(err) = self.pty_read(&mut state, &mut buf, pipe.as_mut()) {
                        // See `EIO` handling of the readable event above.
                        #[cfg(target_os = "linux")]
                        let hangup = err.raw_os_error() == Some(libc::EIO);
                        #[cfg(not(target_os = "linux"))]
                        let hangup = false;

                        if !hangup {
                            error!("Error reading from PTY in event loop: {err}");
                            break 'event_loop;
                        }
                    }
                }

                // Shut down after the child exited, unless the terminal is frozen.
                if let Some(status) = state.child_exit {
                    if self.drain_on_exit {
                        let _ = self.pty_read(&mut state, &mut buf, pipe.as_mut());
                    }

                    // Output is still held until the thaw message arrives, even if the terminal
                    // was unfrozen already.
                    let mut terminal = self.terminal.lock();
                    if state.frozen || terminal.frozen {
                        state.frozen = true;

                        // Stop polling the PTY until the thaw message arrives, since the
                        // hangup of a dead PTY is reported continuously regardless of interest.
                        if registered {
                            let _ = self.pty.deregister(&self.poll);
                            registered = false;
                        }
                    } else {
                        if let Some(status) = status {
                            self.event_proxy.send_event(Event::ChildExit(status));
                        }
                        terminal.exit();
                        drop(terminal);
                        self.event_proxy.send_event(Event::Wakeup);
                        break 'event_loop;
                    }
                }

                // Register read interest unless frozen and write interest if necessary.
                let needs_write = state.needs_write();
                if registered
                    && (needs_write != interest.writable || state.frozen == interest.readable)
                {
                    interest.writable = needs_write;
                    interest.readable = !state.frozen;

                    // Re-register with new interest.
                    self.pty.reregister(&self.poll, interest, poll_opts).unwrap();
                }
            }

            // The evented instances are not dropped here so deregister them explicitly.
            if registered {
                let _ = self.pty.deregister(&self.poll);
            }

            (self, state)
        })
    }
}

/// Helper type which tracks how much of a buffer has been written.
struct Writing {
    source: Cow<'static, [u8]>,
    written: usize,
}

pub struct Notifier(pub EventLoopSender);

impl event::Notify for Notifier {
    fn notify<B>(&self, bytes: B)
    where
        B: Into<Cow<'static, [u8]>>,
    {
        let bytes = bytes.into();
        // Terminal hangs if we send 0 bytes through.
        if bytes.is_empty() {
            return;
        }

        let _ = self.0.send(Msg::Input(bytes));
    }
}

impl event::OnResize for Notifier {
    fn on_resize(&mut self, window_size: WindowSize) {
        let _ = self.0.send(Msg::Resize(window_size));
    }
}

#[derive(Debug)]
pub enum EventLoopSendError {
    /// Error polling the event loop.
    Io(io::Error),

    /// Error sending a message to the event loop.
    Send(mpsc::SendError<Msg>),
}

impl Display for EventLoopSendError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            EventLoopSendError::Io(err) => err.fmt(f),
            EventLoopSendError::Send(err) => err.fmt(f),
        }
    }
}

impl std::error::Error for EventLoopSendError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            EventLoopSendError::Io(err) => err.source(),
            EventLoopSendError::Send(err) => err.source(),
        }
    }
}

#[derive(Clone)]
pub struct EventLoopSender {
    sender: Sender<Msg>,
    poller: Arc<Poller>,
}

impl EventLoopSender {
    pub fn send(&self, msg: Msg) -> Result<(), EventLoopSendError> {
        self.sender.send(msg).map_err(EventLoopSendError::Send)?;
        self.poller.notify().map_err(EventLoopSendError::Io)
    }
}

/// All of the mutable state needed to run the event loop.
///
/// Contains list of items to write, current write state, etc. Anything that
/// would otherwise be mutated on the `EventLoop` goes here.
#[derive(Default)]
pub struct State {
    write_list: VecDeque<Cow<'static, [u8]>>,
    writing: Option<Writing>,
    parser: ansi::Processor,

    /// The terminal was found frozen, PTY reading is suspended until it is thawed.
    frozen: bool,

    /// A thaw was requested through [`Msg::Thaw`].
    thawed: bool,

    /// Number of bytes at the start of the read buffer held back while the terminal is frozen.
    held: usize,

    /// Child exit, postponed while the terminal is frozen.
    child_exit: Option<Option<ExitStatus>>,
}

impl State {
    #[inline]
    fn ensure_next(&mut self) {
        if self.writing.is_none() {
            self.goto_next();
        }
    }

    #[inline]
    fn goto_next(&mut self) {
        self.writing = self.write_list.pop_front().map(Writing::new);
    }

    #[inline]
    fn take_current(&mut self) -> Option<Writing> {
        self.writing.take()
    }

    #[inline]
    fn needs_write(&self) -> bool {
        self.writing.is_some() || !self.write_list.is_empty()
    }

    #[inline]
    fn set_current(&mut self, new: Option<Writing>) {
        self.writing = new;
    }
}

impl Writing {
    #[inline]
    fn new(c: Cow<'static, [u8]>) -> Writing {
        Writing { source: c, written: 0 }
    }

    #[inline]
    fn advance(&mut self, n: usize) {
        self.written += n;
    }

    #[inline]
    fn remaining_bytes(&self) -> &[u8] {
        &self.source[self.written..]
    }

    #[inline]
    fn finished(&self) -> bool {
        self.written >= self.source.len()
    }
}

struct PeekableReceiver<T> {
    rx: Receiver<T>,
    peeked: Option<T>,
}

impl<T> PeekableReceiver<T> {
    fn new(rx: Receiver<T>) -> Self {
        Self { rx, peeked: None }
    }

    fn peek(&mut self) -> Option<&T> {
        if self.peeked.is_none() {
            self.peeked = self.rx.try_recv().ok();
        }

        self.peeked.as_ref()
    }

    fn recv(&mut self) -> Option<T> {
        if self.peeked.is_some() {
            self.peeked.take()
        } else {
            match self.rx.try_recv() {
                Err(TryRecvError::Disconnected) => panic!("event loop channel closed"),
                res => res.ok(),
            }
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::path::Path;
    use std::thread::sleep;
    use std::time::Duration;

    use super::*;
    use crate::event::VoidListener;
    use crate::grid::Dimensions;
    use crate::index::{Column, Line, Point, Side};
    use crate::selection::{Selection, SelectionType};
    use crate::term::Config;
    use crate::term::test::TermSize;
    use crate::tty::{Options, Shell};

    const SELECTED: &str = "SSSSS";

    /// Run `script` on a PTY of a terminal holding the selection [`SELECTED`] on its first line.
    fn spawn(
        script: &str,
        frozen: bool,
    ) -> (Arc<FairMutex<Term<VoidListener>>>, EventLoopSender, JoinHandle<impl Sized>) {
        let size = TermSize::new(20, 5);
        let mut term = Term::new(Config::default(), &size, VoidListener);
        for column in 0..SELECTED.len() {
            term.grid_mut()[Line(0)][Column(column)].c = 'S';
        }
        let start = Point::new(Line(0), Column(0));
        let mut selection = Selection::new(SelectionType::Simple, start, Side::Left);
        selection.update(Point::new(Line(0), Column(SELECTED.len() - 1)), Side::Right);
        term.selection = Some(selection);
        term.frozen = frozen;
        let term = Arc::new(FairMutex::new(term));

        let shell = Shell::new("sh".into(), vec!["-c".into(), script.into()]);
        let options = Options { shell: Some(shell), ..Default::default() };
        let window_size = WindowSize { num_lines: 5, num_cols: 20, cell_width: 1, cell_height: 1 };
        let pty = tty::new(&options, window_size, 0).unwrap();
        let event_loop = EventLoop::new(term.clone(), VoidListener, pty, false, false).unwrap();
        let sender = event_loop.channel();
        (term, sender, event_loop.spawn())
    }

    /// Text of the first terminal line.
    fn first_line(term: &Term<VoidListener>) -> String {
        let last = Point::new(Line(0), term.last_column());
        term.bounds_to_string(Point::new(Line(0), Column(0)), last).trim_end().into()
    }

    /// Selected text, which is unchanged exactly when the selection survived untouched.
    fn selected(term: &Term<VoidListener>) -> Option<String> {
        term.selection_to_string()
    }

    /// Wait until `done` holds for the terminal, failing after a few seconds.
    fn wait_for(term: &FairMutex<Term<VoidListener>>, done: impl Fn(&Term<VoidListener>) -> bool) {
        for _ in 0..5000 {
            if done(&term.lock()) {
                return;
            }
            sleep(Duration::from_millis(1));
        }
        panic!("terminal never reached the expected state");
    }

    fn thaw(term: &FairMutex<Term<VoidListener>>, sender: &EventLoopSender) {
        term.lock().frozen = false;
        sender.send(Msg::Thaw).unwrap();
    }

    #[test]
    fn frozen_terminal_ignores_output_flood() {
        // Every iteration clears the screen, which drops any selection.
        let (term, sender, _thread) =
            spawn("while :; do printf '\\033[2J\\033[Hflood'; done", true);

        sleep(Duration::from_millis(500));
        {
            let term = term.lock();
            assert_eq!(selected(&term).as_deref(), Some(SELECTED));
            assert_eq!(first_line(&term), SELECTED);
        }

        // Thawing applies the held output, proving it would have destroyed the selection.
        thaw(&term, &sender);
        wait_for(&term, |term| first_line(term).starts_with("flood"));
        assert_eq!(selected(&term.lock()), None);
        sender.send(Msg::Shutdown).unwrap();
    }

    #[test]
    fn frozen_terminal_postpones_synchronized_update_timeout() {
        // The synchronized update is never ended, so only its timeout can apply the clear.
        let script = "printf 'ready\\033[?2026h\\033[2J'; sleep 5";
        let (term, sender, _thread) = spawn(script, false);

        // Freeze as soon as the parser consumed the output, well before the sync timeout.
        wait_for(&term, |term| first_line(term) == "ready");
        term.lock().frozen = true;

        sleep(Duration::from_millis(1000));
        assert_eq!(selected(&term.lock()).as_deref(), Some("ready"));

        thaw(&term, &sender);
        wait_for(&term, |term| first_line(term).is_empty());
        assert_eq!(selected(&term.lock()), None);
        sender.send(Msg::Shutdown).unwrap();
    }

    // Relies on `/proc` to observe the child being reaped.
    #[cfg(target_os = "linux")]
    #[test]
    fn frozen_terminal_postpones_child_exit() {
        let pid_file =
            std::env::temp_dir().join(format!("alacritty-frozen-{}", std::process::id()));
        let script = format!("echo $$ > {}; printf '\\033[2J\\033[Hbye'", pid_file.display());
        let (term, sender, thread) = spawn(&script, true);

        // The child is gone from `/proc` only once the event loop has reaped it.
        let mut pid = String::new();
        for _ in 0..5000 {
            pid = std::fs::read_to_string(&pid_file).unwrap_or_default();
            if pid.ends_with('\n') && !Path::new(&format!("/proc/{}", pid.trim())).exists() {
                break;
            }
            sleep(Duration::from_millis(1));
        }
        std::fs::remove_file(&pid_file).unwrap();
        assert!(!Path::new(&format!("/proc/{}", pid.trim())).exists(), "child was not reaped");

        sleep(Duration::from_millis(100));
        assert!(!thread.is_finished(), "event loop shut down a frozen terminal");
        {
            let term = term.lock();
            assert_eq!(selected(&term).as_deref(), Some(SELECTED));
            assert_eq!(first_line(&term), SELECTED);
        }

        // The output held back before the exit is not lost on thaw, even when the event loop
        // wakes up between unfreezing the terminal and the arrival of the thaw message.
        term.lock().frozen = false;
        let window_size = WindowSize { num_lines: 5, num_cols: 20, cell_width: 1, cell_height: 1 };
        sender.send(Msg::Resize(window_size)).unwrap();
        sleep(Duration::from_millis(100));
        sender.send(Msg::Thaw).unwrap();
        for _ in 0..5000 {
            if thread.is_finished() {
                break;
            }
            sleep(Duration::from_millis(1));
        }
        assert!(thread.is_finished(), "event loop did not shut down after thaw");
        assert_eq!(first_line(&term.lock()), "bye");
    }
}
