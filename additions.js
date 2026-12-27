// Everything added to the original page. The original drawing code still does the drawing:
// the functions here hand it a list, then add to what it drew.
//
// Each change has a switch. true is on, false is off, and nothing saved is lost either way.
const SWITCHES = {
  room: true,     // the page leaves space for the Quest Log
  small: true,    // smaller cards and rows
  add: true,      // add a whole list of topics at once, with your own Systems
  kept: true,     // finished work stays on its calendar day
  beside: true,   // a day opens next to the month
  manage: true,   // tick many topics, then Finish, Pause or Delete
  graph: true,    // the Progress Graph tab
  float: true,    // the Quest Log in its own window on the desktop
  phone: true,    // phone and tablet layout
  limit: false,   // a daily limit for reviews
  shaky: false,   // a Shaky button that brings a topic back tomorrow
  start: false,   // a Start button that goes one topic at a time
  exam: false     // reviews move before an exam
};
const Page = (() => {
  const F = SWITCHES;
  const SYSTEMS = ['Pathology', 'Pharmacology', 'Physiology', 'Anatomy'];
  const logWindow = new URLSearchParams(location.search).has('log');         // this page is only the small Quest Log window
  const root = document.documentElement;
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)];
  const make = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; };
  const calm = () => matchMedia('(prefers-reduced-motion: reduce)').matches;
  const own = { renderTodayQueue, renderQuestHUD, renderMasterTable, renderCalendar, renderCalendarAgenda, switchTab,
    completeUnit: window.completeUnit, undoCompleteUnit: window.undoCompleteUnit, deleteUnit: window.deleteUnit };

  let past = [];            // everything finished, with its day: {key, day, kind, id, title, system, stage, about}
  let away = [];            // topics put away with Finish
  let limit = 15, picked = new Set(), shelf = 'active', lastTick = null, before = null, tab = 'today';

  /* ---------- dates ---------- */
  const today = () => getTodayDateString();
  const gapOf = u => INTERVALS[Math.min(u.stage, INTERVALS.length - 1)];
  const dueOf = u => u.dueOn || formatDate(getNextReviewDate(u.lastDate, u.stage));
  const nice = (day, long) => new Date(day + 'T12:00:00').toLocaleDateString('en-US', long ? { weekday: 'long' } : { month: 'long', day: 'numeric' });
  const between = (a, b) => Math.round((new Date(b + 'T12:00:00') - new Date(a + 'T12:00:00')) / 864e5);
  const onDay = (u, day) => ({ ...u, dueOn: undefined, lastDate: shiftDateByDays(day, -gapOf(u)) });   // same topic, drawn on another day
  const examFor = u => calendarEvents.filter(e => e.exam && (e.exam === 'All systems' || e.exam === u.system) && e.date > today()).map(e => e.date).sort()[0];

  // Which day each review lands on, after the exam rule and the daily limit
  function plan() {
    const now = today(), list = units.filter(u => !u.pausedAt), days = new Map(list.map(u => [u.id, dueOf(u)])), moved = new Set();
    if (F.exam) {
      const load = {};
      days.forEach(d => { load[d] = (load[d] || 0) + 1; });
      list.forEach(u => {
        const x = examFor(u), d = days.get(u.id);
        if (!x || d < x) return;
        let best = null;
        for (let k = 1; k <= 10; k++) {
          const c = shiftDateByDays(x, -k);
          if (c <= now || c <= u.lastDate) break;
          if (!best || (load[c] || 0) < (load[best] || 0)) best = c;
        }
        if (best) { load[d]--; load[best] = (load[best] || 0) + 1; days.set(u.id, best); moved.add(u.id); }
      });
    }
    const out = { days, moved, today: list.filter(u => days.get(u.id) <= now), waiting: 0, caught: now };
    if (!F.limit) return out;
    const landed = new Map(), done = dailyCompletedReviews.reviews.length;
    let pool = [], first = null;
    for (let i = 0, d = now; i < 200; i++, d = shiftDateByDays(d, 1)) {
      list.forEach(u => { if (i ? days.get(u.id) === d : days.get(u.id) <= d) pool.push(u); });
      const soon = u => { const x = examFor(u); return x && between(d, x) <= 7 ? 0 : 1; };
      const late = u => between(dueOf(u), d) / gapOf(u);                      // least late for its gap goes first
      pool.sort((a, b) => soon(a) - soon(b) || late(a) - late(b) || gapOf(a) - gapOf(b));
      const fit = pool.splice(0, Math.max(0, limit - (i ? 0 : done)));
      fit.forEach(u => landed.set(u.id, d));
      if (!i) { out.today = fit; out.waiting = pool.length; }
      if (!pool.length && !first) first = d;
    }
    out.days = landed; out.caught = first || now;
    return out;
  }
  let byKey = false; addEventListener('keydown', () => { byKey = true; }, true); addEventListener('pointerdown', () => { byKey = false; }, true);
  function stay(box, draw) {
    const el = document.activeElement, all = () => [...box.querySelectorAll('button, input')], i = byKey && box.contains(el) ? all().indexOf(el) : -1; draw();
    if (i >= 0 && !document.activeElement?.closest?.('#' + box.id)) { const now = all(); now[Math.min(i, now.length - 1)]?.focus({ preventScroll: true }); }
  }
  function withUnits(list, draw) { const keep = units; units = list; try { draw(); } finally { units = keep; } }

  /* ---------- undo ---------- */
  // Each message remembers what its own action changed. Undo takes back that and nothing else, whatever was done since.
  const snapshot = () => JSON.parse(JSON.stringify(collect()));
  function takeBack(was, then) {
    const now = snapshot(), work = ['stage', 'lastDate', 'dueOn'];
    Object.keys(now).forEach(k => new Set([...Object.keys(was[k]), ...Object.keys(then[k])]).forEach(id => {
      const a = was[k][id], b = then[k][id], c = now[k][id];
      if (Store.same(a, b)) return;
      if (!a) { if (c && Store.same(b, c)) delete now[k][id]; return; }       // it was added, and not touched since
      if (!b) { if (!c) now[k][id] = a; return; }                             // it was deleted
      if (c) new Set([...Store.fields(a), ...Store.fields(b)]).forEach(f => {
        if (a[f] === b[f] || (work.includes(f) ? work : [f]).some(x => b[x] !== c[x])) return;
        if (a[f] === undefined) delete c[f]; else c[f] = a[f];
      });
    }));
    show(now);
  }
  const keep = () => { before = snapshot(); };
  let saidTimer, said = null;
  function say(text, undoable = true, where = document.body) {
    said?.remove(); clearTimeout(saidTimer);
    const box = make('div', 'said'), undo = make('button', '', 'Undo'), was = before, then = undoable && snapshot();
    box.setAttribute('role', 'status'); undo.type = 'button';
    undo.onclick = () => { box.remove(); takeBack(was, then); saveData(); renderAll(); };
    box.append(make('span', '', text)); if (undoable) box.append(undo); box.style.paddingRight = undoable ? '' : '1rem'; where.appendChild(box); said = box;
    saidTimer = setTimeout(() => box.remove(), 7000);
  }

  /* ---------- Today's Queue ---------- */
  const note = make('div'); note.id = 'dayNote';
  note.innerHTML = '<label>Up to <select id="dayLimit" aria-label="Reviews in a day"><option>10</option><option selected>15</option><option>20</option><option>25</option><option value="999">no limit</option></select> a day</label><span></span>';
  $('#btnAddUnit').after(note);
  $('#dayLimit').onchange = e => { limit = +e.target.value; renderAll(); };

  renderTodayQueue = () => {
    const P = plan(), shown = F.limit ? P.today : units;
    withUnits(shown, own.renderTodayQueue);
    const ids = (F.limit ? P.today : units.filter(u => !u.pausedAt && dueOf(u) <= today())).map(u => u.id);
    $$('#todayTaskList > .card').forEach((card, i) => {
      card.dataset.id = ids[i];
      if (!F.shaky) return;
      const b = make('button', 'btn btn-secondary shaky', 'Shaky');
      b.title = 'It did not stick: bring it back tomorrow, one stage lower';
      b.onclick = () => window.shakyUnit(ids[i]);
      card.lastElementChild.appendChild(b);
    });
    if (!units.length && !away.length) $('#todayTaskList').firstElementChild.textContent = 'No topics yet. Add your first one with the button above.';
    note.lastElementChild.textContent = !P.waiting ? 'Nothing else is waiting.'
      : `${P.waiting} more ${P.waiting === 1 ? 'is' : 'are'} waiting. All caught up by ${nice(P.caught, true)}.`;
  };

  window.completeUnit = id => {
    const u = units.find(x => x.id === id); if (!u) return;
    settle(); keep(); delete u.dueOn; own.completeUnit(id);
    if (F.shaky) say(`${u.title} is done. Back on ${nice(dueOf(u))}.`);
  };
  window.shakyUnit = id => {
    const u = units.find(x => x.id === id); if (!u) return;
    keep();
    dailyCompletedReviews.reviews.push({ id: u.id, title: u.title, system: u.system, stage: u.stage + 1, previousStage: u.stage, previousLastDate: u.lastDate, shaky: true });
    u.stage = Math.max(0, u.stage - 1); u.lastDate = today(); u.dueOn = shiftDateByDays(today(), 1);
    saveData(); renderAll(); say(`${u.title} comes back tomorrow.`);
  };
  window.undoCompleteUnit = id => {
    const is = x => String(x.id) === String(id), u = units.find(is), put = away.find(is), r = dailyCompletedReviews.reviews.find(is);
    if (u) delete u.dueOn;
    if (put && r) { put.stage = r.previousStage; put.lastDate = r.previousLastDate || put.lastDate; }      // finished after the review
    own.undoCompleteUnit(id);
  };

  const dueNow = () => F.limit ? plan().today : units.filter(u => !u.pausedAt && dueOf(u) <= today());

  /* ---------- Start: one topic at a time ---------- */
  const startBtn = make('button', 'btn', 'Start'); startBtn.id = 'btnStart'; startBtn.type = 'button'; $('.banner > div:last-child').before(startBtn);
  const goBox = make('div', 'modal hidden'); goBox.id = 'goModal'; goBox.innerHTML = '<div class="modal-content" role="dialog" aria-label="Today\'s reviews, one at a time"></div>'; document.body.appendChild(goBox);
  let skipped = new Set(), goDone = 0, goAll = 0;
  startBtn.onclick = () => { skipped = new Set(); goDone = 0; goAll = dueNow().length; goBox.classList.remove('hidden'); drawGo(); };
  const ago = n => n === 0 ? 'today' : n === 1 ? 'yesterday' : `${n} days ago`;
  function reason(u) {
    const late = between(dueOf(u), today()), x = F.exam && examFor(u);
    return `You last reviewed it ${ago(between(u.lastDate, today()))}, and it ${late > 0 ? 'was due ' + ago(late) : 'is due today'}.` + (x ? ` The exam is in ${between(today(), x)} days.` : '');
  }
  function drawGo() {
    const box = goBox.firstElementChild, list = dueNow(), u = list.find(x => !skipped.has(x.id)) || list[0];
    const stop = make('button', '', u ? 'Stop for now' : 'Close'); stop.type = 'button'; stop.onclick = () => { goBox.classList.add('hidden'); };
    const top = make('div', 'go-top'), bar = make('div', 'go-bar'), fill = make('i'); fill.style.width = (goAll ? goDone / goAll * 100 : 100) + '%'; bar.appendChild(fill);
    top.append(make('span', '', u ? `${goDone + 1} of ${goAll}` : `${goDone} done`), stop); box.replaceChildren(top, bar);
    if (!u) { box.append(make('h2', '', '🎉 All reviews completed for today!')); return; }
    const head = make('div'), why = make('div', '', reason(u)), acts = make('div', 'go-acts'); why.id = 'goWhy';
    head.append(make('span', 'tag', u.system), make('h2', '', u.title), why); box.append(head);
    if (u.link) { const a = make('button', 'btn btn-secondary', 'Open my questions ↗'); a.id = 'goLink'; a.type = 'button'; a.onclick = () => { if (/^https?:/i.test(u.link)) window.open(u.link, '_blank', 'noopener'); else say('That link has to start with https://', false); }; box.append(a); }
    const act = (text, cls, fn) => { const b = make('button', cls, text); b.type = 'button'; b.dataset.go = text; b.onclick = fn; acts.appendChild(b); };
    act('Complete review', 'btn', () => { goDone++; window.completeUnit(u.id); drawGo(); });
    if (F.shaky) act('Shaky', 'btn btn-secondary', () => { goDone++; window.shakyUnit(u.id); drawGo(); });
    act('Skip', 'btn btn-secondary', () => { skipped.add(u.id); if (dueNow().every(x => skipped.has(x.id))) skipped = new Set([u.id]); drawGo(); });
    box.append(acts);
  }

  /* ---------- the same form, for a whole list and with her own Systems ---------- */
  const names = make('textarea', 'manyonly'); names.id = 'formTitles'; $('#formTitle').previousElementSibling.append(make('span', 'manyonly inline', ', one per line')); names.setAttribute('aria-label', 'Topic names, one per line'); $('#formTitle').after(names);
  const freshRow = make('div'), fresh = make('input'); freshRow.id = 'newSystem'; freshRow.hidden = true; freshRow.innerHTML = '<label for="formNewSystem" style="font-size: 0.75rem;">Name of the new System</label>'; fresh.id = 'formNewSystem'; fresh.type = 'text'; fresh.maxLength = 40; freshRow.append(fresh); $('#formSystem').after(freshRow);
  const linkRow = make('div', 'linkrow'); linkRow.innerHTML = '<label for="formLink" style="font-size: 0.75rem;">Link to your flashcards or questions (optional)</label><input type="text" id="formLink">'; $('#formDate').parentElement.after(linkRow);
  const lines = () => [...new Set(names.value.split('\n').map(x => x.replace(/^\s*(?:[-–—•‣◦●○▪*·☐☑✓]|\d{1,3}[.)])\s+/, '').trim()).filter(Boolean))];         // without the bullets or numbers of the list it came from
  const saveWord = () => { if ($('#unitModal').classList.contains('many')) { const n = lines().length; $('#unitForm button[type=submit]').innerText = n > 1 ? `Save ${n} Units` : 'Save Unit'; } };
  names.oninput = saveWord;
  $('#formSystem').addEventListener('change', e => { freshRow.hidden = e.target.value !== '+'; if (!freshRow.hidden) fresh.focus(); });
  function choose(system) { const s = $('#formSystem'); if (![...s.options].some(o => o.value === system)) { const o = make('option', '', system); o.dataset.more = 1; s.append(o); } s.value = system; }
  function fillSystems() {
    const known = SYSTEMS, extra = [...new Set([...units, ...away].map(u => u.system))].filter(s => !known.includes(s));
    [$('#formSystem'), $('#calendarEventExam')].forEach(sel => { sel.querySelectorAll('[data-more]').forEach(o => o.remove()); extra.forEach(s => { const o = make('option', '', s); o.dataset.more = 1; sel.append(o); }); });
    if (F.add) { const o = make('option', '', '+ New System...'); o.value = '+'; o.dataset.more = 1; $('#formSystem').append(o); }
  }
  function openForm(many) { fillSystems(); $('#unitModal').classList.toggle('many', many); $('#formTitle').required = !many; names.value = ''; fresh.value = ''; freshRow.hidden = true; $('#formLink').value = ''; }
  const ownEdit = window.editUnit;
  const FORM = { title: '#formTitle', system: '#formSystem', lastDate: '#formDate' }; let opened = {};
  window.editUnit = id => { openForm(false); ownEdit(id); $('#formLink').value = units.find(u => u.id === id)?.link || ''; Object.entries(FORM).forEach(([f, s]) => { opened[f] = $(s).value; }); };
  document.addEventListener('submit', e => {
    if (e.target.id !== 'unitForm') return;
    const id = +$('#unitId').value, link = $('#formLink').value.trim();
    if (id) {                                                                // what another device changed while the form was open stays
      const u = units.find(x => x.id === id); if (!u) return;
      if ($('#formSystem').value === '+') { if (!fresh.value.trim()) { e.preventDefault(); e.stopPropagation(); return fresh.focus(); } choose(fresh.value.trim()); }
      Object.entries(FORM).forEach(([f, s]) => { if ($(s).value === opened[f]) f === 'system' ? choose(u.system) : $(s).value = u[f]; });
      if (link) u.link = link; else delete u.link; return;
    }
    if (!$('#unitModal').classList.contains('many')) return;
    e.preventDefault(); e.stopPropagation();
    const list = lines(), system = $('#formSystem').value === '+' ? fresh.value.trim() : $('#formSystem').value, date = $('#formDate').value;
    if (!list.length) return names.focus(); if (!system) return fresh.focus();
    keep(); const base = Date.now();
    list.forEach((title, i) => { units.push({ id: base + i, title, system, stage: 0, lastDate: date, ...(link ? { link } : {}) }); past.push({ key: 'f:' + (base + i), kind: 'first', id: base + i, title, system, day: date }); });
    past.sort((a, b) => a.day < b.day ? -1 : a.day > b.day ? 1 : 0);
    $('#unitModal').classList.add('hidden'); saveData(); renderAll(); say(`${list.length} topic${list.length === 1 ? '' : 's'} added to ${system}. First review ${date === today() ? 'tomorrow' : nice(shiftDateByDays(date, 1))}.`);
  }, true);

  /* ---------- one dated record behind the calendar, the graph and Undo ---------- */
  // Just after midnight the list of today's reviews is still yesterday's
  function settle() {
    const { date, reviews } = dailyCompletedReviews; if (date === today()) return;
    const ids = new Set(reviews.map(r => String(r.id)));
    past = past.filter(p => !(p.kind === 'review' && p.day === date && p.from !== undefined && !ids.has(String(p.id)))); readToday();
  }
  saveData = () => {
    settle();
    const now = today(), ids = new Set(dailyCompletedReviews.reviews.map(r => String(r.id))), topic = new Map([...units, ...away].map(u => [String(u.id), u]));
    dailyChecklist.items.forEach(i => {
      if (i.completed && !i.doneOn) { i.doneOn = now; past.push({ key: 't:' + i.id, day: now, kind: 'todo', id: i.id, title: i.title }); }
      if (!i.completed && i.doneOn) { delete i.doneOn; past = past.filter(p => p.key !== 't:' + i.id); }
    });
    past = past.filter(p => !(p.kind === 'review' && p.day === now && p.from !== undefined && !ids.has(String(p.id))));
    const keys = new Set(past.map(p => p.key));
    dailyCompletedReviews.reviews.forEach(r => {
      const key = `r:${r.id}:${now}`;
      if (!keys.has(key)) past.push({ key, day: now, kind: 'review', id: r.id, title: r.title, system: r.system, stage: r.stage, from: r.previousStage, fromDate: r.previousLastDate, shaky: r.shaky });
    });
    past = past.filter(p => p.kind === 'todo' || topic.has(String(p.id)));                    // Delete takes a topic's history with it, Finish keeps it
    past.forEach(p => { const u = p.kind !== 'todo' && topic.get(String(p.id)); if (u && (p.title !== u.title || p.system !== u.system)) { p.title = u.title; p.system = u.system; } });
    Store.save(); Cloud.soon(); drawSaved();
    renderCalendar(); if (tab === 'graph') sky.draw();
  };

  const removeEvent = removeCalendarEvent, removeTodo = removeChecklistItem;
  removeCalendarEvent = id => {
    const e = calendarEvents.find(x => x.id === id); if (!e) return; keep(); removeEvent(id);
    say(e.repeat && e.repeat !== 'never' ? `Every ${e.repeat} "${e.title}" is deleted, on all days.` : `"${e.title}" deleted.`);
  };
  removeChecklistItem = id => { const i = dailyChecklist.items.find(x => x.id === id); if (!i) return; keep(); removeTodo(id); say(`"${i.title.length > 40 ? i.title.slice(0, 40).trim() + '…' : i.title}" deleted.`, true, small && !small.closed ? small.document.body : document.body); };

  /* ---------- Quest Log ---------- */
  renderQuestHUD = () => {
    settle();
    const P = plan(), all = dailyChecklist.items, now = today();
    if (F.kept) dailyChecklist.items = all.filter(i => !i.completed || i.doneOn === now);     // older ones are on the calendar
    try { withUnits(F.limit ? P.today : units, own.renderQuestHUD); } finally { dailyChecklist.items = all; }
  };
  const pop = make('button'); pop.id = 'btnPopLog'; pop.type = 'button'; pop.title = 'Open in its own small window'; pop.setAttribute('aria-label', pop.title);
  pop.innerHTML = '<svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="M9.500 2.500h4v4M13.200 2.800 8 8M12.500 9.500v3a1 1 0 0 1-1 1h-8a1 1 0 0 1-1-1v-8a1 1 0 0 1 1-1h3"/></svg>';
  $('#btnMinHUD').before(pop);
  ['btnMinHUD', 'btnExpandHUD'].forEach(id => $('#' + id).addEventListener('click', () => { root.classList.toggle('logshut', id === 'btnMinHUD'); screen({ log: id === 'btnExpandHUD' }); }));

  /* ---------- Calendar ---------- */
  const legend = make('span', 'key-done'); legend.innerHTML = '<span class="calendar-entry calendar-done" style="display:inline-block">✓ Review</span> <span class="calendar-entry calendar-done todo" style="display:inline-block">✓ To-do</span> Finished that day';
  $('#tab-calendar > .card:nth-of-type(2) > div:last-child').prepend(legend);
  const pick = make('div', 'exam-pick');
  pick.innerHTML = '<label for="calendarEventExam" style="font-size:.75rem">Exam?</label><select id="calendarEventExam"><option value="">Not an exam</option><option>All systems</option><option>Pathology</option><option>Pharmacology</option><option>Physiology</option><option>Anatomy</option></select>';
  $('#calendarEventForm button[type=submit]').before(pick);

  const doneOn = day => past.filter(p => p.day === day && p.kind !== 'first');
  const tight = matchMedia('(max-width: 640px)'); tight.addEventListener('change', () => renderCalendar());
  $('#calendarGrid').addEventListener('click', e => {
    if (!e.target.closest('.calendar-day') || !matchMedia('(max-width: 1050px)').matches) return;
    $('#calendarAgenda').closest('.card').scrollIntoView({ block: 'nearest', behavior: calm() ? 'auto' : 'smooth' });
  });
  renderCalendar = () => {
    const P = plan(), list = F.limit || F.exam ? units.map(u => u.pausedAt ? u : onDay(u, P.days.get(u.id))) : units;
    withUnits(list, own.renderCalendar);
    const first = new Date(calendarYear, calendarMonth, 1), start = new Date(calendarYear, calendarMonth, 1 - first.getDay());
    if (F.small) { const c = [...$('#calendarGrid').children]; if (c[35].classList.contains('other-month')) c.slice(35).forEach(x => x.remove()); }   // no empty sixth week
    [...$('#calendarGrid').children].forEach((cell, i) => {
      const d = new Date(start); d.setDate(start.getDate() + i);
      const day = cell.dataset.day = formatDate(d);
      if (!F.kept && !F.exam) return;
      const pills = calendarEvents.filter(e => eventOccursOnDate(e, day)).sort((a, b) => (a.time || '').localeCompare(b.time || '')).map(e => [(e.time ? e.time + ' ' : '') + e.title, 'calendar-event', 'e' + e.id]);
      const events = pills.length;
      if (F.kept) {
        const p = doneOn(day), n = p.filter(x => x.kind === 'review').length;
        const t = p.filter(x => x.kind === 'todo');
        if (n) pills.push([tight.matches ? '✓ ' + n : `✓ ${n} review${n === 1 ? '' : 's'}`, 'calendar-done']);
        if (tight.matches && t.length) pills.push(['✓ ' + t.length, 'calendar-done todo']); else t.forEach(x => pills.push(['✓ ' + x.title, 'calendar-done todo', 't' + x.id]));
        if (p.length) cell.setAttribute('aria-label', `${cell.getAttribute('aria-label')}, ${p.length} finished`);
      }
      units.filter(u => !u.pausedAt && P.days.get(u.id) === day).sort((a, b) => P.moved.has(b.id) - P.moved.has(a.id)).forEach(u => pills.push([u.title, 'calendar-review', 'u' + u.id]));
      cell.querySelectorAll('.calendar-entry, .calendar-more').forEach(e => e.remove());
      const room = Math.max(events, pills.length > 3 ? 2 : 3);                                 // events are never behind "+ more"
      pills.slice(0, room).forEach(([text, cls, id]) => { const s = make('span', 'calendar-entry ' + cls, text); s.title = text; if (cls === 'calendar-event' && /^\d\d:\d\d /.test(text)) s.replaceChildren(make('span', 'at', text.slice(0, 6)), text.slice(6)); if (id) s.dataset.id = id; cell.appendChild(s); });
      if (pills.length > room) cell.appendChild(make('span', 'calendar-more', `+${pills.length - room}${tight.matches ? '' : ' more'}`));
    });
  };
  renderCalendarAgenda = () => {
    own.renderCalendarAgenda();
    if (!F.kept) return;
    const list = doneOn(calendarSelectedDate), box = $('#calendarAgenda'), events = [...box.children].filter(r => r.querySelector('button'));
    if (list.length) box.querySelector(':scope > p')?.remove();
    [...list].reverse().forEach(p => {
      const row = make('div', 'calendar-agenda-item'), text = make('div'), small = make('div', '', p.kind === 'todo' ? 'Done · To-do' : `Done · ${p.system} · ${p.shaky ? 'Shaky' : 'Stage ' + p.stage}`);
      if (p.about) small.append(' · day estimated');
      small.style.cssText = 'font-size:0.75rem; color:var(--muted-text); margin-top:0.2rem;';
      text.append(make('strong', '', p.title), small); row.appendChild(text); box.prepend(row);
    });
    box.prepend(...events);
  };

  /* ---------- Master Database ---------- */
  const bar = make('div'); bar.id = 'manageBar'; $('#searchInput').after(bar);
  const all = make('th', 'tick'); all.innerHTML = '<input type="checkbox" aria-label="Select all shown">'; $('#tab-all thead tr').prepend(all);
  const shelfList = () => shelf === 'finished' ? away : shelf === 'all' ? [...units, ...away] : units;
  let rows = [];
  renderMasterTable = () => {
    const list = F.manage ? shelfList() : units, find = $('#searchInput').value.toLowerCase();
    withUnits(list, own.renderMasterTable);
    if (!F.manage) return;
    rows = list.filter(u => u.title.toLowerCase().includes(find) || u.system.toLowerCase().includes(find));
    $$('#masterTableBody tr').forEach((tr, i) => {
      const u = rows[i], put = away.includes(u), td = make('td', 'tick'), box = make('input');
      td.style.padding = '0.5rem'; box.type = 'checkbox'; box.checked = picked.has(u.id); box.setAttribute('aria-label', 'Select ' + u.title);
      box.onclick = e => {
        const from = rows.findIndex(x => x.id === lastTick);
        if (e.shiftKey && from >= 0) for (let k = Math.min(from, i); k <= Math.max(from, i); k++) picked[box.checked ? 'add' : 'delete'](rows[k].id);
        else picked[box.checked ? 'add' : 'delete'](u.id);
        lastTick = u.id; renderMasterTable();
      };
      const name = tr.children[0]; name.classList.add('name');
      td.onclick = name.onclick = e => { if (e.target !== box) box.dispatchEvent(new MouseEvent('click', { shiftKey: e.shiftKey, bubbles: false, cancelable: true })); };
      td.onmousedown = name.onmousedown = e => { if (e.shiftKey) e.preventDefault(); };
      td.appendChild(box); tr.prepend(td); tr.classList.toggle('on', picked.has(u.id)); tr.dataset.id = u.id;
      if (put) {
        tr.children[4].textContent = 'Finished'; tr.children[4].style.color = 'var(--muted-text)';
        const back = make('button', '', 'Bring back'); back.style.cssText = 'background:none; border:none; color:var(--primary); cursor:pointer;';
        back.onclick = () => { keep(); away = away.filter(x => x !== u); units = [...units, u].sort((a, b) => a.id - b.id); saveData(); renderAll(); say(`${u.title} is active again.`); };
        tr.children[5].replaceChildren(back);
      }
    });
    if (!rows.length) {
      const tr = make('tr'), td = make('td', 'none', find ? `Nothing matches "${$('#searchInput').value.trim()}"${shelf === 'active' ? ' in your active topics' : shelf === 'finished' ? ' in your finished topics' : ''}.` : shelf === 'finished' ? 'Nothing finished yet. Tick topics and press Finish to put them here.' : 'No topics yet.');
      td.colSpan = 6; tr.append(td); $('#masterTableBody').append(tr);
    }
    all.firstChild.checked = rows.length > 0 && rows.every(u => picked.has(u.id));
    drawBar();
  };
  all.firstChild.onclick = e => { rows.forEach(u => picked[e.target.checked ? 'add' : 'delete'](u.id)); renderMasterTable(); };
  function drawBar() {
    const here = new Set([...units, ...away].map(u => u.id)); picked.forEach(id => { if (!here.has(id)) picked.delete(id); });      // deleted on another device
    bar.replaceChildren(); bar.classList.toggle('stuck', picked.size > 0);
    if (!picked.size) {
      const nav = make('nav');
      [['active', `Active ${units.length}`], ['finished', `Finished ${away.length}`], ['all', 'All']].forEach(([k, t]) => { const b = make('button', k === shelf ? 'active' : '', t); b.onclick = () => { shelf = k; renderMasterTable(); }; nav.appendChild(b); });
      bar.appendChild(nav); return;
    }
    const act = (text, cls, fn) => { const b = make('button', cls, text); b.type = 'button'; b.dataset.do = text; b.onclick = fn; bar.appendChild(b); };
    bar.appendChild(make('strong', '', `${picked.size} selected`));
    const chosen = u => picked.has(u.id), active = units.filter(u => chosen(u) && !u.pausedAt), paused = units.filter(u => chosen(u) && u.pausedAt), put = away.filter(chosen), n = list => `${list.length} topic${list.length === 1 ? '' : 's'}`;
    if (active.length + paused.length) act('Finish', 'btn', () => { keep(); const list = [...active, ...paused]; away = [...away, ...list]; units = units.filter(u => !chosen(u)); end(`${n(list)} finished. Their history stays.`); });
    else act('Bring back', 'btn', () => { keep(); units = [...units, ...put].sort((a, b) => a.id - b.id); away = away.filter(u => !chosen(u)); end(`${n(put)} active again.`); });
    if (active.length) act('Pause', 'btn btn-secondary', () => { keep(); active.forEach(u => { u.pausedAt = today(); }); end(`${n(active)} paused.`); });
    else if (paused.length) act('Resume', 'btn btn-secondary', () => { keep(); paused.forEach(resumeUnit); end(`${n(paused)} resumed.`); });
    act('Delete', 'btn btn-secondary del', () => { keep(); const list = [...active, ...paused, ...put]; units = units.filter(u => !chosen(u)); away = away.filter(u => !chosen(u)); end(`${n(list)} deleted.`); });
    act('Clear', 'clear', () => { picked.clear(); renderMasterTable(); });
  }
  function end(text) { picked.clear(); lastTick = null; saveData(); renderAll(); say(text); }
  window.deleteUnit = id => {
    if (!F.manage) return own.deleteUnit(id);
    const u = [...units, ...away].find(x => x.id === id); keep();
    units = units.filter(x => x.id !== id); away = away.filter(x => x.id !== id); end(`${u.title} deleted.`);
  };

  /* ---------- Progress Graph ---------- */
  const navGraph = make('button', '', 'Progress Graph'); navGraph.id = 'nav-graph'; $('#nav-all').after(navGraph);
  navGraph.onclick = () => switchTab('graph');
  const page = make('section', 'hidden'); page.id = 'tab-graph';
  page.innerHTML = `<div class="sky"><canvas role="img" aria-label="Every topic as a line, every finished review as a dot, from the first day in the middle to today at the gold ring"></canvas>
    <div class="sky-empty">Add a topic or check something off, and it shows up here.</div>
    <div class="sky-top"><div><h3>Progress Graph</h3><p>Every line is a topic. Bright dots are finished, faint ones are coming up.</p></div><div class="sky-keys"></div></div>
    <div class="sky-foot"><button type="button" class="btn">Watch it grow</button><input type="range" id="skyDay" min="0" aria-label="Go back to an earlier day"><output>Today</output></div></div>`;
  $('main').appendChild(page);

  const sky = (() => {
    const COLORS = [[255, 122, 147], [69, 220, 198], [116, 168, 255], [186, 156, 255], [255, 196, 107], [255, 146, 216], [150, 232, 132], [255, 236, 150], [255, 150, 105], [110, 215, 255], [205, 190, 160], [200, 240, 90], [170, 180, 215], [230, 120, 255]];
    let C = {}, aim = {}, wide = 1, T = 0, END = 30, start = today();        // colors, directions, today and the last day shown
    const canvas = page.querySelector('canvas'), slide = page.querySelector('input'), say2 = page.querySelector('output'), play = page.querySelector('.btn'), keys = page.querySelector('.sky-keys'), empty = page.querySelector('.sky-empty');
    const off = {}; let glow = {}, at = null, spots = [], raf = 0, tip = null, R, cx, cy, flat, small;
    const num = day => between(start, day);
    // One color and one direction for each System that has something in it
    function measure() {
      const found = [...new Set(past.filter(p => p.kind !== 'todo').map(p => p.system))], names = [...SYSTEMS.filter(x => found.includes(x)), ...found.filter(x => !SYSTEMS.includes(x)).sort()];
      const days = past.map(p => p.day).sort(), live = at === null || at === T; start = days[0] && days[0] < today() ? days[0] : today(); T = num(today()); if (live) at = T;
      END = T + Math.max(30, Math.min(75, Math.round(T * .7)));
      if (names.join() !== Object.keys(C).join()) {
        C = {}; aim = {}; glow = {}; keys.replaceChildren(); let extra = 0; wide = Math.min(1.22, 6.283 / Math.max(1, names.length) * .8);
        names.forEach((name, i) => { const known = SYSTEMS.indexOf(name), c = C[name] = COLORS[known >= 0 ? known : 4 + extra++ % (COLORS.length - 4)], b = make('button'), dot = make('i'); aim[name] = .35 + i * 6.283 / names.length; dot.style.setProperty('--c', `rgb(${c})`); b.type = 'button'; b.append(dot, name); b.classList.toggle('off', !!off[name]); b.onclick = () => { off[name] = !off[name]; b.classList.toggle('off', off[name]); draw(); }; keys.appendChild(b); });
      }
      slide.max = T; empty.hidden = past.length > 0; page.querySelector('.sky-foot').style.visibility = past.length ? '' : 'hidden';
    }
    // distance from the middle is the day, direction is the System, and each topic keeps its own lane
    const far = d => (d <= T + 1 ? .05 + .6 * Math.max(0, d) / (T + 1) : .65 + .35 * (d - T - 1) / (END - T)) * R;
    const turn = r => 1.05 * Math.log(r / (R * .42));
    const pos = (r, a) => { const t = a + turn(r), x = Math.cos(t) * r, y = Math.sin(t) * r * flat; return [cx + x * .9553 + y * .2955, cy - x * .2955 + y * .9553]; };
    const sprite = (name, w) => {
      const id = name + w; if (glow[id]) return glow[id];
      const c = document.createElement('canvas'), g = c.getContext('2d'), [r, q, b] = C[name] || [235, 238, 250], m = v => Math.round(v + (255 - v) * w);
      c.width = c.height = 64;
      const z2 = g.createRadialGradient(32, 32, 0, 32, 32, 32);
      z2.addColorStop(0, `rgb(${m(r)},${m(q)},${m(b)})`); z2.addColorStop(.13, `rgba(${m(r)},${m(q)},${m(b)},.95)`); z2.addColorStop(.24, `rgba(${r},${q},${b},.36)`); z2.addColorStop(.55, `rgba(${r},${q},${b},.08)`); z2.addColorStop(1, `rgba(${r},${q},${b},0)`);
      g.fillStyle = z2; g.fillRect(0, 0, 64, 64); return glow[id] = c;
    };
    function topics() {
      const m = new Map(), lanes = {}, plans = plan().days;
      past.forEach(p => { if (p.kind === 'todo') return; if (!m.has(p.id)) { const k = p.system, i = lanes[k] = (lanes[k] || 0) + 1; m.set(p.id, { title: p.title, system: p.system, lane: aim[p.system] + (((i * .618034) % 1) - .5) * wide, days: [], next: [] }); } m.get(p.id).days.push([num(p.day), p.kind, p.shaky, p.about]); });
      units.forEach(u => { const t = m.get(u.id); if (!t || u.pausedAt) return; let d = num(plans.get(u.id)), s = u.stage; while (d <= END) { if (d >= T) t.next.push(d); s = Math.min(s + 1, INTERVALS.length - 1); d += INTERVALS[s]; } });
      return [...m.values()];
    }
    const label = d => dayName(d);
    const dayName = d => { const x = new Date(start + 'T12:00:00'); x.setDate(x.getDate() + d); return x.toLocaleDateString('en-US', { month: 'long', day: 'numeric' }); };
    function draw() {
      const W = canvas.clientWidth, H = canvas.clientHeight, p = Math.min(2, window.devicePixelRatio || 1); if (!W || !H) return; measure();
      if (canvas.width !== Math.round(W * p) || canvas.height !== Math.round(H * p)) { canvas.width = Math.round(W * p); canvas.height = Math.round(H * p); }
      const x = canvas.getContext('2d'); x.setTransform(p, 0, 0, p, 0, 0); x.clearRect(0, 0, W, H);
      small = W < 600; cx = W / 2 - (small ? 0 : 10); cy = H / 2 + (small ? 20 : 4); flat = small ? .97 : .77; R = small ? Math.min(W / 2 - 10, H / 2 - 90) : Math.min(W / 2 - 96, (H / 2 - 28) / .785);
      const font = (s, w) => `${w || 500} ${s}px -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif`, live = at === T, list = topics();
      const line = (a, r1, r2) => { const n = Math.max(2, Math.ceil((r2 - r1) / 7)); x.beginPath(); for (let i = 0; i <= n; i++) { const q = pos(r1 + (r2 - r1) * i / n, a); i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]); } x.stroke(); };
      const star = (X, Y, name, size, w) => x.drawImage(sprite(name, w), X - size * 4, Y - size * 4, size * 8, size * 8);
      spots = [];
      let seed = 7; const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;           // quiet background stars
      for (let i = 0; i < W * H / 5200; i++) { x.fillStyle = `rgba(214,224,255,${.08 + rnd() * .3})`; const s = rnd() * 1.1 + .3; x.fillRect(rnd() * W, rnd() * H, s, s); }
      x.globalCompositeOperation = 'lighter';
      Object.entries(aim).forEach(([name, a]) => { if (off[name]) return; [.24, .44, .62].forEach((f, i) => { const r = far(at * (.35 + i * .3)), [X, Y] = pos(r, a), z = R * (.2 + f * .32), g = x.createRadialGradient(X, Y, 0, X, Y, z); g.addColorStop(0, `rgba(${C[name]},.10)`); g.addColorStop(1, `rgba(${C[name]},0)`); x.fillStyle = g; x.fillRect(X - z, Y - z, z * 2, z * 2); }); });
      x.globalCompositeOperation = 'source-over';
      list.forEach(t => {
        if (off[t.system]) return; const c = C[t.system].join(','), ev = t.days.filter(e => e[0] <= at);
        if (live && t.next.length) {
          x.strokeStyle = `rgba(${c},.12)`; x.lineWidth = 1; line(t.lane, far(t.days[t.days.length - 1][0]), far(t.next[t.next.length - 1]));
          t.next.forEach(d => { const [X, Y] = pos(far(d + .5), t.lane); x.fillStyle = `rgba(${c},.45)`; x.beginPath(); x.arc(X, Y, small ? 1.2 : 1.7, 0, 7); x.fill(); spots.push([X, Y, t.title, 'Planned for ' + label(d)]); });
        }
        if (ev.length > 1) { x.globalCompositeOperation = 'lighter'; x.strokeStyle = `rgba(${c},.34)`; x.lineWidth = small ? .8 : 1.15; line(t.lane, far(ev[0][0] + .5), far(ev[ev.length - 1][0] + .5)); x.globalCompositeOperation = 'source-over'; }
      });
      x.globalCompositeOperation = 'lighter'; let count = 0;
      list.forEach(t => { let n = 0; t.days.forEach(e => { if (e[0] > at) return; count++; if (off[t.system]) return; n++; const [X, Y] = pos(far(e[0] + .5), t.lane), first = e[1] === 'first'; star(X, Y, t.system, (first ? 2.2 : 1.5 + Math.min(5, n) * .17) * (small ? .66 : 1), first ? .75 : .42); spots.push([X, Y, t.title, (first ? 'First studied ' : e[2] ? 'Shaky on ' : 'Reviewed ') + (e[3] ? 'around ' : '') + label(e[0])]); }); });
      past.filter(q => q.kind === 'todo').forEach((q, i) => { const d = num(q.day); if (d > at) return; count++; const [X, Y] = pos(far(d + .5), (i * 2.39996) % 6.28318); x.globalAlpha = .85; star(X, Y, 'todo', small ? .8 : 1.15, .8); x.globalAlpha = 1; spots.push([X, Y, q.title, 'Checked off ' + (q.about ? 'around ' : '') + label(d)]); });
      x.globalCompositeOperation = 'source-over';
      const ring = r => { x.beginPath(); for (let i = 0; i <= 200; i++) { const q = pos(r, i / 200 * 6.28319 - turn(r)); i ? x.lineTo(q[0], q[1]) : x.moveTo(q[0], q[1]); } x.stroke(); };
      x.strokeStyle = '#eab308'; x.lineWidth = 1.7; ring(far(at + 1)); x.setLineDash([2, 6]); x.strokeStyle = 'rgba(238,241,251,.3)'; x.lineWidth = 1; ring(R + 5); x.setLineDash([]);
      const text = (t, X, Y, color, f) => { x.font = f; x.lineJoin = 'round'; x.lineWidth = 5; x.strokeStyle = '#080b16'; x.strokeText(t, X, Y); x.fillStyle = color; x.fillText(t, X, Y); }, on = (r, a) => pos(r, a - turn(r));
      if (!small && past.length) {
        const [u, v] = on(far(at + 1), -.13), lx = Math.min(Math.max(u + 46, cx + R * .97), W - 172), ly = v - 34;
        x.strokeStyle = 'rgba(234,179,8,.8)'; x.beginPath(); x.moveTo(u, v); x.lineTo(lx, ly); x.lineTo(lx + 12, ly); x.stroke(); x.fillStyle = '#eab308'; x.beginPath(); x.arc(u, v, 3.2, 0, 7); x.fill();
        text(live ? 'You are here' : label(at), lx + 18, ly + 1, '#fff', font(15, 650)); text(count.toLocaleString('en-US') + ' done so far', lx + 18, ly + 19, '#b4bfd8', font(13));
        calendarEvents.filter(e => /exam/i.test(e.title) && num(e.date) > T && num(e.date) <= END).forEach(e => { const [X, Y] = on(far(num(e.date)), 2.35); x.save(); x.translate(X, Y); x.rotate(.7854); x.fillStyle = '#eab308'; x.fillRect(-4.2, -4.2, 8.4, 8.4); x.restore(); x.textAlign = 'right'; text(e.title, X - 12, Y + 5, '#ffe9a8', font(13, 600)); x.textAlign = 'left'; spots.push([X, Y, e.title, label(num(e.date))]); });
      }
      if (tip) { x.strokeStyle = '#fff'; x.lineWidth = 1.5; x.beginPath(); x.arc(tip[0], tip[1], 6.5, 0, 7); x.stroke(); }
      slide.value = at; say2.textContent = live ? (small ? `Today, ${count} done` : 'Today') : label(at);
    }
    const stop = () => { cancelAnimationFrame(raf); raf = 0; play.textContent = 'Watch it grow'; };
    function grow(ms = 6000) {
      if (raf) return stop(); if (calm()) { at = T; return draw(); }
      const t0 = performance.now(); play.textContent = 'Pause';
      const step = t => { const f = Math.min(1, (t - t0) / ms); at = Math.round(f * T); draw(); if (f < 1) raf = requestAnimationFrame(step); else stop(); };
      raf = requestAnimationFrame(step);
    }
    play.onclick = () => grow();
    slide.oninput = () => { stop(); at = +slide.value; draw(); };
    const bubble = make('div', 'sky-tip'); bubble.hidden = true; page.firstElementChild.appendChild(bubble);
    canvas.onmousemove = e => { const b = canvas.getBoundingClientRect(), X = e.clientX - b.left, Y = e.clientY - b.top; let m = null, w = 144; spots.forEach(s => { const q = (s[0] - X) ** 2 + (s[1] - Y) ** 2; if (q < w) { w = q; m = s; } }); if (m === tip) return; tip = m; bubble.hidden = !m; if (m) { bubble.textContent = `${m[2]}: ${m[3]}`; bubble.style.left = Math.max(90, Math.min(b.width - 90, m[0])) + 'px'; bubble.style.top = m[1] + 'px'; } if (!raf) draw(); };
    canvas.onmouseleave = () => { tip = null; bubble.hidden = true; if (!raf) draw(); };
    const watch = new ResizeObserver(() => { if (!raf) draw(); }); watch.observe(canvas);
    return { draw, stop };
  })();

  switchTab = name => {
    const graph = name === 'graph'; tab = name;
    page.classList.toggle('hidden', !graph); navGraph.classList.toggle('active', graph);
    if (graph) { ['today', 'calendar', 'all'].forEach(t => { $('#tab-' + t).classList.add('hidden'); $('#nav-' + t).classList.remove('active'); }); sky.draw(); }
    else own.switchTab(name);
    window.scrollTo(0, 0); screen({ tab: name });
  };

  /* ---------- the Quest Log in its own window ---------- */
  // Chrome, Edge and Firefox can keep it on top of everything else. Anywhere else it opens as a normal small window.
  let small = null;
  const inPage = document.getElementById.bind(document);
  document.getElementById = id => inPage(id) || (small && !small.closed && small.document.getElementById(id)) || null;   // the list can be in either window
  pop.onclick = async () => {
    const log = $('#questLogHUD');
    if (window.documentPictureInPicture) {
      try {
        const w = await documentPictureInPicture.requestWindow({ width: 300, height: 560 });
        [...document.styleSheets].forEach(sheet => { try { const st = w.document.createElement('style'); st.textContent = [...sheet.cssRules].map(r => r.cssText).join('\n'); w.document.head.append(st); } catch { /* not ours */ } });
        w.document.title = 'Quest Log'; w.document.documentElement.className = 'only-log'; w.document.documentElement.lang = 'en'; w.document.body.className = document.body.className;
        w.completeUnit = id => window.completeUnit(id);                      // the Complete buttons call this in their own window
        const home = document.createComment('Quest Log'); log.before(home); small = w; w.document.body.append(log); root.classList.add('popped');
        w.addEventListener('pagehide', () => { home.replaceWith(log); small = null; root.classList.remove('popped'); renderQuestHUD(); }, { once: true });
        return;
      } catch { small = null; }
    }
    const w = window.open(location.pathname + '?log', 'questlog', 'popup,width=300,height=560');
    if (!w) say('Your browser blocked the small window. Allow pop-ups for this site and try again.', false);
  };
  if (logWindow) { root.classList.add('only-log'); document.title = 'Quest Log'; }

  /* ---------- the Saved button and its panel ---------- */
  const saved = $('#btnSyncCloud'), panel = make('div', 'modal hidden'); panel.id = 'savePanel'; saved.title = 'Saving and your other devices'; document.body.append(panel);
  const TROUBLE = { token: 'GitHub no longer accepts the token. Enter a new one below. Everything is still saved on this device.', refused: 'GitHub turned the request down. Check that the token has the gist box ticked. Everything is still saved on this device.', offline: 'No connection right now. Everything is saved on this device and goes to the others by itself later.' };
  function drawSaved() {
    const s = Cloud.state, bad = Store.problem || s === 'token' || s === 'refused';
    saved.innerText = Store.problem ? '⚠️ Not saved' : bad ? '⚠️ This device only' : s === 'working' ? '⏳ Saving...' : '☁️ Saved'; saved.classList.toggle('warn', !!bad);
    if (!panel.classList.contains('hidden') && !panel.contains(document.activeElement?.closest?.('input'))) drawPanel();
  }
  const when = t => { const m = Math.round((Date.now() - t) / 60000); return m < 1 ? 'just now' : m === 1 ? '1 minute ago' : m < 60 ? `${m} minutes ago` : new Date(t).toLocaleTimeString('en-US', { hour: 'numeric', minute: '2-digit' }); };
  function drawPanel() {
    const box = make('div', 'modal-content'), button = (text, cls, fn) => { const b = make('button', 'btn ' + cls, text); b.type = 'button'; b.onclick = fn; return b; }, row = (...kids) => { const r = make('div', 'row'); r.append(...kids); return r; };
    const on = Cloud.state !== 'off', head = make('div'), sync = make('section'), copy = make('section');
    head.append(make('h3', '', '☁️ Saving'), make('p', Store.problem ? 'bad' : '', Store.problem ? 'This browser has no room left or does not allow saving. Download a copy now so nothing is lost.' : 'Everything saves by itself on this device, after every change.'));
    sync.append(make('h4', '', 'Your other devices'));
    if (on) {
      sync.append(make('p', TROUBLE[Cloud.state] && Cloud.state !== 'offline' ? 'bad' : '', TROUBLE[Cloud.state] || (Cloud.last ? `Connected. Last updated ${when(Cloud.last)}.` : 'Connecting...')));
      if (Cloud.state !== 'token') sync.append(row(button('Update now', 'btn-secondary', () => Cloud.run()), button('Disconnect this device', 'btn-secondary', () => { Cloud.stop(); drawPanel(); })));
    }
    if (!on || Cloud.state === 'token') {
      if (!on) { const p = make('p', '', 'To see the same list on your phone, tablet and laptop, enter the same GitHub token once on each one. '), a = make('a', '', 'Make a token here'); a.href = 'https://github.com/settings/tokens/new?scopes=gist&description=Study%20tracker'; a.target = '_blank'; a.rel = 'noopener'; p.append(a, '.'); sync.append(p); }
      const form = make('form', 'row'), input = make('input'), go = make('button', 'btn', 'Connect'); input.type = 'password'; input.id = 'tokenInput'; input.autocomplete = 'off'; input.setAttribute('aria-label', 'GitHub token'); input.required = true;
      form.append(input, go); form.onsubmit = e => { e.preventDefault(); const t = input.value; input.value = ''; input.blur(); go.focus(); Cloud.connect(t); }; sync.append(form);
    }
    const file = make('input'); file.type = 'file'; file.accept = '.json,application/json'; file.hidden = true; file.id = 'copyFile';
    file.onchange = async () => { const f = file.files[0]; if (!f) return; keep(); const ok = Store.restore(await f.text()); panel.classList.add('hidden'); if (ok) { Cloud.soon(500); renderAll(); say('What was missing is back.'); } else say('That file is not a copy of this tracker.', false); };
    copy.append(make('h4', '', 'A copy to keep'), make('p', '', 'Download everything as one file. Putting a file back returns what is missing and leaves newer work alone.'), row(button('Download', 'btn-secondary', () => { const a = make('a'); a.href = URL.createObjectURL(new Blob([JSON.stringify(Store.state)], { type: 'application/json' })); a.download = `study tracker ${today()}.json`; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 5000); }), button('Put a copy back', 'btn-secondary', () => file.click())), file);
    box.append(head, sync, copy, button('Close', '', () => panel.classList.add('hidden'))); panel.replaceChildren(box);
  }
  saved.onclick = () => { panel.classList.remove('hidden'); drawPanel(); };
  panel.addEventListener('click', e => { if (e.target === panel) panel.classList.add('hidden'); });
  addEventListener('keydown', e => {
    if (e.key !== 'Escape' || e.isComposing) return;
    [panel, goBox, $('#notifModal')].forEach(m => m.classList.add('hidden'));
    const form = $('#unitModal'), half = form.classList.contains('many') ? names.value.trim() : $('#formTitle').value !== opened.title;
    if (!form.classList.contains('hidden') && !half) $('#btnCancelModal').click();
  });

  /* ---------- what this device remembers about the screen ---------- */
  let ui = {}; try { ui = JSON.parse(localStorage.getItem('study_tracker_screen')) || {}; } catch { /* first visit */ }
  function screen(change) { if (logWindow) return; Object.assign(ui, change); try { localStorage.setItem('study_tracker_screen', JSON.stringify(ui)); } catch { /* not kept */ } }

  /* ---------- between the page and what is saved ---------- */
  // Each open to-do keeps its own place number. Dragging one changes only that one, so it can't clash with a change to another on a different device.
  function keepOrder(list) {
    const before = (a, b) => a.order < b.order || (a.order === b.order && a.id <= b.id), has = i => typeof i.order === 'number', best = list.map(() => 0), from = list.map(() => -1);
    let end = -1;
    list.forEach((x, i) => { if (!has(x)) return; best[i] = 1; for (let j = 0; j < i; j++) if (best[j] >= best[i] && before(list[j], x)) { best[i] = best[j] + 1; from[i] = j; } if (end < 0 || best[i] > best[end]) end = i; });
    const stay = new Set(); for (let i = end; i >= 0; i = from[i]) stay.add(i);
    list.forEach((x, i) => { if (stay.has(i)) return; const a = i ? list[i - 1].order : null, k = list.findIndex((y, j) => j > i && stay.has(j)), b = k < 0 ? null : list[k].order; x.order = a === null ? (b === null ? 1 : b - 1) : b === null ? a + 1 : (a + b) / 2; });
  }
  function collect() {
    const out = { topics: {}, events: {}, todos: {}, past: {} };
    units.forEach(u => { out.topics[u.id] = u; }); away.forEach(u => { out.topics[u.id] = { ...u, finished: true }; });
    calendarEvents.forEach(e => { out.events[e.id] = e; });
    keepOrder(dailyChecklist.items.filter(i => !i.completed)); dailyChecklist.items.forEach(i => { out.todos[i.id] = { ...i, order: i.order || 0 }; });
    past.forEach(({ key, ...p }) => { out.past[key] = p; });
    return out;
  }
  function show(s) {
    const take = (r, ...drop) => { const o = { ...r }; ['at', 'since', 'times', ...drop].forEach(k => delete o[k]); return o; }, all = Object.values(s.topics).sort((a, b) => a.id - b.id);
    units = all.filter(u => !u.finished).map(u => take(u)); away = all.filter(u => u.finished).map(u => take(u, 'finished'));
    calendarEvents = Object.values(s.events).sort((a, b) => a.id - b.id).map(e => take(e));
    dailyChecklist = { items: Object.values(s.todos).sort((a, b) => a.order - b.order || a.id - b.id).map(i => take(i)) };
    past = Object.entries(s.past).map(([key, p]) => ({ ...take(p), key })).sort((a, b) => a.day < b.day ? -1 : a.day > b.day ? 1 : 0);
    readToday(); if (ready) redraw();
  }
  // Today's finished reviews, so any of them can still be unchecked, on whichever device it was done
  function readToday() {
    const now = today();
    dailyCompletedReviews = { date: now, reviews: past.filter(p => p.kind === 'review' && p.day === now && p.from !== undefined).map(p => ({ id: p.id, title: p.title, system: p.system, stage: p.stage, previousStage: p.from, previousLastDate: p.fromDate, shaky: p.shaky })) };
  }
  let ready = false, drawnOn = today();
  function redraw() {
    renderAll(); if (tab === 'graph') sky.draw(); drawnOn = today();
  }
  // A new day while the page stays open
  function newDay() { if (drawnOn === today()) return; settle(); const d = new Date(); calendarYear = d.getFullYear(); calendarMonth = d.getMonth(); calendarSelectedDate = today(); redraw(); }
  setInterval(newDay, 30000); document.addEventListener('visibilitychange', () => { if (!document.hidden) newDay(); });

  { const wrap = (box, draw) => () => stay($(box), draw); renderTodayQueue = wrap('#todayTaskList', renderTodayQueue); renderMasterTable = wrap('#masterTableBody', renderMasterTable); renderCalendar = wrap('#calendarGrid', renderCalendar); }

  const api = { collect, show, changed: drawSaved };
  document.addEventListener('DOMContentLoaded', () => {
    Object.keys(F).forEach(n => root.classList.toggle(n, F[n]));
    openForm(F.add); fillSystems();
    $('#btnAddUnit').addEventListener('click', () => { openForm(F.add); saveWord(); if (F.add) names.focus(); });
    $('#btnResetData').onclick = () => { if (!confirm('Delete all your topics, to-dos, events and history?')) return; keep(); units = []; away = []; calendarEvents = []; past = []; dailyCompletedReviews = { date: today(), reviews: [] }; dailyChecklist = { items: [] }; end('Everything is deleted.'); };
    $('#calendarEventForm').addEventListener('submit', () => { const s = $('#calendarEventExam'), last = calendarEvents[calendarEvents.length - 1]; if (F.exam && s.value && last) { last.exam = s.value; saveData(); renderAll(); } s.value = ''; });
    $('#btnToggleTheme').addEventListener('click', () => { const dark = document.body.classList.contains('dark'); small?.document.body.classList.toggle('dark', dark); screen({ dark }); });
    if (logWindow) addEventListener('storage', e => { if (e.key === 'study_tracker_screen') try { document.body.classList.toggle('dark', !!JSON.parse(e.newValue)?.dark); } catch { /* not set */ } });
    if (ui.dark) document.body.classList.add('dark');
    if (!logWindow && (ui.log === false || (ui.log === undefined && innerWidth <= 640))) { $('#questLogHUD').classList.add('hidden'); $('#btnExpandHUD').classList.remove('hidden'); root.classList.add('logshut'); }
    const wanted = ui.tab; if (!logWindow && ['calendar', 'all', 'graph'].includes(wanted)) switchTab(wanted);
    ready = true; redraw(); drawSaved(); Cloud.run();
  });
  return api;
})();
Store.load();
