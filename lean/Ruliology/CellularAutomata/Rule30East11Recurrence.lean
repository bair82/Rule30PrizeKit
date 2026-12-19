module

public import Ruliology.CellularAutomata.Rule30MaskedAnchors

/-!
# East-`11` stride-four recurrence and Problem 1 reduction

A four-tick return of the actual strict-east width-four prefix to decimal `11`
supplies one of two exact switching blocks (`actual_return_switch`,
`actual_switch_iff_return`). Using a compact 32-bit `Nat` bitset observer for
width-four strips (`switchInvariant`, `switchWord_safe`), any run of `N + 1`
stride-four samples equal to `11` is diamond-free in masked observations
(`anchored_unique_of_samples`). Consequently, cofinal arbitrarily long
stride-four runs of east-`11` imply `CofinalDiamondFree` and
`Rule30Prize.Problem1` (`problem1_of_east11_stride4`).

Partial result only; Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30East11Recurrence

set_option autoImplicit false

open Rule30Prize (center Problem1)
open Rule30Jen (cell)
open Rule30MaskedAnchors

abbrev Event4 := Bool × BitVec 4
abbrev Alt4 := BitVec 4 × Bool

def stripStep {w : Nat} (c : Bool) (x : BitVec w) (exterior : Bool) : BitVec w :=
  (x <<< 1) ^^^ (x ||| ((x >>> 1) ||| (if exterior then 1 <<< (w - 1) else 0))) ^^^
    (if c then 1 else 0)

def observation (c : Bool) (x : BitVec 4) : Bool :=
  c || x.getLsbD 0

def advanceAlt (ref : BitVec 4) (c : Bool) (x : Alt4) (exterior : Bool) : Alt4 :=
  (stripStep c x.1 exterior, x.2 || (observation c x.1 != observation c ref))

def altIdx (x : Alt4) : Nat := x.1.toNat * 2 + x.2.toNat

def altOf (k : Fin 32) : Alt4 := (BitVec.ofNat 4 (k.val / 2), k.val % 2 == 1)

theorem altIdx_altOf (k : Fin 32) : altIdx (altOf k) = k.val := by
  decide +revert +kernel

theorem altOf_altIdx (x : Alt4) : altOf ⟨altIdx x, by
    obtain ⟨v, b⟩ := x
    have := v.isLt; cases b <;> simp [altIdx] <;> omega⟩ = x := by
  obtain ⟨v, b⟩ := x
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    have := v.isLt; cases b <;> simp [altOf, altIdx] <;> omega
  · cases b <;> simp [altOf, altIdx]

/-- Compact 32-bit observer state for width-four alternative strips. -/
structure Observer where
  ref : BitVec 4
  mask : Nat
  deriving DecidableEq

def memMask (m : Nat) (x : Alt4) : Bool := m.testBit (altIdx x)

def initial (ref : BitVec 4) : Observer := ⟨ref, 1 <<< altIdx (ref, false)⟩

def stepMaskFrom (ref : BitVec 4) (c : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := stepMaskFrom ref c m k
    if m.testBit k then
      let x : Alt4 := (BitVec.ofNat 4 (k / 2), k % 2 == 1)
      let y0 := advanceAlt ref c x false
      let y1 := advanceAlt ref c x true
      rest ||| (1 <<< altIdx y0) ||| (1 <<< altIdx y1)
    else rest

def advance (s : Observer) (e : Event4) : Observer :=
  ⟨e.2, stepMaskFrom s.ref e.1 s.mask 32⟩

def observe (s : Observer) (es : List Event4) : Observer :=
  es.foldl advance s

def endpoint (ref : BitVec 4) (es : List Event4) : BitVec 4 :=
  es.foldl (fun _ e => e.2) ref

def subMask (a b : Nat) : Bool := (a &&& b) == a

theorem mem_of_subMask {a b : Nat} (h : subMask a b = true) (x : Alt4)
    (ha : memMask a x = true) : memMask b x = true := by
  have heq : a &&& b = a := eq_of_beq h
  have := congrArg (fun n => n.testBit (altIdx x)) heq
  unfold memMask at ha ⊢
  simp only [Nat.testBit_and, ha, Bool.true_and] at this
  exact this

theorem altIdx_lt (x : Alt4) : altIdx x < 32 := by
  obtain ⟨v, b⟩ := x
  have := v.isLt; cases b <;> simp [altIdx] <;> omega

private theorem testBit_one_shl (a b : Nat) : (1 <<< a).testBit b = (a == b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : b ≥ a
  · simp only [h, decide_true, Bool.true_and]
    cases d : b - a with
    | zero =>
      have : a = b := by omega
      simp [this]
    | succ k =>
      have : a ≠ b := by omega
      simp [Nat.testBit_succ, this]
  · have : a ≠ b := by omega
    simp [h, this]
private theorem testBit_stepMaskFrom (ref : BitVec 4) (c : Bool) (m : Nat) (n idx : Nat) :
    (stepMaskFrom ref c m n).testBit idx = true ↔
      ∃ k < n, m.testBit k = true ∧
        ∃ b : Bool, altIdx (advanceAlt ref c (BitVec.ofNat 4 (k / 2), k % 2 == 1) b) = idx := by
  induction n with
  | zero => simp [stepMaskFrom]
  | succ n ih =>
    simp only [stepMaskFrom]
    by_cases hn : m.testBit n = true
    · simp only [hn, ↓reduceIte, Nat.testBit_or, testBit_one_shl, Bool.or_eq_true,
        beq_iff_eq, ih]
      constructor
      · rintro ((⟨k, hk, hmk, b, hb⟩ | h0) | h1)
        · exact ⟨k, by omega, hmk, b, hb⟩
        · exact ⟨n, by omega, hn, false, h0⟩
        · exact ⟨n, by omega, hn, true, h1⟩
      · rintro ⟨k, hk, hmk, b, hb⟩
        by_cases heq : k = n
        · subst k
          cases b
          · exact Or.inl (Or.inr hb)
          · exact Or.inr hb
        · exact Or.inl (Or.inl ⟨k, by omega, hmk, b, hb⟩)
    · have hnf : m.testBit n = false := by cases hm : m.testBit n <;> simp_all
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨k, hk, hmk, b, hb⟩
        exact ⟨k, by omega, hmk, b, hb⟩
      · rintro ⟨k, hk, hmk, b, hb⟩
        by_cases heq : k = n
        · subst k; simp [hnf] at hmk
        · exact ⟨k, by omega, hmk, b, hb⟩

theorem altIdx_inj {x y : Alt4} (h : altIdx x = altIdx y) : x = y := by
  have hx := altOf_altIdx x
  have hy := altOf_altIdx y
  rw [← hx, ← hy]
  congr 1
  exact Fin.ext h

theorem mem_advance {s : Observer} {e : Event4} {y : Alt4} :
    memMask (advance s e).mask y = true ↔
      ∃ x, memMask s.mask x = true ∧ ∃ b : Bool, advanceAlt s.ref e.1 x b = y := by
  unfold memMask advance
  rw [testBit_stepMaskFrom]
  constructor
  · rintro ⟨k, hk, hmk, b, hb⟩
    let x := altOf ⟨k, hk⟩
    exact ⟨x, by
      rw [show altIdx x = k from altIdx_altOf ⟨k, hk⟩]
      exact hmk, b, altIdx_inj hb⟩
  · rintro ⟨x, hx, b, hb⟩
    refine ⟨altIdx x, altIdx_lt x, hx, b, ?_⟩
    have hback := altOf_altIdx x
    change altIdx (advanceAlt s.ref e.1 (altOf ⟨altIdx x, altIdx_lt x⟩) b) = altIdx y
    rw [hback, hb]

inductive AlternativeRun : BitVec 4 → Alt4 → List Event4 → Alt4 → Prop
  | nil (ref x) : AlternativeRun ref x [] x
  | cons {ref x e es last} (b : Bool)
      (tail : AlternativeRun e.2 (advanceAlt ref e.1 x b) es last) :
      AlternativeRun ref x (e :: es) last

theorem observer_exact (es : List Event4) (s : Observer) (y : Alt4) :
    memMask (observe s es).mask y = true ↔
      ∃ x, memMask s.mask x = true ∧ AlternativeRun s.ref x es y := by
  induction es generalizing s with
  | nil =>
    change memMask s.mask y = true ↔ ∃ x, memMask s.mask x = true ∧ AlternativeRun s.ref x [] y
    constructor
    · intro hy; exact ⟨y, hy, .nil _ _⟩
    · rintro ⟨x, hx, h⟩; cases h; exact hx
  | cons e es ih =>
    change memMask (observe (advance s e) es).mask y = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨z, hz, hr⟩
      obtain ⟨x, hx, b, rfl⟩ := mem_advance.mp hz
      exact ⟨x, hx, .cons b hr⟩
    · rintro ⟨x, hx, hr⟩
      cases hr with
      | cons b tail => exact ⟨_, mem_advance.mpr ⟨x, hx, b, rfl⟩, tail⟩

def Safe (ref : BitVec 4) (es : List Event4) : Prop :=
  memMask (observe (initial ref) es).mask (endpoint ref es, true) = false

theorem safe_iff_no_mismatched_run (ref : BitVec 4) (es : List Event4) :
    Safe ref es ↔ ¬ AlternativeRun ref (ref, false) es (endpoint ref es, true) := by
  unfold Safe
  constructor
  · intro hs hrun
    have hm : memMask (observe (initial ref) es).mask (endpoint ref es, true) = true :=
      (observer_exact es (initial ref) _).mpr
        ⟨(ref, false), by simp [memMask, initial], hrun⟩
    rw [hs] at hm; exact Bool.false_ne_true hm
  · intro hno
    cases hb : memMask (observe (initial ref) es).mask (endpoint ref es, true)
    · rfl
    · obtain ⟨x, hx, hr⟩ := (observer_exact es (initial ref) _).mp hb
      simp only [memMask, initial, testBit_one_shl, beq_iff_eq] at hx
      have heq : x = (ref, false) := altIdx_inj hx.symm
      subst x
      exact absurd hr hno

def ObserverLE (s t : Observer) : Prop :=
  s.ref = t.ref ∧ subMask s.mask t.mask = true

instance (s t : Observer) : Decidable (ObserverLE s t) := by
  unfold ObserverLE; infer_instance

theorem advance_mono {s t : Observer} (h : ObserverLE s t) (e : Event4) :
    ObserverLE (advance s e) (advance t e) := by
  refine ⟨rfl, ?_⟩
  unfold subMask
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [Nat.testBit_and]
  cases ha : (advance s e).mask.testBit idx
  · simp
  · simp only [Bool.true_and]
    change (stepMaskFrom s.ref e.1 s.mask 32).testBit idx = true at ha
    change (stepMaskFrom t.ref e.1 t.mask 32).testBit idx = true
    rw [testBit_stepMaskFrom] at ha ⊢
    obtain ⟨k, hk, hmk, b, hb⟩ := ha
    have htm := mem_of_subMask h.2 (altOf ⟨k, hk⟩) (by
      unfold memMask; rw [altIdx_altOf ⟨k, hk⟩]; exact hmk)
    unfold memMask at htm
    rw [altIdx_altOf ⟨k, hk⟩] at htm
    exact ⟨k, hk, htm, b, h.1 ▸ hb⟩

theorem observe_mono {s t : Observer} (h : ObserverLE s t) (es : List Event4) :
    ObserverLE (observe s es) (observe t es) := by
  induction es generalizing s t with
  | nil => exact h
  | cons e es ih => exact ih (advance_mono h e)

theorem observe_append (s : Observer) (a b : List Event4) :
    observe s (a ++ b) = observe (observe s a) b := by
  simp [observe, List.foldl_append]

theorem observe_ref (s : Observer) (es : List Event4) :
    (observe s es).ref = endpoint s.ref es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (advance s e)

/-- The two width-four switching loops. -/
def switchBlock : Bool → List Event4
  | true => [(true, 8), (false, 12), (false, 6), (false, 11)]
  | false => [(false, 9), (false, 15), (false, 1), (false, 11)]

def switchInvariant : Observer :=
  ⟨11,
    (1 <<< altIdx (3, false)) ||| (1 <<< altIdx (5, false)) ||| (1 <<< altIdx (5, true)) |||
    (1 <<< altIdx (9, true)) ||| (1 <<< altIdx (11, false)) ||| (1 <<< altIdx (13, false)) |||
    (1 <<< altIdx (13, true))⟩

theorem switchBlock_endpoint (mode : Bool) : endpoint 11 (switchBlock mode) = 11 := by
  cases mode <;> rfl

theorem switchBlock_preserves (mode : Bool) :
    ObserverLE (observe switchInvariant (switchBlock mode)) switchInvariant := by
  cases mode <;> refine ⟨rfl, ?_⟩ <;> decide +kernel

def switchWord (modes : List Bool) : List Event4 := modes.flatMap switchBlock

theorem switchWord_observer_le (modes : List Bool) :
    ObserverLE (observe switchInvariant (switchWord modes)) switchInvariant := by
  induction modes with
  | nil => exact ⟨rfl, by decide +kernel⟩
  | cons mode modes ih =>
    simp only [switchWord, List.flatMap_cons, observe_append] at *
    have hm := observe_mono (switchBlock_preserves mode) (modes.flatMap switchBlock)
    refine ⟨hm.1.trans ih.1, ?_⟩
    unfold subMask
    rw [beq_iff_eq]
    have hm' : _ &&& _ = _ := eq_of_beq hm.2
    have ih' : _ &&& _ = _ := eq_of_beq ih.2
    apply Nat.eq_of_testBit_eq
    intro i
    have h1 := congrArg (fun n => n.testBit i) hm'
    have h2 := congrArg (fun n => n.testBit i) ih'
    simp only [Nat.testBit_and] at h1 h2 ⊢
    cases hx : (observe (observe switchInvariant (switchBlock mode)) (modes.flatMap switchBlock)).mask.testBit i
    · simp
    · simp only [hx, Bool.true_and] at h1
      rw [h1, Bool.true_and] at h2
      simp [h2]

/-- Every finite concatenation of the exact switching loops is diamond-free. -/
theorem switchWord_safe (modes : List Bool) : Safe 11 (switchWord modes) := by
  have hinit : ObserverLE (initial 11) switchInvariant := by decide +kernel
  have hs := observe_mono hinit (switchWord modes)
  have ht := switchWord_observer_le modes
  have he : endpoint 11 (switchWord modes) = 11 := by
    have hh := hs.1.trans ht.1
    rw [observe_ref] at hh
    exact hh
  unfold Safe
  rw [he]
  cases hb : memMask (observe (initial 11) (switchWord modes)).mask (11, true)
  · rfl
  · have h1 := mem_of_subMask hs.2 (11, true) hb
    have h2 := mem_of_subMask ht.2 (11, true) h1
    have hbad : memMask switchInvariant.mask (11, true) = false := by decide +kernel
    rw [hbad] at h2
    exact absurd h2 Bool.false_ne_true

/-- The gate depends on the first four bits outside the visible width-four strip. -/
def gate (z : Fin 16) : Bool := decide (z.val % 4 ≠ 0 ∨ z.val < 4)

private theorem agrees_four : ∀ (x : Fin 16) (c e : Bool),
    (stripStep c (BitVec.ofFin (w := 4) x) e).toNat =
      Rule30StripCertificates.stripStep 4 c e x.val := by
  decide +kernel

private theorem agrees_eight : ∀ (x : Fin 256) (c e : Bool),
    (stripStep c (BitVec.ofFin (w := 8) x) e).toNat =
      Rule30StripCertificates.stripStep 8 c e x.val := by
  decide +kernel

/-- The actual strict-east strip, encoded nearest cell first. -/
def east (w t : Nat) : BitVec w := BitVec.ofFin (actualStrip w t)

private theorem east_bit (w t i : Nat) (hi : i < w) :
    (east w t).getLsbD i = cell t (0 + 1 + i) :=
  (Rule30StripCertificates.enc_encRow w t 0).2 i hi

private theorem east_step {w : Nat}
    (agree : ∀ (x : Fin (2 ^ w)) (c e : Bool),
      (stripStep c (BitVec.ofFin x) e).toNat =
        Rule30StripCertificates.stripStep w c e x.val) (t : Nat) :
    stripStep (center t) (east w t) (cell t (0 + 1 + w)) = east w (t + 1) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change (stripStep (center t) (BitVec.ofFin (actualStrip w t)) (cell t (0 + 1 + w))).toNat.testBit i = _
  rw [agree, east_bit w (t + 1) i hi]
  exact (Rule30StripCertificates.enc_step (Rule30StripCertificates.enc_encRow w t 0)).2 i hi

private theorem east_truncate (t : Nat) : (east 8 t).setWidth 4 = east 4 t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_setWidth, east_bit 8 t i (by omega), east_bit 4 t i hi]
  simp [hi]

/-- Consecutive actual center inputs and their next width-four eastern strips. -/
def events (s : Nat) : Nat → List Event4
  | 0 => []
  | n + 1 => (center s, east 4 (s + 1)) :: events (s + 1) n

private theorem events_append (s m n : Nat) :
    events s (m + n) = events s m ++ events (s + m) n := by
  induction m generalizing s with
  | zero => simp [events]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega, events, events, ih]
      simp only [List.cons_append]
      rw [show s + 1 + m = s + (m + 1) by omega]

private theorem events_endpoint (s n : Nat) :
    endpoint (east 4 s) (events s n) = east 4 (s + n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      change endpoint (east 4 (s + 1)) (events (s + 1) n) = _
      rw [ih, show s + 1 + n = s + (n + 1) by omega]

private def block (x : BitVec 8) (a b c d e₀ e₁ e₂ e₃ : Bool) : List Event4 :=
  let u := stripStep a x e₀
  let v := stripStep b u e₁
  let y := stripStep c v e₂
  let z := stripStep d y e₃
  [(a, u.setWidth 4), (b, v.setWidth 4), (c, y.setWidth 4), (d, z.setWidth 4)]

/-- All 16 outer prefixes, 16 center words, and 16 exterior histories. -/
private theorem block_return : ∀ (z : Fin 16) (a b c d e₀ e₁ e₂ e₃ : Bool),
    let es := block (BitVec.ofNat 8 (11 + 16 * z.val)) a b c d e₀ e₁ e₂ e₃
    endpoint 11 es = 11 → es = switchBlock (gate z) := by
  decide +kernel

private theorem east_block (s : Nat) :
    block (east 8 s) (center s) (center (s + 1)) (center (s + 2)) (center (s + 3))
      (cell s 9) (cell (s + 1) 9) (cell (s + 2) 9) (cell (s + 3) 9) = events s 4 := by
  have step (t : Nat) : stripStep (center t) (east 8 t) (cell t 9) = east 8 (t + 1) :=
    east_step (w := 8) agrees_eight t
  simp only [block, ← east_truncate, events, step]

/-- Every actual return from 11 to 11 gives the exact center driver and the
intermediate eastern states of a switching block. -/
theorem actual_return_switch (s : Nat) (start : east 4 s = 11)
    (finish : east 4 (s + 4) = 11) : ∃ q, events s 4 = switchBlock q := by
  have low : (east 8 s).toNat % 16 = 11 := congrArg BitVec.toNat
    ((east_truncate s).trans start)
  let z : Fin 16 := ⟨(east 8 s).toNat / 16, by
    have := (east 8 s).isLt
    omega⟩
  have packed : BitVec.ofNat 8 (11 + 16 * z.val) = east 8 s := by
    apply BitVec.eq_of_toNat_eq
    have split := Nat.mod_add_div (east 8 s).toNat 16
    rw [low] at split
    rw [show 11 + 16 * z.val = (east 8 s).toNat from split]
    simp
  refine ⟨gate z, ?_⟩
  have chart := block_return z (center s) (center (s + 1)) (center (s + 2))
    (center (s + 3)) (cell s 9) (cell (s + 1) 9) (cell (s + 2) 9) (cell (s + 3) 9)
  dsimp only at chart
  rw [packed, east_block] at chart
  apply chart
  calc
    endpoint 11 (events s 4) = endpoint (east 4 s) (events s 4) :=
      congrArg (fun x => endpoint x (events s 4)) start.symm
    _ = east 4 (s + 4) := events_endpoint s 4
    _ = 11 := finish

theorem actual_switch_iff_return (s : Nat) (start : east 4 s = 11) :
    (∃ q, events s 4 = switchBlock q) ↔ east 4 (s + 4) = 11 := by
  constructor
  · rintro ⟨q, hq⟩
    rw [← events_endpoint s 4, start, hq, switchBlock_endpoint]
  · exact actual_return_switch s start

private theorem sampled_switch_word (s n : Nat)
    (samples : ∀ j ≤ n, east 4 (s + 4 * j) = 11) :
    ∃ qs, events s (4 * n) = switchWord qs := by
  induction n generalizing s with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
      have start : east 4 s = 11 := by simpa using samples 0 (by omega)
      have next : east 4 (s + 4) = 11 := by simpa using samples 1 (by omega)
      obtain ⟨q, hq⟩ := actual_return_switch s start next
      obtain ⟨qs, hqs⟩ := ih (s + 4) (fun j hj => by
        rw [show s + 4 + 4 * j = s + 4 * (j + 1) by omega]
        exact samples (j + 1) (by omega))
      refine ⟨q :: qs, ?_⟩
      rw [show 4 * (n + 1) = 4 + 4 * n by omega, events_append, hq, hqs]
      rfl

private theorem alternative_run (s n : Nat) (alt : Nat → Fin 16) (flag : Bool)
    (steps : ∀ j < n, StripEdge 4 (center (s + j)) (alt j) (alt (j + 1))) :
    ∃ last : Bool, AlternativeRun (east 4 s) (BitVec.ofFin (w := 4) (alt 0), flag)
        (events s n) (BitVec.ofFin (w := 4) (alt n), last) ∧
      (flag = true → last = true) ∧
      ∀ j < n, observation (center (s + j)) (BitVec.ofFin (w := 4) (alt j)) ≠
        observation (center (s + j)) (east 4 (s + j)) → last = true := by
  induction n generalizing s alt flag with
  | zero =>
      exact ⟨flag, .nil _ _, id, fun _ hj => by omega⟩
  | succ n ih =>
      obtain ⟨e, he⟩ := steps 0 (by omega)
      let mismatch := observation (center s) (BitVec.ofFin (w := 4) (alt 0)) != observation (center s) (east 4 s)
      obtain ⟨last, tail, sticky, witness⟩ :=
        ih (s + 1) (fun j => alt (j + 1)) (flag || mismatch) (fun j hj => by
          simpa only [show ∀ j : Nat, s + 1 + j = s + (j + 1) by omega] using steps (j + 1) (by omega))
      have step : stripStep (center s) (BitVec.ofFin (w := 4) (alt 0)) e = BitVec.ofFin (w := 4) (alt 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [agrees_four]
        simpa using he
      refine ⟨last, .cons e ?_, ?_, ?_⟩
      · simpa only [advanceAlt, step, mismatch] using tail
      · intro hf
        exact sticky (by simp [hf])
      · intro j hj hm
        cases j with
        | zero =>
            apply sticky
            have : mismatch = true := by simpa [mismatch] using hm
            simp [this]
        | succ j =>
            apply witness j (by omega)
            simpa only [show s + 1 + j = s + (j + 1) by omega] using hm

/-- A window of stride-four samples equal to 11 is diamond-free in masked
observations, even against all exterior controls on the width-four strip. -/
theorem anchored_unique_of_samples (s n : Nat)
    (samples : ∀ j ≤ n, east 4 (s + 4 * j) = 11) :
    AnchoredStripUnique 4 s (4 * n) := by
  obtain ⟨qs, hqs⟩ := sampled_switch_word s n samples
  have start : east 4 s = 11 := by simpa using samples 0 (by omega)
  have safe : Safe (east 4 s) (events s (4 * n)) := by
    rw [start, hqs]
    exact switchWord_safe qs
  intro alt steps a₀ aₙ j hj
  apply Classical.byContradiction
  intro hm
  obtain ⟨flag, run, _, hit⟩ := alternative_run s (4 * n) alt false steps
  have obs : observation (center (s + j)) (east 4 (s + j)) =
      Rule30MaskedJen.orCol 0 (s + j) := by
    unfold observation Rule30MaskedJen.orCol
    rw [east_bit 4 (s + j) 0 (by decide)]
    rfl
  have bad : flag = true := hit j hj (by
    rw [obs]
    exact hm)
  rw [a₀, aₙ, bad] at run
  exact (safe_iff_no_mismatched_run _ _).mp safe (by
    rw [events_endpoint]
    exact run)

/-- Arbitrarily long, arbitrarily late stride-four runs of the actual
strict-east prefix `11` (decimal). -/
def CofinalEast11Stride4 : Prop :=
  ∀ N T : Nat, ∃ s ≥ T, ∀ j ≤ N, east 4 (s + 4 * j) = 11

theorem cofinal_diamond_free_of_east11_stride4
    (samples : CofinalEast11Stride4) : CofinalDiamondFree := by
  refine ⟨4, by decide, fun N T => ?_⟩
  obtain ⟨s, late, hs⟩ := samples N T
  exact ⟨s, late, 4 * N, by omega, anchored_unique_of_samples s N hs⟩

theorem problem1_of_east11_stride4 (samples : CofinalEast11Stride4) : Problem1 :=
  problem1_of_cofinal_diamond_free (cofinal_diamond_free_of_east11_stride4 samples)

end Ruliology.CellularAutomata.Rule30East11Recurrence
