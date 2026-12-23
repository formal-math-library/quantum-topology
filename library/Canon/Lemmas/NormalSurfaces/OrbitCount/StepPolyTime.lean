/-
A step of orbit counting, in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.NatDiff
import Canon.Lemmas.Complexity.PolyTime.NatGcd
import Canon.Lemmas.Complexity.PolyTime.TakeWhile
import Canon.Lemmas.NormalSurfaces.OrbitCount.Basic
import Canon.Lemmas.NormalSurfaces.PolyTimeTools
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# A step of orbit counting is computed in polynomial time

A pairing is written by its five fields, a state by its five fields, and an integer by its
positive and its negative part.  The moves on pairings and the step of orbit counting are then
computed in polynomial time, each field with binary numerals.

## Main results

* `NormalSurfaces.OrbitCount.polyTime_step`, `NormalSurfaces.OrbitCount.polyTime_start`.
-/

namespace NormalSurfaces.OrbitCount

open Complexity Complexity.PCode

/-- A pairing is written by its fields. -/
instance instPCodePairing : PCode Pairing :=
  PCode.ofInjective (fun p => (p.low, p.high, p.width, p.rev, p.odd)) fun p q h => by
    cases p; cases q; simp_all

/-- An integer is written by its positive and its negative part. -/
@[reducible] def intCode : PCode ℤ :=
  PCode.ofInjective NatDiff.ofInt (Function.LeftInverse.injective NatDiff.val_ofInt)

attribute [local instance] intCode

/-- A state is written by its fields. -/
instance instPCodeState {M : Type} [PCode M] : PCode (State M) :=
  PCode.ofInjective (fun s => (s.bound, s.pairings, s.weight, s.mark, s.found)) fun s t h => by
    cases s; cases t; simp_all

variable {α : Type} [PCode α]

/-! ### Integers -/

/-- The two parts of an integer are at hand. -/
theorem polyTime_ofInt {f : α → ℤ} (hf : PolyTime f) : PolyTime fun a => NatDiff.ofInt (f a) :=
  hf

/-- An integer is computed with the two parts of its normal form. -/
theorem polyTime_of_norm {f : α → ℤ} {g : α → NatDiff} (hg : PolyTime g)
    (h : ∀ a, (g a).val = f a) : PolyTime f :=
  show PolyTime fun a => NatDiff.ofInt (f a) from
    (PolyTime.natDiffNorm hg).congr fun a => by rw [NatDiff.norm_eq_ofInt, h]

/-- A sum of two integers. -/
@[fun_prop]
theorem polyTime_intAdd {f g : α → ℤ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a + g a :=
  polyTime_of_norm ((((polyTime_ofInt hf).fst).add (polyTime_ofInt hg).fst).prodMk
    (((polyTime_ofInt hf).snd).add (polyTime_ofInt hg).snd)) fun a => by
      simp only [NatDiff.val, NatDiff.ofInt]
      omega

/-- The opposite of an integer. -/
@[fun_prop]
theorem polyTime_intNeg {f : α → ℤ} (hf : PolyTime f) : PolyTime fun a => -f a :=
  polyTime_of_norm (PolyTime.natDiffNeg (polyTime_ofInt hf)) fun a => by
    rw [NatDiff.neg_ofInt, NatDiff.val_ofInt]

/-- The difference of two numbers as an integer. -/
@[fun_prop]
theorem polyTime_intNatDiff {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a : ℤ) - g a :=
  polyTime_of_norm (hf.prodMk hg) fun _ => rfl

/-- A multiple of an integer. -/
@[fun_prop]
theorem polyTime_intSMul {c : α → ℕ} {f : α → ℤ} (hc : PolyTime c) (hf : PolyTime f) :
    PolyTime fun a => c a • f a :=
  polyTime_of_norm ((hc.mul (polyTime_ofInt hf).fst).prodMk (hc.mul (polyTime_ofInt hf).snd))
    fun a => by
      conv_rhs => rw [← NatDiff.val_ofInt (f a)]
      simp only [NatDiff.val, nsmul_eq_mul]
      push_cast
      ring

/-- Whether an integer is positive. -/
@[fun_prop]
theorem polyTime_intPos {f : α → ℤ} (hf : PolyTime f) : PolyTime fun a => decide (0 < f a) :=
  ((polyTime_const 0).natLT (polyTime_ofInt hf).fst).congr fun a => by
    simp [NatDiff.ofInt]

/-- Whether an integer is negative. -/
@[fun_prop]
theorem polyTime_intIsNeg {f : α → ℤ} (hf : PolyTime f) : PolyTime fun a => decide (f a < 0) :=
  ((polyTime_const 0).natLT (polyTime_ofInt hf).snd).congr fun a => by
    simp [NatDiff.ofInt]

/-- The absolute value of an integer. -/
@[fun_prop]
theorem polyTime_intNatAbs {f : α → ℤ} (hf : PolyTime f) : PolyTime fun a => (f a).natAbs :=
  ((polyTime_ofInt hf).fst.add (polyTime_ofInt hf).snd).congr fun a => by
    simp only [NatDiff.ofInt]
    omega

/-- A sum of a list of integers. -/
@[fun_prop]
theorem polyTime_intSum {f : α → List ℤ} (hf : PolyTime f) : PolyTime fun a => (f a).sum := by
  have h : ∀ g : NatDiff → ℕ, PolyTime g →
      PolyTime fun a => ((f a).map fun z => g (NatDiff.ofInt z)).sum := fun g hg =>
    polyTime_listSum (PolyTime.map (g := fun (_ : α) z => g (NatDiff.ofInt z))
      (hg.comp (polyTime_ofInt PolyTime.snd')) hf)
  refine polyTime_of_norm ((h _ PolyTime.fst').prodMk (h _ PolyTime.snd')) fun a => ?_
  induction f a with
  | nil => simp [NatDiff.val]
  | cons z l ih =>
    simp only [NatDiff.val, List.map_cons, List.sum_cons] at ih ⊢
    have := NatDiff.val_ofInt z
    simp only [NatDiff.val] at this
    omega

/-! ### Truth values and choices along a list -/

/-- The exclusive or of two truth values. -/
@[fun_prop]
theorem polyTime_boolXor {u v : α → Bool} (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => Bool.xor (u a) (v a) :=
  (PolyTime.bif hu hv.bnot hv).congr fun a => by cases u a <;> simp

/-- The equality of two truth values. -/
@[fun_prop]
theorem polyTime_boolBeq {u v : α → Bool} (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => u a == v a :=
  (PolyTime.bif hu hv hv.bnot).congr fun a => by cases u a <;> cases v a <;> rfl

/-- Whether a truth value holds. -/
@[fun_prop]
theorem polyTime_boolDecide {u : α → Bool} (hu : PolyTime u) :
    PolyTime fun a => decide (u a = true) :=
  hu.congr fun a => (Bool.decide_coe (u a)).symm

/-- A value as an option. -/
@[fun_prop]
theorem polyTime_optionSome {β : Type} [PCode β] {f : α → β} (hf : PolyTime f) :
    PolyTime fun a => some (f a) :=
  (hf.cons (polyTime_const [])).head?.congr fun _ => rfl

/-- A fold that at each member keeps its value or takes the member is computed in polynomial
time. -/
theorem polyTime_foldl_choice {β : Type} [PCode β] {f : α → β → β → β} {init : α → β}
    {l : α → List β} (hf : PolyTime fun p : α × β × β => f p.1 p.2.1 p.2.2)
    (hinit : PolyTime init) (hl : PolyTime l) (hchoice : ∀ a b x, f a b x = b ∨ f a b x = x) :
    PolyTime fun a => (l a).foldl (f a) (init a) := by
  obtain ⟨q, hq⟩ := hinit.size_le
  obtain ⟨r, hr⟩ := hl.size_le
  refine polyTime_foldl_of_invariant hf hinit hl (fun a _ b => b = init a ∨ b ∈ l a) (q + r)
    (fun a => .inl rfl) (fun a i b hi hb => ?_) fun a i b _ hb => ?_
  · rcases hchoice a b (l a)[i] with h | h <;> rw [h]
    · exact hb
    · exact .inr (List.getElem_mem hi)
  · rw [Polynomial.eval_add]
    rcases hb with rfl | hb
    · exact (hq a).trans (Nat.le_add_right _ _)
    · exact ((size_le_of_mem hb).trans (hr a)).trans (Nat.le_add_left _ _)

/-- The smallest of a start value and the members of a list. -/
@[fun_prop]
theorem polyTime_foldlMin {l : α → List ℕ} {z : α → ℕ} (hl : PolyTime l) (hz : PolyTime z) :
    PolyTime fun a => (l a).foldl min (z a) :=
  polyTime_foldl_choice (f := fun _ => min) (by fun_prop) hz hl fun _ b x => min_choice b x

/-! ### Pairings -/

/-- A pairing from its fields. -/
@[fun_prop]
theorem polyTime_pairingMk {l h w : α → ℕ} {r o : α → Bool} (hl : PolyTime l) (hh : PolyTime h)
    (hw : PolyTime w) (hr : PolyTime r) (ho : PolyTime o) :
    PolyTime fun a => (⟨l a, h a, w a, r a, o a⟩ : Pairing) :=
  show PolyTime fun a => (l a, h a, w a, r a, o a) from
    hl.prodMk (hh.prodMk (hw.prodMk (hr.prodMk ho)))

section Fields

variable {f : α → Pairing}

/-- The fields of a pairing. -/
theorem polyTime_pairingFields (hf : PolyTime f) :
    PolyTime fun a => ((f a).low, (f a).high, (f a).width, (f a).rev, (f a).odd) :=
  hf

/-- The start of the lower interval. -/
@[fun_prop]
theorem polyTime_low (hf : PolyTime f) : PolyTime fun a => (f a).low :=
  (polyTime_pairingFields hf).fst

/-- The start of the higher interval. -/
@[fun_prop]
theorem polyTime_high (hf : PolyTime f) : PolyTime fun a => (f a).high :=
  (polyTime_pairingFields hf).snd.fst

/-- The length of the intervals. -/
@[fun_prop]
theorem polyTime_width (hf : PolyTime f) : PolyTime fun a => (f a).width :=
  (polyTime_pairingFields hf).snd.snd.fst

/-- Whether a pairing reverses. -/
@[fun_prop]
theorem polyTime_rev (hf : PolyTime f) : PolyTime fun a => (f a).rev :=
  (polyTime_pairingFields hf).snd.snd.snd.fst

/-- The parity of a pairing. -/
@[fun_prop]
theorem polyTime_odd (hf : PolyTime f) : PolyTime fun a => (f a).odd :=
  (polyTime_pairingFields hf).snd.snd.snd.snd

/-- The end of the higher interval. -/
@[fun_prop]
theorem polyTime_top (hf : PolyTime f) : PolyTime fun a => (f a).top := by
  unfold Pairing.top
  fun_prop

/-- The length of the translation. -/
@[fun_prop]
theorem polyTime_shift (hf : PolyTime f) : PolyTime fun a => (f a).shift := by
  unfold Pairing.shift
  fun_prop

end Fields

/-- Equality of two pairings. -/
@[fun_prop]
theorem polyTime_pairingEq {f g : α → Pairing} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a = g a) := by
  have h : PolyTime fun a => decide ((f a).low = (g a).low) && decide ((f a).high = (g a).high) &&
      decide ((f a).width = (g a).width) && ((f a).rev == (g a).rev) &&
      ((f a).odd == (g a).odd) := by
    fun_prop
  exact h.congr fun a => by
    cases f a; cases g a
    simp [Bool.decide_and, beq_eq_decide, Bool.and_assoc]

/-- The greatest end of a higher interval. -/
@[fun_prop]
theorem polyTime_maxTop {l : α → List Pairing} (hl : PolyTime l) :
    PolyTime fun a => State.maxTop (l a) :=
  polyTime_foldl_choice (f := fun _ => max) (by fun_prop) (polyTime_const 0)
    (PolyTime.map (g := fun (_ : α) p => p.top) (by fun_prop) hl) fun _ b x => max_choice b x

/-- A list of pairings without one member. -/
@[fun_prop]
theorem polyTime_erase {l : α → List Pairing} {p : α → Pairing} (hl : PolyTime l)
    (hp : PolyTime p) : PolyTime fun a => (l a).erase (p a) := by
  have hk : PolyTime fun a => ((l a).takeWhile fun q => !decide (q = p a)).length :=
    PolyTime.natLength (PolyTime.takeWhile (p := fun a q => !decide (q = p a)) (by fun_prop) hl)
  refine (polyTime_eraseIdx hl hk).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons q m ih =>
    by_cases h : q = p a
    · simp [h]
    · simp [h, ih]

/-- The interval into which an interval is moved down. -/
@[fun_prop]
theorem polyTime_pull {g : α → Pairing} {u w : α → ℕ} (hg : PolyTime g) (hu : PolyTime u)
    (hw : PolyTime w) : PolyTime fun a => (g a).pull (u a) (w a) := by
  have h : PolyTime fun a => bif (g a).rev then
      ((g a).low + ((g a).high + (g a).width - (u a + w a)), true, (g a).odd) else
      (u a - (u a - (g a).low) / (g a).shift * (g a).shift, false,
        ((u a - (g a).low) / (g a).shift % 2 == 1) && (g a).odd) := by
    fun_prop
  exact h.congr fun a => by
    cases hr : (g a).rev <;> simp [Pairing.pull, hr]

/-- The normal form of a pairing. -/
@[fun_prop]
theorem polyTime_normalise {f : α → Pairing} (hf : PolyTime f) :
    PolyTime fun a => (f a).normalise := by
  have key : PolyTime Pairing.normalise := by
    unfold Pairing.normalise
    simp only []
    fun_prop
  exact key.comp hf

/-- A pairing moved down by another. -/
@[fun_prop]
theorem polyTime_transmit {g p : α → Pairing} (hg : PolyTime g) (hp : PolyTime p) :
    PolyTime fun a => (g a).transmit (p a) := by
  unfold Pairing.transmit
  simp only []
  fun_prop

/-- A pairing cut down. -/
@[fun_prop]
theorem polyTime_cut {g : α → Pairing} {e : α → ℕ} (hg : PolyTime g) (he : PolyTime e) :
    PolyTime fun a => (g a).cut (e a) := by
  unfold Pairing.cut
  fun_prop

/-- Whether two translations are to be merged. -/
@[fun_prop]
theorem polyTime_canMerge {p q : α → Pairing} (hp : PolyTime p) (hq : PolyTime q) :
    PolyTime fun a => (p a).canMerge (q a) := by
  unfold Pairing.canMerge
  fun_prop

/-- The merged translation. -/
@[fun_prop]
theorem polyTime_merge {p q : α → Pairing} (hp : PolyTime p) (hq : PolyTime q) :
    PolyTime fun a => (p a).merge (q a) := by
  unfold Pairing.merge
  simp only []
  fun_prop

/-! ### Jumps -/

/-- A value of a function given by its jumps. -/
@[fun_prop]
theorem polyTime_valueAt {J : α → List (ℕ × ℤ)} {i : α → ℕ} (hJ : PolyTime J) (hi : PolyTime i) :
    PolyTime fun a => valueAt (J a) (i a) :=
  polyTime_intSum (PolyTime.map (g := fun (_ : α) (j : ℕ × ℤ) => j.2) (by fun_prop)
    (PolyTime.filter (p := fun a (j : ℕ × ℤ) => decide (j.1 ≤ i a)) (by fun_prop) hJ))

/-- The jumps of marked intervals. -/
@[fun_prop]
theorem polyTime_markJumps {L : α → List (ℕ × ℕ)} (hL : PolyTime L) :
    PolyTime fun a => markJumps (L a) :=
  PolyTime.flatMap (g := fun (_ : α) (l : ℕ × ℕ) => [(l.1, (1 : ℤ)), (l.2, -1)]) (by fun_prop) hL

/-- Folded jumps. -/
@[fun_prop]
theorem polyTime_fold {g : α → Pairing} {e : α → ℕ} {J : α → List (ℕ × ℤ)} (hg : PolyTime g)
    (he : PolyTime e) (hJ : PolyTime J) : PolyTime fun a => fold (g a) (e a) (J a) := by
  unfold fold
  simp only []
  fun_prop

/-! ### States -/

/-- A state from its fields. -/
@[fun_prop]
theorem polyTime_stateMk {b : α → ℕ} {ps : α → List Pairing} {w m : α → List (ℕ × ℤ)}
    {f : α → List (ℕ × ℤ × Bool)} (hb : PolyTime b) (hps : PolyTime ps) (hw : PolyTime w)
    (hm : PolyTime m) (hf : PolyTime f) :
    PolyTime fun a => (⟨b a, ps a, w a, m a, f a⟩ : State ℤ) :=
  show PolyTime fun a => (b a, ps a, w a, m a, f a) from
    hb.prodMk (hps.prodMk (hw.prodMk (hm.prodMk hf)))

section Fields

variable {f : α → State ℤ}

/-- The fields of a state. -/
theorem polyTime_stateFields (hf : PolyTime f) :
    PolyTime fun a => ((f a).bound, (f a).pairings, (f a).weight, (f a).mark, (f a).found) :=
  hf

/-- The bound of a state. -/
@[fun_prop]
theorem polyTime_bound (hf : PolyTime f) : PolyTime fun a => (f a).bound :=
  (polyTime_stateFields hf).fst

/-- The pairings of a state. -/
@[fun_prop]
theorem polyTime_pairings (hf : PolyTime f) : PolyTime fun a => (f a).pairings :=
  (polyTime_stateFields hf).snd.fst

/-- The weight of a state. -/
@[fun_prop]
theorem polyTime_weight (hf : PolyTime f) : PolyTime fun a => (f a).weight :=
  (polyTime_stateFields hf).snd.snd.fst

/-- The marks of a state. -/
@[fun_prop]
theorem polyTime_mark (hf : PolyTime f) : PolyTime fun a => (f a).mark :=
  (polyTime_stateFields hf).snd.snd.snd.fst

/-- The orbits found. -/
@[fun_prop]
theorem polyTime_found (hf : PolyTime f) : PolyTime fun a => (f a).found :=
  (polyTime_stateFields hf).snd.snd.snd.snd

/-- The pairs that can be merged. -/
@[fun_prop]
theorem polyTime_mergeable (hf : PolyTime f) : PolyTime fun a => (f a).mergeable := by
  unfold State.mergeable
  fun_prop

/-- A merge. -/
@[fun_prop]
theorem polyTime_mergeStep {p q : α → Pairing} (hf : PolyTime f) (hp : PolyTime p)
    (hq : PolyTime q) : PolyTime fun a => (f a).mergeStep (p a) (q a) := by
  unfold State.mergeStep
  fun_prop

/-- The removal of single orbits. -/
@[fun_prop]
theorem polyTime_staticStep {t : α → ℕ} (hf : PolyTime f) (ht : PolyTime t) :
    PolyTime fun a => (f a).staticStep (t a) := by
  unfold State.staticStep
  simp only []
  fun_prop

/-- The leader of a state. -/
@[fun_prop]
theorem polyTime_leader (hf : PolyTime f) : PolyTime fun a => (f a).leader := by
  let c : Option Pairing → Option Pairing → Option Pairing := fun r x =>
    bif r.elim true (fun g => x.elim false fun p => decide (g.width < p.width)) then x else r
  have hc : PolyTime fun p : α × Option Pairing × Option Pairing => c p.2.1 p.2.2 := by
    simp only [c]
    fun_prop
  have hl : PolyTime fun a => (((f a).pairings.filter fun p => p.top == (f a).bound)).map some :=
    PolyTime.map (g := fun (_ : α) (p : Pairing) => some p)
      (polyTime_optionSome PolyTime.snd')
      (PolyTime.filter (p := fun a (p : Pairing) => p.top == (f a).bound) (by fun_prop)
        (by fun_prop))
  refine (polyTime_foldl_choice (f := fun _ => c) hc (polyTime_const none) hl fun _ b x => ?_).congr
    fun a => ?_
  · simp only [c]
    cases Option.elim b true _ <;> simp
  · rw [List.foldl_map, State.leader]
    congr 1
    funext r p
    rcases r with _ | g
    · rfl
    · simp [c, Bool.cond_decide]

/-- Moving everything down by the leader. -/
@[fun_prop]
theorem polyTime_leadStep {g : α → Pairing} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).leadStep (g a) := by
  unfold State.leadStep
  simp only []
  fun_prop

/-- **A step of orbit counting is computed in polynomial time.** -/
@[fun_prop]
theorem polyTime_step (hf : PolyTime f) : PolyTime fun a => (f a).step := by
  have hstatic : PolyTime fun a => (f a).staticStep (State.maxTop (f a).pairings) := by fun_prop
  have hlead : PolyTime fun a => (f a).leader.elim (f a) fun g => (f a).leadStep g :=
    polyTime_optionElim (g := fun a g => (f a).leadStep g) (by fun_prop) (by fun_prop) hf
  have hrest : PolyTime fun a => if State.maxTop (f a).pairings < (f a).bound then
      (f a).staticStep (State.maxTop (f a).pairings) else
      (f a).leader.elim (f a) fun g => (f a).leadStep g :=
    PolyTime.ite (PolyTime.natLT (by fun_prop) (by fun_prop)) hstatic hlead
  refine (polyTime_optionElim (g := fun a (r : Pairing × Pairing) => (f a).mergeStep r.1 r.2)
    (f := fun a => (f a).mergeable.head?) (by fun_prop) (by fun_prop) hrest).congr fun a => ?_
  unfold State.step
  cases (f a).mergeable.head? <;> simp only [Option.elim_none, Option.elim_some]
  cases (f a).leader <;> rfl

end Fields

/-- The state at the start. -/
@[fun_prop]
theorem polyTime_start {N : α → ℕ} {ps : α → List Pairing} {w m : α → List (ℕ × ℤ)}
    (hN : PolyTime N) (hps : PolyTime ps) (hw : PolyTime w) (hm : PolyTime m) :
    PolyTime fun a => State.start (N a) (ps a) (w a) (m a) := by
  unfold State.start
  fun_prop

end NormalSurfaces.OrbitCount
