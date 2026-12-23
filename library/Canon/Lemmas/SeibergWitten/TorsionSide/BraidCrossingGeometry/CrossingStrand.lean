/-
Closed braids whose steps are drawn along arbitrary paths.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed braids with steps drawn along paths

During the letter `(i, b)` the two strands of a geometric braid are at `i + 1 / 2 ∓ z / 2`, where
`z` runs along a half circle from `1` to `-1`.  A step lets `z` run along any smooth path from `1`
to `-1`, exchanging the pair, or back to `1`, leaving it, in the punctured strip `|re z| ≤ 1`,
`z ≠ 0`.  Steps are performed one after the other, one unit of depth each, and wound around the
axis.  Lists of steps whose paths are joined by segments in the punctured strip give isotopic
links, so steps joined to the half circles of a word give closures of its braid.

## Main definitions

* `SeibergWitten.TorsionSide.IsStepPath`: the paths along which a step may be drawn.
* `SeibergWitten.TorsionSide.BraidStep`: the steps.
* `SeibergWitten.TorsionSide.stepStrand`: the strands of a list of steps.
* `SeibergWitten.TorsionSide.stepLink`: the link of the strands wound around the axis.

## Main results

* `SeibergWitten.TorsionSide.stepLink_isotopic`: segments of paths give isotopies.
* `SeibergWitten.TorsionSide.isClosure_stepLink`: closures of the braid of a word.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

open Braid Braid.ClosedBraid

variable {n : ℕ}

/-- The points of the slots when the pair `i`, `i + 1` is at `i + 1 / 2 ∓ z / 2`. -/
def slotPoint (i : Fin (n - 1)) (z : ℂ) (q : Fin n) : ℂ :=
  if q.val = i.val then (i.val : ℂ) + 1 / 2 - 1 / 2 * z
  else if q.val = i.val + 1 then (i.val : ℂ) + 1 / 2 + 1 / 2 * z
  else (q.val : ℂ)

/-- The point of the slot `i`. -/
theorem slotPoint_left {i : Fin (n - 1)} {q : Fin n} (hq : q.val = i.val) (z : ℂ) :
    slotPoint i z q = (i.val : ℂ) + 1 / 2 - 1 / 2 * z :=
  if_pos hq

/-- The point of the slot `i + 1`. -/
theorem slotPoint_right {i : Fin (n - 1)} {q : Fin n} (hq : q.val = i.val + 1) (z : ℂ) :
    slotPoint i z q = (i.val : ℂ) + 1 / 2 + 1 / 2 * z := by
  rw [slotPoint, if_neg (by omega), if_pos hq]

/-- The other slots stay where they are. -/
theorem slotPoint_other {i : Fin (n - 1)} {q : Fin n} (hq : q.val ≠ i.val)
    (hq' : q.val ≠ i.val + 1) (z : ℂ) : slotPoint i z q = (q.val : ℂ) := by
  rw [slotPoint, if_neg hq, if_neg hq']

/-- The half turn of a letter runs along its half circle. -/
theorem halfTurn_eq_slotPoint (i : Fin (n - 1)) (b : Bool) (q : Fin n) (s : ℝ) :
    halfTurn (i, b) q s = slotPoint i (Complex.exp (turnAngle b s * Complex.I)) q :=
  rfl

/-- The points depend affinely on `z`. -/
theorem slotPoint_segment (i : Fin (n - 1)) (a : ℝ) (z z' : ℂ) (q : Fin n) :
    (1 - a) • slotPoint i z q + a • slotPoint i z' q =
      slotPoint i ((1 - a) • z + a • z') q := by
  simp only [slotPoint, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

/-- The points stay left of the last slot. -/
theorem slotPoint_re_le (i : Fin (n - 1)) {z : ℂ} (hz : |z.re| ≤ 1) (q : Fin n) :
    (slotPoint i z q).re ≤ (n : ℝ) - 1 := by
  have h := abs_le.1 hz
  have hi : (i.val : ℝ) + 2 ≤ n := by
    have : i.val + 2 ≤ n := by omega
    exact_mod_cast this
  have hq : (q.val : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
  unfold slotPoint
  split_ifs <;> simp <;> linarith

/-- In the punctured strip distinct slots have distinct points. -/
theorem slotPoint_injective (i : Fin (n - 1)) {z : ℂ} (hz : |z.re| ≤ 1) (h0 : z ≠ 0) :
    Function.Injective (slotPoint i z) := by
  have hzr := abs_le.1 hz
  have key : ∀ q q' : Fin n, (q.val = i.val ∨ q.val = i.val + 1) →
      ¬(q'.val = i.val ∨ q'.val = i.val + 1) → slotPoint i z q ≠ slotPoint i z q' := by
    intro q q' hq hq' e
    have e' := congrArg Complex.re e
    have hsep : (q'.val : ℝ) + 1 ≤ i.val ∨ (i.val : ℝ) + 2 ≤ q'.val := by
      rcases Nat.lt_or_ge q'.val i.val with h | h
      · left; exact_mod_cast h
      · right
        have : i.val + 2 ≤ q'.val := by omega
        exact_mod_cast this
    rw [slotPoint_other (fun h => hq' (.inl h)) (fun h => hq' (.inr h))] at e'
    rcases hq with hq | hq <;>
      [rw [slotPoint_left hq] at e'; rw [slotPoint_right hq] at e'] <;>
      simp at e' <;> rcases hsep with h | h <;> linarith
  intro q q' e
  by_cases h : q.val = i.val ∨ q.val = i.val + 1
  · by_cases h' : q'.val = i.val ∨ q'.val = i.val + 1
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Fin.ext (by omega)
      · rw [slotPoint_left h, slotPoint_right h'] at e
        exact absurd (by linear_combination -e) h0
      · rw [slotPoint_right h, slotPoint_left h'] at e
        exact absurd (by linear_combination e) h0
      · exact Fin.ext (by omega)
    · exact absurd e (key q q' h h')
  · by_cases h' : q'.val = i.val ∨ q'.val = i.val + 1
    · exact absurd e.symm (key q' q h' h)
    · rw [not_or] at h h'
      rw [slotPoint_other h.1 h.2, slotPoint_other h'.1 h'.2] at e
      exact Fin.ext (by exact_mod_cast e)

/-- Negating `z` exchanges the two slots. -/
theorem slotPoint_neg (i : Fin (n - 1)) (z : ℂ) (q : Fin n) :
    slotPoint i (-z) q = slotPoint i z (BraidGroup.adjSwap n i q) := by
  by_cases h : q.val = i.val
  · rw [slotPoint_left h, slotPoint_right (by rw [adjSwap_val_left i h])]
    ring
  by_cases h' : q.val = i.val + 1
  · rw [slotPoint_right h', slotPoint_left (by rw [adjSwap_val_right i h'])]
    ring
  · rw [slotPoint_other h h', slotPoint_other (by rwa [adjSwap_val_other i h h'])
      (by rwa [adjSwap_val_other i h h']), adjSwap_val_other i h h']

/-- The pair of neighbours at `z = 1` is in its slots. -/
theorem slotPoint_one (i : Fin (n - 1)) (q : Fin n) : slotPoint i 1 q = (q.val : ℂ) := by
  unfold slotPoint
  split_ifs with h h'
  · rw [h]; ring
  · rw [h']; push_cast; ring
  · rfl

/-- A path from `1` to `-1`, if the step exchanges its pair, or back to `1`, in the punctured
strip. -/
structure IsStepPath (swaps : Bool) (ψ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  of_nonpos : ∀ s ≤ 0, ψ s = 1
  of_one_le : ∀ s, 1 ≤ s → ψ s = bif swaps then -1 else 1
  ne_zero : ∀ s, ψ s ≠ 0
  abs_re_le : ∀ s, |(ψ s).re| ≤ 1

/-- The half circles of the letters are step paths. -/
theorem isStepPath_exp (b : Bool) :
    IsStepPath true fun s => Complex.exp (turnAngle b s * Complex.I) :=
  ⟨((Complex.ofRealCLM.contDiff.comp (contDiff_turnAngle b)).mul contDiff_const).cexp,
    fun _ hs => exp_turnAngle_of_nonpos b hs, fun _ hs => exp_turnAngle_of_one_le b hs,
    fun _ => Complex.exp_ne_zero _, abs_re_exp_turnAngle_le b⟩

/-- A step of a braid: the pair in the slots `index`, `index + 1` moves along a path. -/
structure BraidStep (n : ℕ) where
  /-- The left slot of the pair. -/
  index : Fin (n - 1)
  /-- Whether the pair is exchanged. -/
  swaps : Bool
  /-- The path. -/
  path : ℝ → ℂ
  isPath : IsStepPath swaps path

namespace BraidStep

/-- Where a step takes the slots. -/
def perm (a : BraidStep n) : Equiv.Perm (Fin n) :=
  bif a.swaps then BraidGroup.adjSwap n a.index else 1

/-- The half turn of a letter. -/
@[simps]
def ofLetter (l : Fin (n - 1) × Bool) : BraidStep n :=
  ⟨l.1, true, fun s => Complex.exp (turnAngle l.2 s * Complex.I), isStepPath_exp l.2⟩

/-- Two steps of one pair, exchanging or not, whose paths are joined by segments in the punctured
strip. -/
structure Joined (a a' : BraidStep n) : Prop where
  index_eq : a'.index = a.index
  swaps_eq : a'.swaps = a.swaps
  segment : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s, (1 - x) • a.path s + x • a'.path s ≠ 0

/-- A step is joined to itself. -/
theorem Joined.refl (a : BraidStep n) : a.Joined a :=
  ⟨rfl, rfl, fun x _ s => by
    rw [← add_smul, sub_add_cancel, one_smul]
    exact a.isPath.ne_zero s⟩

/-- Before a step the slots are at their places. -/
theorem slotPoint_of_nonpos (a : BraidStep n) (k : Fin n) {s : ℝ} (hs : s ≤ 0) :
    slotPoint a.index (a.path s) k = (k.val : ℂ) := by
  rw [a.isPath.of_nonpos s hs, slotPoint_one]

/-- After a step the slots are moved by its permutation. -/
theorem slotPoint_of_one_le (a : BraidStep n) (k : Fin n) {s : ℝ} (hs : 1 ≤ s) :
    slotPoint a.index (a.path s) k = ((a.perm k).val : ℂ) := by
  rw [a.isPath.of_one_le s hs, perm]
  cases a.swaps
  · simp [slotPoint_one]
  · simp [slotPoint_neg, slotPoint_one]

end BraidStep

/-- Where a list of steps takes the slots. -/
def stepPerm : List (BraidStep n) → Equiv.Perm (Fin n)
  | [] => 1
  | a :: w => stepPerm w * a.perm

/-- The strands of a list of steps, one unit of depth for each. -/
def stepStrand : List (BraidStep n) → Fin n → ℝ → ℂ
  | [], k, _ => (k.val : ℂ)
  | a :: w, k, t =>
    slotPoint a.index (a.path t) k + (stepStrand w (a.perm k) (t - 1) - ((a.perm k).val : ℂ))

@[simp] theorem stepPerm_nil : stepPerm ([] : List (BraidStep n)) = 1 := rfl

@[simp] theorem stepPerm_cons (a : BraidStep n) (w : List (BraidStep n)) :
    stepPerm (a :: w) = stepPerm w * a.perm :=
  rfl

/-- The permutation of a concatenation. -/
theorem stepPerm_append (w w' : List (BraidStep n)) :
    stepPerm (w ++ w') = stepPerm w' * stepPerm w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_assoc]

/-- Above the top the strands are at their slots. -/
theorem stepStrand_of_nonpos (w : List (BraidStep n)) (k : Fin n) {t : ℝ} (ht : t ≤ 0) :
    stepStrand w k t = (k.val : ℂ) := by
  induction w generalizing k t with
  | nil => rfl
  | cons a w ih => rw [stepStrand, ih _ (by linarith), a.slotPoint_of_nonpos k ht]; ring

/-- During the first step a strand follows its path. -/
theorem stepStrand_cons_of_le (a : BraidStep n) (w : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : t ≤ 1) : stepStrand (a :: w) k t = slotPoint a.index (a.path t) k := by
  rw [stepStrand, stepStrand_of_nonpos w _ (by linarith), sub_self, add_zero]

/-- After the first step a strand goes on from the slot where it has arrived. -/
theorem stepStrand_cons_of_one_le (a : BraidStep n) (w : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : 1 ≤ t) : stepStrand (a :: w) k t = stepStrand w (a.perm k) (t - 1) := by
  rw [stepStrand, a.slotPoint_of_one_le k ht]
  ring

/-- The strands are smooth. -/
theorem contDiff_stepStrand (w : List (BraidStep n)) (k : Fin n) :
    ContDiff ℝ ∞ (stepStrand w k) := by
  induction w generalizing k with
  | nil => exact contDiff_const
  | cons a w ih =>
    show ContDiff ℝ ∞ fun t => slotPoint a.index (a.path t) k +
      (stepStrand w (a.perm k) (t - 1) - ((a.perm k).val : ℂ))
    refine ContDiff.add ?_ (((ih _).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
    unfold slotPoint
    split_ifs
    · exact contDiff_const.sub (contDiff_const.mul a.isPath.contDiff)
    · exact contDiff_const.add (contDiff_const.mul a.isPath.contDiff)
    · exact contDiff_const

/-- The strands stay left of the last slot. -/
theorem stepStrand_re_le (w : List (BraidStep n)) (k : Fin n) (t : ℝ) :
    (stepStrand w k t).re ≤ (n : ℝ) - 1 := by
  induction w generalizing k t with
  | nil =>
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    simp only [stepStrand, Complex.natCast_re]
    linarith
  | cons a w ih =>
    rcases le_or_gt t 1 with h | h
    · rw [stepStrand_cons_of_le a w k h]
      exact slotPoint_re_le _ (a.isPath.abs_re_le _) _
    · rw [stepStrand_cons_of_one_le a w k h.le]
      exact ih _ _

/-- Distinct strands never meet. -/
theorem stepStrand_injective (w : List (BraidStep n)) (t : ℝ) :
    Function.Injective fun k => stepStrand w k t := by
  induction w generalizing t with
  | nil =>
    intro k l e
    exact Fin.ext (by simpa [stepStrand] using e)
  | cons a w ih =>
    intro k l e
    simp only at e
    rcases le_or_gt t 1 with h | h
    · rw [stepStrand_cons_of_le a w k h, stepStrand_cons_of_le a w l h] at e
      exact slotPoint_injective _ (a.isPath.abs_re_le _) (a.isPath.ne_zero _) e
    · rw [stepStrand_cons_of_one_le a w k h.le, stepStrand_cons_of_one_le a w l h.le] at e
      exact a.perm.injective (ih _ e)

/-- Below the bottom the strands are at their ends. -/
theorem stepStrand_of_length_le (w : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) : stepStrand w k t = ((stepPerm w k).val : ℂ) := by
  induction w generalizing k t with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [stepStrand_cons_of_one_le a w k (by linarith [Nat.cast_nonneg (α := ℝ) w.length]),
      ih _ (by linarith)]
    rfl

/-- Down to the length of the first list the strands are those of the first list. -/
theorem stepStrand_append_of_le (w w' : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : t ≤ w.length) : stepStrand (w ++ w') k t = stepStrand w k t := by
  induction w generalizing k t with
  | nil => exact stepStrand_of_nonpos w' k (by simpa using ht)
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [List.cons_append, stepStrand, stepStrand, ih _ (by linarith)]

/-- From there on they are those of the second list. -/
theorem stepStrand_append_of_ge (w w' : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) :
    stepStrand (w ++ w') k t = stepStrand w' (stepPerm w k) (t - w.length) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [List.cons_append, stepStrand_cons_of_one_le a _ k
      (by linarith [Nat.cast_nonneg (α := ℝ) w.length]), ih _ (by linarith)]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, stepPerm_cons,
      Equiv.Perm.mul_apply]
    congr 1
    ring

/-- During a step inside a list the strands follow its path. -/
theorem stepStrand_append_cons_of_mem (w : List (BraidStep n)) (a : BraidStep n)
    (w' : List (BraidStep n)) (k : Fin n) {t : ℝ} (h1 : (w.length : ℝ) ≤ t)
    (h2 : t ≤ w.length + 1) :
    stepStrand (w ++ a :: w') k t = slotPoint a.index (a.path (t - w.length)) (stepPerm w k) := by
  rw [stepStrand_append_of_ge _ _ _ h1, stepStrand_cons_of_le _ _ _ (by linarith)]

/-- Lists which differ at one step have the same strands outside it, up to the permutation. -/
theorem stepStrand_append_cons_of_ge (w : List (BraidStep n)) (a : BraidStep n)
    (w' : List (BraidStep n)) (k : Fin n) {t : ℝ} (h : (w.length : ℝ) + 1 ≤ t) :
    stepStrand (w ++ a :: w') k t =
      stepStrand w' (a.perm (stepPerm w k)) (t - w.length - 1) := by
  rw [stepStrand_append_of_ge _ _ _ (by linarith), stepStrand_cons_of_one_le _ _ _ (by linarith)]

/-- The steps of a word permute the slots as its geometric braid does. -/
theorem stepPerm_map_ofLetter (w : List (Fin (n - 1) × Bool)) :
    stepPerm (w.map BraidStep.ofLetter) = strandPerm w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [List.map_cons, stepPerm_cons, ih, strandPerm_cons]; rfl

/-- The steps of a word have the strands of its geometric braid. -/
theorem stepStrand_map_ofLetter (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    stepStrand (w.map BraidStep.ofLetter) k t = strand w k t := by
  induction w generalizing k t with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, strand_cons_eq_add, stepStrand, ih]
    rfl

/-- Joined lists of steps permute alike, and the segments between their strands are again the
strands of a list of steps. -/
theorem exists_stepStrand_segment {w w' : List (BraidStep n)}
    (h : List.Forall₂ BraidStep.Joined w w') :
    stepPerm w' = stepPerm w ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ w'' : List (BraidStep n),
      ∀ k t, stepStrand w'' k t = (1 - x) • stepStrand w k t + x • stepStrand w' k t := by
  induction h with
  | nil =>
    refine ⟨rfl, fun x _ => ⟨[], fun k t => ?_⟩⟩
    rw [← add_smul, sub_add_cancel, one_smul]
  | @cons a a' w w' ha _ ih =>
    have hp : a'.perm = a.perm := by rw [BraidStep.perm, BraidStep.perm, ha.index_eq, ha.swaps_eq]
    refine ⟨by rw [stepPerm_cons, stepPerm_cons, ih.1, hp], fun x hx => ?_⟩
    obtain ⟨w'', hw''⟩ := ih.2 x hx
    have hpath : IsStepPath a.swaps fun s => (1 - x) • a.path s + x • a'.path s := by
      have hone : ∀ z : ℂ, (1 - x) • z + x • z = z := fun z => by
        rw [← add_smul, sub_add_cancel, one_smul]
      refine ⟨(a.isPath.contDiff.const_smul (1 - x)).add (a'.isPath.contDiff.const_smul x),
        fun s hs => by rw [a.isPath.of_nonpos s hs, a'.isPath.of_nonpos s hs, hone],
        fun s hs => by rw [a.isPath.of_one_le s hs, a'.isPath.of_one_le s hs, ha.swaps_eq, hone],
        ha.segment x hx, fun s => ?_⟩
      have e1 := abs_le.1 (a.isPath.abs_re_le s)
      have e2 := abs_le.1 (a'.isPath.abs_re_le s)
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    refine ⟨⟨a.index, a.swaps, _, hpath⟩ :: w'', fun k t => ?_⟩
    have hperm : BraidStep.perm ⟨a.index, a.swaps, _, hpath⟩ = a.perm := rfl
    rw [stepStrand, stepStrand, stepStrand, hperm, hw'', hp, ha.index_eq, ← slotPoint_segment]
    simp only [Complex.real_smul]
    push_cast
    ring

/-- The paths of the steps are braid paths. -/
theorem isBraidPath_stepStrand (w : List (BraidStep n)) :
    IsBraidPath (stepPerm w) (stepStrand w) w.length where
  nonneg := Nat.cast_nonneg _
  contDiff := contDiff_stepStrand w
  of_nonpos a _ := stepStrand_of_nonpos w a
  of_le a _ := stepStrand_of_length_le w a
  re_lt a t := by linarith [stepStrand_re_le w a t]

/-- Radius and height of the strands of the steps wound around the axis. -/
def stepPos (w : List (BraidStep n)) (k : Fin n) (θ : ℝ) : ℝ × ℝ :=
  (pathLoopR (stepPerm w) (stepStrand w) w.length k θ,
    pathLoopZ (stepPerm w) (stepStrand w) w.length k θ)

/-- They form a loop of configurations. -/
theorem isConfLoop_stepPos (w : List (BraidStep n)) :
    IsConfLoop (stepPerm w) (fun k θ => (stepPos w k θ).1) fun k θ => (stepPos w k θ).2 :=
  isConfLoop_pathLoop (isBraidPath_stepStrand w) (stepStrand_injective w)

/-- The position by the turn and the depth. -/
theorem stepPos_eq (w : List (BraidStep n)) (k : Fin n) (θ : ℝ) :
    stepPos w k θ = pagePos n (stepStrand w ((stepPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
      (w.length * Int.fract (θ / (2 * Real.pi)))) := by
  have hθ : (θ - (turns θ : ℤ) * (2 * Real.pi)) / (2 * Real.pi) =
      Int.fract (θ / (2 * Real.pi)) := by
    rw [Int.fract, turns, sub_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [stepPos, pathLoopR, pathLoopZ, monodromyExtend, monodromyExtend, hθ]
  rfl

/-- The steps of a word give the closed braid of the word. -/
theorem stepPos_map_ofLetter (w : List (Fin (n - 1) × Bool)) :
    stepPos (w.map BraidStep.ofLetter) = strandPos w := by
  funext k θ
  rw [stepPos_eq, stepPerm_map_ofLetter, stepStrand_map_ofLetter, List.length_map]
  rfl

/-- The position at a depth inside the list. -/
theorem stepPos_depth (w : List (BraidStep n)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (w.length : ℝ)) :
    stepPos w k (2 * Real.pi * t / w.length) = pagePos n (stepStrand w k t) := by
  have hℓ : (0 : ℝ) < w.length := ht.1.trans_lt ht.2
  have hy : 2 * Real.pi * t / w.length / (2 * Real.pi) = t / w.length := by field_simp
  have hfl : ⌊t / (w.length : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg ht.1 hℓ.le, (div_lt_one hℓ).2 ht.2⟩
  rw [stepPos_eq, hy, hfl, zpow_zero, Int.fract, hfl, Int.cast_zero, sub_zero,
    mul_div_cancel₀ _ hℓ.ne', Equiv.Perm.one_apply]

/-- Every angle is a depth of the list moved by whole turns. -/
theorem exists_stepPos_depth {ℓ : ℕ} (hℓ : 0 < ℓ) (θ : ℝ) :
    ∃ (q : ℤ) (t : ℝ), t ∈ Set.Ico 0 (ℓ : ℝ) ∧ ∀ w : List (BraidStep n), w.length = ℓ →
      ∀ k : Fin n, cyl (stepPos w k θ) θ =
        cyl (pagePos n (stepStrand w ((stepPerm w ^ q) k) t)) (2 * Real.pi * t / w.length) := by
  have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  refine ⟨⌊θ / (2 * Real.pi)⌋, _, ⟨mul_nonneg hℓ'.le (Int.fract_nonneg (θ / (2 * Real.pi))),
    mul_lt_of_lt_one_right hℓ' (Int.fract_lt_one _)⟩, fun w hw k => ?_⟩
  have hθ : θ = 2 * Real.pi * (ℓ * Int.fract (θ / (2 * Real.pi))) / ℓ +
      (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    have := Int.fract_add_floor (θ / (2 * Real.pi))
    field_simp at this ⊢
    linarith
  rw [stepPos_eq, hw]
  conv_lhs => arg 2; rw [hθ]
  rw [cyl_add_int_mul_two_pi]

variable {m : ℕ}

/-- The link of the steps, its components taken through the base slots `f`. -/
def stepLink (w : List (BraidStep n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w).SameCycle (f c) k) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m :=
  strandLink (stepPerm w) (stepPos w) f hf
    (fun k => ((isConfLoop_stepPos w).contDiff_r k).prodMk ((isConfLoop_stepPos w).contDiff_z k))
    (fun k θ => Prod.ext ((isConfLoop_stepPos w).shift_r k θ) ((isConfLoop_stepPos w).shift_z k θ))
    (fun θ a b e => (isConfLoop_stepPos w).inj θ a b (congrArg Prod.fst e) (congrArg Prod.snd e))
    fun k θ => (isConfLoop_stepPos w).pos k θ

/-- The components of the link of the steps. -/
theorem stepLink_apply (w : List (BraidStep n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w).SameCycle (f c) k) (c : Fin m) (t : ℝ) :
    stepLink w f hf c t =
      cyl (stepPos w (f c) (Function.minimalPeriod (stepPerm w) (f c) * t))
        (Function.minimalPeriod (stepPerm w) (f c) * t) :=
  rfl

/-- Going on through whole turns. -/
theorem stepPos_add_two_pi (w : List (BraidStep n)) (k : Fin n) (θ : ℝ) :
    stepPos w k (θ + 2 * Real.pi) = stepPos w (stepPerm w k) θ :=
  Prod.ext ((isConfLoop_stepPos w).shift_r k θ) ((isConfLoop_stepPos w).shift_z k θ)

/-- Steps joined by segments in the punctured strip give isotopic links. -/
theorem stepLink_isotopic {w w' : List (BraidStep n)} (h : List.Forall₂ BraidStep.Joined w w')
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w).SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w').SameCycle (f c) k) :
    (stepLink w f hf).IsotopicB (stepLink w' f hf') := by
  obtain ⟨hperm, hseg⟩ := exists_stepStrand_segment h
  have hc := isConfLoop_stepPos w
  have hc' := isConfLoop_stepPos w'
  refine isotopic_of_strand_segment (stepPerm w) f hf (stepPos w) (stepPos w')
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
    (fun k => (hc'.contDiff_r k).prodMk (hc'.contDiff_z k))
    (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
    (fun k θ => hperm ▸ Prod.ext (hc'.shift_r k θ) (hc'.shift_z k θ)) hc.pos hc'.pos
    (fun a ha θ k l hkl e => ?_) _ _ (fun _ _ => rfl) fun c t => ?_
  · obtain ⟨w'', hw''⟩ := hseg a ha
    refine hkl ((stepPerm w ^ ⌊θ / (2 * Real.pi)⌋).injective (stepStrand_injective w''
      (w.length * Int.fract (θ / (2 * Real.pi))) ?_))
    rw [stepPos_eq, stepPos_eq, stepPos_eq, stepPos_eq, hperm, ← h.length_eq] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [pagePos, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at e1 e2
    simp only [hw'']
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    · linear_combination -e1
    · linear_combination -e2
  · rw [← hperm]
    rfl

/-- Steps joined by segments to the half circles of a word give a closure of its braid. -/
theorem isClosure_stepLink {w : List (BraidStep n)} {u : List (Fin (n - 1) × Bool)}
    (h : List.Forall₂ BraidStep.Joined (u.map BraidStep.ofLetter) w) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm w).SameCycle (f c) k) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk u)) (stepLink w f hf) := by
  have hperm := (exists_stepStrand_segment h).1
  have hu : ∀ k : Fin n, ∃! c : Fin m,
      (stepPerm (u.map BraidStep.ofLetter)).SameCycle (f c) k := hperm ▸ hf
  refine ⟨u, stepLink _ f hu, rfl, ⟨f, ?_, fun c t => ?_⟩, stepLink_isotopic h f hu hf⟩
  · rwa [stepPerm_map_ofLetter] at hu
  · rw [← stepPos_map_ofLetter u, ← stepPerm_map_ofLetter u]
    rfl

end SeibergWitten.TorsionSide

end
