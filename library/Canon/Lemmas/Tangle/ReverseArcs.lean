/-
Reversing the orientation of some arcs of a tangle: the reversed tangle has the same image.
-/
import Canon.Tangle.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The parameter change of the unit interval that reverses it when `b` is true and is the
identity otherwise. -/
def revParam (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - t else t

/-- The parameter change is an involution. -/
theorem revParam_revParam (b : Bool) (t : ℝ) : revParam b (revParam b t) = t := by
  cases b <;> simp [revParam]

/-- The parameter change is injective. -/
theorem revParam_injective (b : Bool) : Function.Injective (revParam b) := fun t t' h => by
  rw [← revParam_revParam b t, h, revParam_revParam]

/-- The parameter change maps the closed unit interval into itself. -/
theorem revParam_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    revParam b t ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨by simp only [revParam, if_true]; linarith [ht.2],
      by simp only [revParam, if_true]; linarith [ht.1]⟩

/-- The parameter change maps the open unit interval into itself. -/
theorem revParam_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    revParam b t ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨by simp only [revParam, if_true]; linarith [ht.2],
      by simp only [revParam, if_true]; linarith [ht.1]⟩

/-- The parameter change is smooth. -/
theorem revParam_contDiff (b : Bool) : ContDiff ℝ ∞ (revParam b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The velocity of a curve after the parameter change is the velocity of the curve at the new
parameter, reversed when the parameter is. -/
theorem deriv_comp_revParam (b : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun t => γ (revParam b t)) t =
      (if b then (-1 : ℝ) else 1) • deriv γ (revParam b t) := by
  cases b
  · simp [revParam]
  · have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have h2 : HasDerivAt (fun t => γ (1 - t)) ((-1 : ℝ) • deriv γ (1 - t)) t :=
      (hγ (1 - t)).hasDerivAt.scomp t h1
    simpa [revParam] using h2.deriv

/-- The tangle obtained from `T` by reversing the orientation of the arcs `i` with `s i` true:
these are run through backwards, the other arcs and the closed curves are unchanged. -/
def reverseArcs (T : TangleB a c) (s : Fin a → Bool) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := fun i t => T.arc i (revParam (s i) t)
  circle := T.circle
  arc_contDiff := fun i => (T.arc_contDiff i).comp (revParam_contDiff (s i))
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero := fun i t ht => by
    rw [deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp))]
    have h := T.arc_deriv_ne_zero i _ (revParam_mem_Icc (s i) ht)
    intro h0
    apply h
    cases hs : s i
    · simpa [hs] using h0
    · simpa [hs] using h0
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injective := fun i i' t ht t' ht' h => by
    obtain ⟨rfl, h2⟩ := T.arc_injective i i' _ (revParam_mem_Icc (s i) ht) _
      (revParam_mem_Icc (s i') ht') h
    exact ⟨rfl, revParam_injective (s i) h2⟩
  circle_injective := T.circle_injective
  arc_ne_circle := fun i j t ht t' => T.arc_ne_circle i j _ (revParam_mem_Icc (s i) ht) t'
  arc_mem_openBox := fun i t ht => T.arc_mem_openBox i _ (revParam_mem_Ioo (s i) ht)
  circle_mem_openBox := T.circle_mem_openBox
  arc_zero_mem := fun i => by
    cases h : s i
    · simpa [revParam, h] using T.arc_zero_mem i
    · simpa [revParam, h] using T.arc_one_mem i
  arc_one_mem := fun i => by
    cases h : s i
    · simpa [revParam, h] using T.arc_one_mem i
    · simpa [revParam, h] using T.arc_zero_mem i

/-- Reversing arcs does not change the width of the box. -/
@[simp] theorem reverseArcs_width (T : TangleB a c) (s : Fin a → Bool) :
    (T.reverseArcs s).width = T.width := rfl

/-- Reversing arcs does not change the height of the box. -/
@[simp] theorem reverseArcs_height (T : TangleB a c) (s : Fin a → Bool) :
    (T.reverseArcs s).height = T.height := rfl

/-- The arcs of the reversed tangle. -/
theorem reverseArcs_arc (T : TangleB a c) (s : Fin a → Bool) (i : Fin a) (t : ℝ) :
    (T.reverseArcs s).arc i t = T.arc i (if s i then 1 - t else t) := rfl

/-- Reversing arcs does not change the image of the tangle. -/
theorem carrier_reverseArcs (T : TangleB a c) (s : Fin a → Bool) :
    (T.reverseArcs s).carrier = T.carrier := by
  have himg : ∀ i, (T.reverseArcs s).arc i '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, revParam_mem_Icc (s i) ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨revParam (s i) t, revParam_mem_Icc (s i) ht, ?_⟩
      show T.arc i (revParam (s i) (revParam (s i) t)) = T.arc i t
      rw [revParam_revParam]
  unfold carrier
  rw [iUnion_congr himg]
  rfl

end TangleB
