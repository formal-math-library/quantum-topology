/-
A vertical strand through the middle of the box beside a round circle.
-/
import Canon.Lemmas.Tangle.StrandExamples

/-!
# The middle strand beside a circle

The tangle, in the box of unit width and unit height, made of the vertical strand over the middle
point `(1/2, 0)` of the horizontal section and of a round circle beside it.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The tangle, in the box of unit width and unit height, formed by the vertical strand over the
point `(1/2, 0)`, run from the top to the bottom, and a horizontal round circle of radius `1/16`
around the point `(7/8, 0, 1/2)`. -/
noncomputable def midStrandAndCircle : TangleB 1 1 where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc := fun _ => helixStrand (1 / 2) 0 1 0
  circle := fun _ => ringCurve (7 / 8) (1 / 16) (1 / 2)
  arc_contDiff := fun _ => helixStrand_contDiff _ _ _ _
  circle_contDiff := fun _ => ringCurve_contDiff _ _ _
  circle_periodic := fun _ => ringCurve_periodic _ _ _
  arc_deriv_ne_zero := fun _ t _ => deriv_helixStrand_ne_zero _ _ _ t one_ne_zero
  circle_deriv_ne_zero := fun _ t => deriv_ringCurve_ne_zero _ _ t (by norm_num)
  arc_injective := fun i i' t _ t' _ hst =>
    ⟨Subsingleton.elim i i', helixStrand_eq_param one_ne_zero hst⟩
  circle_injective := fun j j' t ht t' ht' hst =>
    ⟨Subsingleton.elim j j', ringCurve_injOn _ _ (by norm_num) ht ht' hst⟩
  arc_ne_circle := fun _ _ t _ t' hst => by
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
    simp only [helixStrand, ringCurve] at hx
    have := Real.neg_one_le_cos (2 * Real.pi * t')
    linarith
  arc_mem_openBox := fun _ t ht =>
    helixStrand_mem_openBox one_pos (by norm_num) (by norm_num) (by norm_num) ht
  circle_mem_openBox := fun _ t => by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
    have h2 := Real.cos_le_one (2 * Real.pi * t)
    have h3 := Real.neg_one_le_sin (2 * Real.pi * t)
    have h4 := Real.sin_le_one (2 * Real.pi * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ringCurve] <;> linarith
  arc_zero_mem := fun _ => helixStrand_zero_mem (by norm_num) (by norm_num)
  arc_one_mem := fun _ => helixStrand_one_mem (by norm_num) (by norm_num) (by simp)

/-- The box of `TangleB.midStrandAndCircle` has unit width. -/
@[simp] theorem midStrandAndCircle_width : midStrandAndCircle.width = 1 := rfl

/-- The box of `TangleB.midStrandAndCircle` has unit height. -/
@[simp] theorem midStrandAndCircle_height : midStrandAndCircle.height = 1 := rfl

/-- The arc of `TangleB.midStrandAndCircle` descends from `(1/2, 0, 1)` to `(1/2, 0, 0)`. -/
theorem midStrandAndCircle_arc (i : Fin 1) (t : ℝ) :
    midStrandAndCircle.arc i t = (1 / 2, 0, 1 - t) := by
  show helixStrand (1 / 2) 0 1 0 t = _
  simp [helixStrand]

end TangleB
