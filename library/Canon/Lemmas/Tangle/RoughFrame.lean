import Canon.Lemmas.Knot.NonSmoothCurve

/-!
# A field along a unit interval that is `C¹` and not `C²`

The field `TangleB.roughFrame : t ↦ (sin 2πt * |sin 2πt|, -1, 0)` has period `1`, is the vector
`(0, -1, 0)` at the parameters `0` and `1` and is nowhere parallel to a vertical vector.  It is
continuously differentiable and not smooth, so that it separates the framings of tangles from
merely continuously differentiable fields.
-/

open scoped ContDiff

noncomputable section

namespace TangleB

/-- The field `t ↦ (sin 2πt * |sin 2πt|, -1, 0)`. -/
def roughFrame (t : ℝ) : ℝ × ℝ × ℝ := (Knot.roughHeight (2 * Real.pi * t), -1, 0)

/-- The field is continuously differentiable. -/
theorem contDiff_one_roughFrame : ContDiff ℝ 1 roughFrame :=
  (Knot.contDiff_one_roughHeight.comp (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.prodMk contDiff_const)

/-- The field is not smooth. -/
theorem not_contDiff_roughFrame : ¬ ContDiff ℝ ∞ roughFrame := fun h =>
  Knot.not_contDiff_two_roughHeight <| by
    have h1 : ContDiff ℝ 2 fun s : ℝ => (roughFrame (s / (2 * Real.pi))).1 :=
      contDiff_fst.comp ((h.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_id.div_const _))
    have h2 : (fun s : ℝ => (roughFrame (s / (2 * Real.pi))).1) = Knot.roughHeight :=
      funext fun s => congrArg Knot.roughHeight (mul_div_cancel₀ s Real.two_pi_pos.ne')
    rwa [h2] at h1

/-- The field is `(0, -1, 0)` at the parameters `0` and `1`. -/
theorem roughFrame_zero_and_one : roughFrame 0 = (0, -1, 0) ∧ roughFrame 1 = (0, -1, 0) := by
  simp [roughFrame, Knot.roughHeight]

end TangleB
