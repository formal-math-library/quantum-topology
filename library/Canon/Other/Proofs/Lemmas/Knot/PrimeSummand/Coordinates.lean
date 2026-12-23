import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Canon.Other.Proofs.Lemmas.Knot.Tie.Inversion

/-!
# Cylindrical coordinates along the first axis

Space is read as `ℂ × ℝ` with the first coordinate as the height, so that the first axis becomes
the vertical one and the unit sphere the round sphere.
-/

noncomputable section

open Set Metric
open scoped ContDiff

namespace Canon.Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates `(x₁ + i x₂, x₀)`. -/
def cylCoord : E ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 1, x 2⟩, x 0)
      invFun := fun p => !₂[p.2, p.1.re, p.1.im]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun c x => by simp [Prod.ext_iff, Complex.ext_iff] }

/-- The coordinates of a point. -/
lemma cylCoord_apply (x : E) : cylCoord x = (⟨x 1, x 2⟩, x 0) := rfl

/-- The first axis is the vertical one. -/
lemma cylCoord_axis (a : ℝ) : cylCoord (Tie.axis a) = ((0 : ℂ), a) := by
  simp [cylCoord_apply, Tie.axis, Complex.ext_iff]

/-- The coordinates keep the square of the distance to the origin. -/
lemma sqNorm_cylCoord (x : E) : Alexander.sqNorm (cylCoord x) = ‖x‖ ^ 2 := by
  rw [Alexander.sqNorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cylCoord_apply,
    Complex.sq_norm,
    Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The unit sphere becomes the round sphere. -/
lemma image_cylCoord_sphere : cylCoord '' sphere (0 : E) 1 = Alexander.roundSphere := by
  ext p
  obtain ⟨x, rfl⟩ := cylCoord.surjective p
  rw [cylCoord.injective.mem_set_image, mem_sphere_zero_iff_norm]
  show _ ↔ Alexander.sqNorm (cylCoord x) = 1
  rw [sqNorm_cylCoord, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The open unit ball becomes the round ball. -/
lemma image_cylCoord_ball : cylCoord '' ball (0 : E) 1 = Alexander.roundBall := by
  ext p
  obtain ⟨x, rfl⟩ := cylCoord.surjective p
  rw [cylCoord.injective.mem_set_image, mem_ball_zero_iff]
  show _ ↔ Alexander.sqNorm (cylCoord x) < 1
  rw [sqNorm_cylCoord, sq_lt_one_iff₀ (norm_nonneg _)]

end Canon.Knot

end
