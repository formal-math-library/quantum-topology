/-
The radial homeomorphism of `ι → ℝ` that carries the cube (the unit ball of the sup norm) onto the
round unit ball.
-/
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The radial homeomorphism from the cube to the round ball

On `ι → ℝ`, with `ι` finite, the norm is the sup norm, whose unit ball is a cube, while the
Euclidean norm of `v` is `‖WithLp.toLp 2 v‖`. Rescaling every ray through the origin gives two
mutually inverse continuous maps of `ι → ℝ` that exchange the two norms:

* `cubeToBall v = (‖v‖ / ‖toLp 2 v‖) • v` and its inverse `ballToCube`;
* `norm_toLp_cubeToBall : ‖toLp 2 (cubeToBall v)‖ = ‖v‖` and
  `norm_ballToCube : ‖ballToCube w‖ = ‖toLp 2 w‖`;
* both maps are continuous, also at the origin, and inverse to each other;
* `mulVec_cubeToBall`, `mulVec_ballToCube`: both maps preserve the fixed vectors of every matrix,
  hence every linear subspace given as the image of an idempotent.
-/

open WithLp Filter Topology

namespace Canon.CubeBall

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm of a real vector dominates its sup norm. -/
theorem norm_le_norm_toLp_two (v : ι → ℝ) : ‖v‖ ≤ ‖toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (toLp 2 v) i

/-- The Euclidean norm of a real vector vanishes only at the origin. -/
theorem norm_toLp_two_eq_zero {v : ι → ℝ} : ‖toLp 2 v‖ = 0 ↔ v = 0 := by
  rw [norm_eq_zero, toLp_eq_zero]

/-- The radial map carrying the cube `‖v‖ ≤ 1` onto the round ball. -/
noncomputable def cubeToBall (v : ι → ℝ) : ι → ℝ := (‖v‖ / ‖toLp 2 v‖) • v

/-- The radial map carrying the round ball onto the cube `‖v‖ ≤ 1`. -/
noncomputable def ballToCube (w : ι → ℝ) : ι → ℝ := (‖toLp 2 w‖ / ‖w‖) • w

/-- `cubeToBall` fixes the origin. -/
@[simp] theorem cubeToBall_zero : cubeToBall (0 : ι → ℝ) = 0 := by simp [cubeToBall]

/-- `ballToCube` fixes the origin. -/
@[simp] theorem ballToCube_zero : ballToCube (0 : ι → ℝ) = 0 := by simp [ballToCube]

/-- The Euclidean norm of `cubeToBall v` is the sup norm of `v`. -/
theorem norm_toLp_cubeToBall (v : ι → ℝ) : ‖toLp 2 (cubeToBall v)‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have h : ‖toLp 2 v‖ ≠ 0 := fun h => hv (norm_toLp_two_eq_zero.1 h)
    rw [cubeToBall, toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h]

/-- The sup norm of `ballToCube w` is the Euclidean norm of `w`. -/
theorem norm_ballToCube (w : ι → ℝ) : ‖ballToCube w‖ = ‖toLp 2 w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [ballToCube, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- `ballToCube` is a left inverse of `cubeToBall`. -/
theorem ballToCube_cubeToBall (v : ι → ℝ) : ballToCube (cubeToBall v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have h : ‖toLp 2 v‖ ≠ 0 := fun h => hv (norm_toLp_two_eq_zero.1 h)
    have h' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    rw [ballToCube, norm_toLp_cubeToBall, cubeToBall, norm_smul, smul_smul,
      Real.norm_of_nonneg (by positivity)]
    rw [show ‖v‖ / (‖v‖ / ‖toLp 2 v‖ * ‖v‖) * (‖v‖ / ‖toLp 2 v‖) = 1 by field_simp, one_smul]

/-- `ballToCube` is a right inverse of `cubeToBall`. -/
theorem cubeToBall_ballToCube (w : ι → ℝ) : cubeToBall (ballToCube w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have h : ‖toLp 2 w‖ ≠ 0 := fun h => hw (norm_toLp_two_eq_zero.1 h)
    have h' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [cubeToBall, norm_ballToCube, ballToCube, toLp_smul, norm_smul, smul_smul,
      Real.norm_of_nonneg (by positivity)]
    rw [show ‖toLp 2 w‖ / (‖toLp 2 w‖ / ‖w‖ * ‖toLp 2 w‖) * (‖toLp 2 w‖ / ‖w‖) = 1 by
      field_simp, one_smul]

/-- `cubeToBall` is continuous, also at the origin. -/
theorem continuous_cubeToBall : Continuous (cubeToBall : (ι → ℝ) → ι → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, cubeToBall_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_)
      (tendsto_norm_zero (E := ι → ℝ))
    rw [cubeToBall, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (norm_le_norm_toLp_two v) (norm_nonneg _))
  · have h : ‖toLp 2 v‖ ≠ 0 := fun h => hv (norm_toLp_two_eq_zero.1 h)
    exact ((continuous_norm.continuousAt).div
      ((continuous_norm.comp (PiLp.continuous_toLp 2 _)).continuousAt) h).smul continuousAt_id

/-- `ballToCube` is continuous, also at the origin. -/
theorem continuous_ballToCube : Continuous (ballToCube : (ι → ℝ) → ι → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, ballToCube_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_ballToCube]
    have := (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))).tendsto 0
    simpa [Function.comp_def] using this
  · exact (((continuous_norm.comp (PiLp.continuous_toLp 2 _)).continuousAt).div
      (continuous_norm.continuousAt) (norm_ne_zero_iff.2 hw)).smul continuousAt_id

/-- `cubeToBall` preserves the fixed vectors of any matrix. -/
theorem mulVec_cubeToBall (A : Matrix ι ι ℝ) {v : ι → ℝ} (h : A.mulVec v = v) :
    A.mulVec (cubeToBall v) = cubeToBall v := by
  rw [cubeToBall, Matrix.mulVec_smul, h]

/-- `ballToCube` preserves the fixed vectors of any matrix. -/
theorem mulVec_ballToCube (A : Matrix ι ι ℝ) {w : ι → ℝ} (h : A.mulVec w = w) :
    A.mulVec (ballToCube w) = ballToCube w := by
  rw [ballToCube, Matrix.mulVec_smul, h]

end Canon.CubeBall
