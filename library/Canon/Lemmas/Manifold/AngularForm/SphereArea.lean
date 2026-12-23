/-
The integral over the unit sphere of its volume form.
-/
import Canon.Lemmas.Manifold.AngularForm.SphereIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The area of the unit sphere

The volume form of the unit sphere, the determinant of the position and the tangent vectors, has
the integral `n + 1` times the volume of the unit ball.

## Main results

* `AngularForm.integral_sphere_det`: this identity.
-/

open Set Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

/-- **The area of the unit sphere**, as the integral of its volume form. -/
theorem integral_sphere_det {n : ℕ}
    {b : (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) v [⋀^Fin n]→L[ℝ] ℝ}
    (hb : ∀ v (η : Fin n → TangentSpace (𝓡 n) v), b v η =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (v : EuclideanSpace ℝ (Fin (n + 1))) fun i => mvfderiv (𝓡 n)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) v (η i))) :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) b =
      (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  set f : ℝ → ℝ := fun ρ => max (1 - ρ) 0 with hf
  set J : ℝ := ∫ ρ in Ioi (0 : ℝ), ρ ^ n * f ρ with hJ
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => f ‖x‖ := by fun_prop
  have hs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin (n + 1)) => f ‖x‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_right (by linarith)
  have h1 : ∫ x : EuclideanSpace ℝ (Fin (n + 1)), f ‖x‖ =
      (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * J := by
    rw [integral_fun_norm_addHaar]
    simp [mul_assoc, hJ]
  have h2 : 0 < ∫ x : EuclideanSpace ℝ (Fin (n + 1)), f ‖x‖ :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => le_max_right _ _)
      (x := 0) (by simp [hf])
  have hJ0 : J ≠ 0 := fun h => by simp [h1, h] at h2
  have h3 : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∫ ρ in Ioi (0 : ℝ), ρ ^ n * (J⁻¹ * f ‖ρ • (v : EuclideanSpace ℝ (Fin (n + 1)))‖) = 1 := by
    intro v
    refine Eq.trans ?_ (inv_mul_cancel₀ hJ0)
    rw [hJ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    simp only [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg hρ.le]
    ring
  rw [integral_sphere_radial (h := fun x => J⁻¹ * f ‖x‖) (continuous_const.mul hc) hs.mul_left
    fun v η => by rw [h3 v, one_mul, hb v η], integral_const_mul, h1]
  field_simp

end AngularForm
