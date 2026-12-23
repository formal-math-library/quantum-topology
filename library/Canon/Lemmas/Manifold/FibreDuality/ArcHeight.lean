/-
The height of the points of the circle, a coordinate on the right half.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.Integral.Circle
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The height on the circle

`Manifold.arcHeight κ` is the height of a point of the circle, scaled by `κ`.  On the right half of
the circle it is a coordinate, with values in a short interval.

## Main results

* `Manifold.mvfderiv_arcHeight`, `Manifold.isLocalDiffeomorphAt_arcHeight`.
* `Manifold.isSmoothForm_circleAngleForm`: the angle form of the circle is smooth.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold

/-- The height of a point of the circle, scaled by `κ`: a coordinate on the right half. -/
def arcHeight (κ : ℝ) (z : Circle) : ℝ := κ * (z : ℂ).im

variable {κ : ℝ}

theorem contMDiff_arcHeight : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (arcHeight κ) :=
  (contDiff_const.mul Complex.imCLM.contDiff).comp_contMDiff contMDiff_circle_coe

/-- The height changes as the angle times the other coordinate. -/
theorem mvfderiv_arcHeight (z : Circle) (v : TangentSpace (𝓡 1) z) :
    mvfderiv (𝓡 1) (arcHeight κ) z v = κ * (z : ℂ).re * circleAngleForm z ![v] := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) (arcHeight κ) z
  let L : ℂ →L[ℝ] ℝ := κ • Complex.imCLM
  have hD : D (Surface.circleTangent z) = κ * (z : ℂ).re := by
    have h := (L.hasFDerivAt (x := (z : ℂ))).hasMFDerivAt.comp z
      (contMDiff_circle_coe.mdifferentiableAt (n := ∞) (x := z) (by simp)).hasMFDerivAt
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => T (Surface.circleTangent z))
      h.mfderiv).trans ?_
    change κ * (circleDeriv (fun z : Circle => (z : ℂ)) z).im = _
    rw [circleDeriv_coe, Complex.I_mul_im]
  have hv : (v : EuclideanSpace ℝ (Fin 1)) = circleAngleForm z ![v] • Surface.circleTangent z := by
    have h := (Surface.circleFrame z).sum_repr v
    rw [Fin.sum_univ_one, Surface.circleFrame_apply] at h
    exact h.symm
  change D v = _
  conv_lhs => rw [hv]
  exact (D.map_smul _ _).trans (by rw [hD, smul_eq_mul, mul_comm])

/-- On the right half of the circle the height is a coordinate. -/
theorem isLocalDiffeomorphAt_arcHeight (hκ : κ ≠ 0) {z : Circle} (hz : 0 < (z : ℂ).re) :
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ) ∞ (arcHeight κ) z := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun z => contMDiff_arcHeight z) ?_
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) (arcHeight κ) z
  have hD : D (Surface.circleTangent z) ≠ 0 := by
    have h := mvfderiv_arcHeight (κ := κ) z (Surface.circleTangent z)
    rw [circleAngleForm_circleTangent z _ rfl, mul_one] at h
    exact h.trans_ne (mul_ne_zero hκ hz.ne')
  have hs : Surjective D := (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ).surjective
    fun h => hD (DFunLike.congr_fun h _)
  have hi : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)) (by simp)).2 hs
  exact ⟨hi, hs⟩

/-- The angle form of the circle is smooth. -/
theorem isSmoothForm_circleAngleForm : IsSmoothForm (𝓡 1) circleAngleForm := by
  have h : (fun z => (2 * π) • angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) z) =
      circleAngleForm := by
    funext z
    rw [eq_smul_circleAngleForm z (angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) z), smul_smul]
    have h1 : angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) z (fun _ => Surface.circleTangent z) =
        (2 * π)⁻¹ := by
      change (2 * π)⁻¹ * (starRingEnd ℂ (z : ℂ) * circleDeriv (fun z : Circle => (z : ℂ)) z).im = _
      rw [circleDeriv_coe, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
      simp
    rw [h1, mul_inv_cancel₀ (by positivity), one_smul]
  rw [← h]
  exact (CircleLattice.smooth_closed_angularForm contMDiff_circle_coe
    fun z => Circle.norm_coe z).1.const_smul _

end Manifold
