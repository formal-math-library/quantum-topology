/-
The product of a torus of revolution and a circle.
-/
import Canon.Lemmas.Links3.Riemannian.PeriodicMetric
import Canon.Lemmas.Links3.Riemannian.WarpedRicci

/-!
# The product of a torus of revolution and a circle

The metric `dr² + f(r)² dμ² + dλ²` with `f(r) = 2 + cos (2 π r)` on the torus `ℝ³ / ℤ³`. Its
sectional curvatures have both signs.

* `Published3.Riemannian.WarpedTorus.metric`: the metric.
* `Published3.Riemannian.WarpedTorus.sectionalCurvature_eq`: its sectional curvatures.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.FlatTorus
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Riemannian.WarpedTorus

open _root_.Riemannian (warpedMetric warpedMetric_apply sectionalCurvature coord)

/-- The warping function `2 + cos (2 π r)`. -/
noncomputable def warp (r : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * r)

/-- The warping function is positive. -/
theorem one_le_warp (r : ℝ) : 1 ≤ warp r := by
  have := Real.neg_one_le_cos (2 * Real.pi * r)
  rw [warp]
  linarith

/-- The warping function is smooth. -/
theorem contDiff_warp : ContDiff ℝ ∞ warp :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- The derivative of the warping function. -/
theorem deriv_warp : deriv warp = fun r => -(2 * Real.pi * Real.sin (2 * Real.pi * r)) := by
  funext r
  have h : HasDerivAt warp (0 + -Real.sin (2 * Real.pi * r) * (2 * Real.pi * 1)) r :=
    (hasDerivAt_const r 2).add (((hasDerivAt_id r).const_mul (2 * Real.pi)).cos)
  rw [h.deriv]
  ring

/-- The second derivative of the warping function. -/
theorem deriv_deriv_warp (r : ℝ) :
    deriv (deriv warp) r = -((2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * r)) := by
  rw [deriv_warp]
  have h : HasDerivAt (fun r => -(2 * Real.pi * Real.sin (2 * Real.pi * r)))
      (-(2 * Real.pi * (Real.cos (2 * Real.pi * r) * (2 * Real.pi * 1)))) r :=
    ((((hasDerivAt_id r).const_mul (2 * Real.pi)).sin).const_mul (2 * Real.pi)).neg
  rw [h.deriv]
  ring

/-- The metric on `ℝ³` in coordinates. -/
noncomputable def form : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  warpedMetric warp fun _ => 1

/-- The metric is smooth. -/
theorem contDiff_form : ContDiff ℝ ∞ form :=
  (contDiff_const.add (_root_.Riemannian.contDiff_smul_const
    ((contDiff_warp.comp (coord 0).contDiff).pow 2) _)).add contDiff_const

/-- The metric is symmetric. -/
theorem form_symm (y u v : EuclideanSpace ℝ (Fin 3)) : form y u v = form y v u := by
  rw [form, warpedMetric_apply, warpedMetric_apply]
  ring

/-- The metric is positive definite. -/
theorem form_pos (y u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) : 0 < form y u u := by
  have h2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [form, warpedMetric_apply]
  nlinarith [mul_nonneg (sub_nonneg.2 (one_le_pow₀ (one_le_warp (y 0)) (n := 2))) (sq_nonneg (u 1))]

/-- The metric is periodic. -/
theorem form_periodic (x y : EuclideanSpace ℝ (Fin 3)) (h : proj x = proj y) : form x = form y := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
  have : warp (y 0) = warp (x 0) := by
    rw [warp, warp, ← sub_add_cancel (y 0) (x 0), hn, mul_add, add_comm (_ * _),
      mul_comm _ (n : ℝ), Real.cos_add_int_mul_two_pi]
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [form, warpedMetric_apply, warpedMetric_apply, this]

/-- The metric `dr² + (2 + cos (2 π r))² dμ² + dλ²` on the torus `ℝ³ / ℤ³`. -/
noncomputable def metric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun q : FlatTorus 3 => TangentSpace (𝓡 3) q) :=
  periodicMetric contDiff_form form_symm form_pos form_periodic

/-- The metric in the charts of the torus. -/
theorem chartMetric_eq {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) : chartMetric metric.inner e = form :=
  chartMetric_periodicMetric _ _ _ _ he

/-- The sectional curvature of the plane of `u` and `v` at a point with the coordinate `r`. -/
theorem sectionalCurvature_eq {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) (y u v : EuclideanSpace ℝ (Fin 3)) :
    sectionalCurvature (chartMetric metric.inner e) y u v =
      (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * y 0) * warp (y 0) * (u 0 * v 1 - u 1 * v 0) ^ 2 /
        (warp (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
          warp (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  have h0 : warp (y 0) ≠ 0 := (zero_lt_one.trans_le (one_le_warp _)).ne'
  rw [chartMetric_eq he, form, sectionalCurvature,
    _root_.Riemannian.warpedMetric_gram, Warped.curvature_apply
      ((contDiff_warp.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt) contDiffAt_const h0
      one_ne_zero, deriv_deriv_warp]
  simp only [deriv_const', one_pow, one_mul, mul_one, mul_zero, zero_mul, add_zero]
  congr 1
  ring

end Published3.Riemannian.WarpedTorus
