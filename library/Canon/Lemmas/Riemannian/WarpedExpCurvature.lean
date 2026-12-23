import Canon.Lemmas.Riemannian.Warped
import Canon.Riemannian.Curvature
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Curvature of warped metrics with exponential warping

The warped metrics `dr² + e^{2r} dμ² + h(r)² dλ²` on three-space: hyperbolic space (`h = exp`) and
the product of the hyperbolic plane with a line (`h = 1`), the latter also as a smooth metric.
-/

open scoped Topology Manifold ContDiff
open Bundle

namespace Riemannian

/-- The curvature tensor of `dr² + e^{2r} dμ² + h(r)² dλ²` where `h` is twice continuously
differentiable and does not vanish: the number `g(R(u, v) w, t)`. -/
theorem warpedMetric_exp_curvature_apply {h : ℝ → ℝ} {y : E3} (hh : ContDiffAt ℝ 2 h (y 0))
    (hh0 : h (y 0) ≠ 0) (u v w t : E3) :
    warpedMetric Real.exp h y (curvature (warpedMetric Real.exp h) y u v w) t =
      -(Real.exp (y 0) * Real.exp (y 0)
            * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + Real.exp (y 0) * deriv h (y 0) * Real.exp (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) := by
  have hf : ContDiffAt ℝ 2 Real.exp (y 0) := Real.contDiff_exp.contDiffAt
  have := warpedMetric_curvature_of_eventuallyEq (Γ := christoffel (warpedMetric Real.exp h))
    (hf.differentiableAt (by simp))
    (hh.differentiableAt (by simp)) (differentiableAt_deriv_of_contDiffAt hf)
    (differentiableAt_deriv_of_contDiffAt hh) (Real.exp_ne_zero _) hh0
    ((eventually_differentiableAt_and_ne hf hh (Real.exp_ne_zero _) hh0).mono
      fun z hz v w => by
        rw [christoffel, christoffelLower,
          inverse_warpedMetric_koszul hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
        norm_num) u v w t
  simpa [curvature] using this

/-- The form `dr² + e^{2r} dμ² + dλ²` is positive definite and its unit balls are bounded. -/
theorem warpedMetric_exp_one_pos_and_isVonNBounded (y : E3) :
    (∀ v : E3, v ≠ 0 → 0 < warpedMetric Real.exp (fun _ => 1) y v v) ∧
      Bornology.IsVonNBounded ℝ {v : E3 | warpedMetric Real.exp (fun _ => 1) y v v < 1} := by
  set c := min 1 (Real.exp (y 0) ^ 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have key : ∀ v : E3, c * ‖v‖ ^ 2 ≤ warpedMetric Real.exp (fun _ => 1) y v v := fun v => by
    have h1 : c ≤ 1 := min_le_left _ _
    have h2 : c ≤ Real.exp (y 0) ^ 2 := min_le_right _ _
    rw [warpedMetric_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, one_pow, one_mul]
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  refine ⟨fun v hv => (mul_pos hc0 (by positivity)).trans_le (key v),
    (NormedSpace.isVonNBounded_ball ℝ E3 (Real.sqrt c⁻¹)).subset fun v hv => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [inv_eq_one_div, lt_div_iff₀ hc0, mul_comm]
  exact (key v).trans_lt hv

set_option backward.isDefEq.respectTransparency false in
/-- The product of the hyperbolic plane and a line: the metric `dr² + e^{2r} dμ² + dλ²` on `ℝ³` as
a smooth Riemannian metric. -/
noncomputable def hyperbolicPlaneLineMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x) where
  inner := warpedMetric Real.exp fun _ => 1
  symm y v w := by
    have h : ∀ a b : E3, warpedMetric Real.exp (fun _ => 1) y a b =
        warpedMetric Real.exp (fun _ => 1) y b a := fun a b => by
      rw [warpedMetric_apply, warpedMetric_apply]
      ring
    exact h v w
  pos y := (warpedMetric_exp_one_pos_and_isVonNBounded y).1
  isVonNBounded y := (warpedMetric_exp_one_pos_and_isVonNBounded y).2
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hs : ContDiff ℝ ∞ (warpedMetric Real.exp fun _ => 1) :=
      (contDiff_const.add (contDiff_smul_const (((coord 0).contDiff.exp).pow 2)
        (coordForm 1 1))).add contDiff_const
    convert! hs.contDiffAt.contMDiffAt (x := x)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

end Riemannian
