/-
The scalar curvature of warped metrics.
-/
import Canon.Lemmas.Links3.Riemannian.WarpedMetric
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The scalar curvature of warped metrics

* `Published3.RicciFlow.scalarCurvature_warpedMetric`: the scalar curvature of the metric
  `dr² + f(r)² dμ² + h(r)² dλ²`.
* `Published3.RicciFlow.scalarCurvature_expMetric`: for `f = h = e^{r²/8}` it is `-(1 + 3 r²/8)`, so
  this metric on `ℝ³` has unbounded curvature.
-/

open scoped ContDiff

namespace Published3.RicciFlow

open _root_.Riemannian (IsMetricOn warpedMetric)

/-- The scalar curvature of the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
theorem scalarCurvature_warpedMetric {f h : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0)) (hf0 : f (y 0) ≠ 0)
    (hh0 : h (y 0) ≠ 0) :
    Riemannian.scalarCurvature (warpedMetric f h) y =
      -2 * (deriv (deriv f) (y 0) / f (y 0) + deriv (deriv h) (y 0) / h (y 0) +
        deriv f (y 0) * deriv h (y 0) / (f (y 0) * h (y 0))) := by
  simp only [Riemannian.scalarCurvature, Riemannian.ricciEndomorphism,
    Riemannian.Warped.ricci_eq hf hh hf0 hh0, _root_.Riemannian.inverse_warpedMetric hf0 hh0]
  simp [_root_.Riemannian.warpedInverse_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- The metric `dr² + e^{r²/4} (dμ² + dλ²)` on `ℝ³`. -/
noncomputable abbrev expMetric :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  warpedMetric (fun r => Real.exp (r ^ 2 / 8)) fun r => Real.exp (r ^ 2 / 8)

private theorem hasDerivAt_exp (r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (r ^ 2 / 8)) (r / 4 * Real.exp (r ^ 2 / 8)) r := by
  convert ((hasDerivAt_pow 2 r).div_const 8).exp using 1
  push_cast
  ring

/-- The derivative of the warping function. -/
theorem deriv_exp_sq :
    deriv (fun r : ℝ => Real.exp (r ^ 2 / 8)) = fun r => r / 4 * Real.exp (r ^ 2 / 8) :=
  funext fun r => (hasDerivAt_exp r).deriv

/-- The second derivative of the warping function. -/
theorem deriv_deriv_exp_sq (r : ℝ) : deriv (deriv fun r : ℝ => Real.exp (r ^ 2 / 8)) r =
    (1 / 4 + r ^ 2 / 16) * Real.exp (r ^ 2 / 8) := by
  rw [deriv_exp_sq]
  refine HasDerivAt.deriv ?_
  exact (((hasDerivAt_id' r).div_const 4).fun_mul (hasDerivAt_exp r)).congr_deriv (by ring)

/-- The warping function is smooth. -/
theorem contDiff_exp_sq : ContDiff ℝ ∞ fun r : ℝ => Real.exp (r ^ 2 / 8) := by fun_prop

/-- It is a Riemannian metric. -/
theorem isMetricOn_expMetric : IsMetricOn expMetric Set.univ := by
  have h := Riemannian.Warped.isMetricOn contDiff_exp_sq contDiff_exp_sq
  rwa [Set.eq_univ_of_forall fun y : EuclideanSpace ℝ (Fin 3) =>
    (⟨Real.exp_ne_zero _, Real.exp_ne_zero _⟩ : Real.exp (y 0 ^ 2 / 8) ≠ 0 ∧ _)] at h

/-- Its scalar curvature is unbounded. -/
theorem scalarCurvature_expMetric (y : EuclideanSpace ℝ (Fin 3)) :
    Riemannian.scalarCurvature expMetric y = -(1 + 3 * y 0 ^ 2 / 8) := by
  have h : ContDiffAt ℝ 2 (fun r : ℝ => Real.exp (r ^ 2 / 8)) (y 0) :=
    (contDiff_exp_sq.of_le (by norm_cast)).contDiffAt
  rw [scalarCurvature_warpedMetric h h (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    deriv_deriv_exp_sq, deriv_exp_sq]
  field_simp
  ring

end Published3.RicciFlow
