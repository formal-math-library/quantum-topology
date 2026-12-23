/-
The gradient of an exponential on hyperbolic space in horospherical coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Published3.Riemannian.LaplaceBeltrami

/-!
# Hyperbolic space

Hyperbolic three-space is `ℝ³` with the metric `dr² + e^{2r} (dμ² + dλ²)`.

* `Published3.Riemannian.HyperbolicSpace.gradientNormSqAt_exp`: the function `eʳ` has `|∇eʳ|² =
  e^{2r}`. -/

namespace Published3.Riemannian.HyperbolicSpace

open _root_.Riemannian (hyperbolicMetric warpedMetric)

/-- In hyperbolic three-space the function `eʳ` has `|∇eʳ|² = e^{2r}`. -/
theorem gradientNormSqAt_exp (x : EuclideanSpace ℝ (Fin 3)) :
    gradientNormSqAt hyperbolicMetric (fun z => Real.exp (z 0)) x = Real.exp (x 0) ^ 2 := by
  have hc := IdentityChart.chartMetric_chartAt (warpedMetric Real.exp Real.exp) x
  have h : gradientNormSqAt hyperbolicMetric (fun z => Real.exp (z 0)) x =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x
        (gradient (warpedMetric Real.exp Real.exp) (fun z => Real.exp (z 0)) x) :=
    congrArg (fun m => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x
      (gradient m (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x)) hc
  have hd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x =
      Real.exp (x 0) • _root_.Riemannian.coord 0 :=
    ((_root_.Riemannian.coord 0).hasFDerivAt (x := x)).exp.fderiv
  rw [h, gradient_eq_inverse, _root_.Riemannian.inverse_warpedMetric (Real.exp_ne_zero _)
    (Real.exp_ne_zero _), hd, _root_.Riemannian.warpedInverse_apply]
  simp [sq]

end Published3.Riemannian.HyperbolicSpace
