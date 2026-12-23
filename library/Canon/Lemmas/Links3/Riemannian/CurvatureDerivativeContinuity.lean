/-
The norms of the derivatives of the curvature tensor are continuous.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Published3.Riemannian.CurvatureDerivative

/-!
# Continuity of the norms of the derivatives of the curvature tensor

* `Published3.Riemannian.continuous_curvatureDerivNormSqAt`: the function `|∇ᵐRm|²` of a smooth
  metric is continuous.
-/

open Bundle
open scoped Manifold ContDiff

namespace Published3.Riemannian

/-- The squared norm of the `m`-th covariant derivative of the curvature tensor is continuous. -/
theorem continuous_curvatureDerivNormSqAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (m : ℕ) : Continuous (curvatureDerivNormSqAt g m) := by
  refine (_root_.Riemannian.Global.contMDiff_derivSq g m).continuous.congr fun x => ?_
  set G := _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
    (chartAt (EuclideanSpace ℝ (Fin n)) x)
  have h1 : _root_.Riemannian.Coord.rmComp G = riemannTensor G := funext fun I => funext fun y =>
    (_root_.Riemannian.Coord.bilin_eq_sum (G y) _ (_root_.Riemannian.Coord.vec (I 3))).symm
  have h2 : _root_.Riemannian.Coord.covIter G m (_root_.Riemannian.Coord.rmComp G) =
      iteratedCovariantDerivative G (riemannTensor G) m := by
    induction m with
    | zero => exact h1
    | succ k ih => exact congrArg (covariantDerivative G) ih
  exact congrArg (fun S => tensorNormSq G S (chartAt (EuclideanSpace ℝ (Fin n)) x x)) h2

end Published3.Riemannian
