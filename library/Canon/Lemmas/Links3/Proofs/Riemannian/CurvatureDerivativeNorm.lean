import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCurvature
import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantDerivative
import Canon.Lemmas.Links3.Proofs.Riemannian.TensorInner
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Published3.Riemannian.CurvatureDerivative

/-!
# The norms of the covariant derivatives of the curvature tensor

The functions `|∇ᵏRm|²` of the proofs, in coordinates and on a manifold, are the official ones.

## Main results

* `Published3.Links.CurvatureDerivativeNorm.derivSq_eq`
* `Published3.Links.CurvatureDerivativeNorm.globalDerivSq_eq`
-/

open Riemannian
open scoped Manifold ContDiff

namespace Published3.Links.CurvatureDerivativeNorm

variable {n : ℕ}

/-- **The squared norm of the `k`-th covariant derivative of the curvature tensor**, for every
metric in coordinates. -/
theorem derivSq_eq (g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ) (k : ℕ) :
    Coord.derivSq g k = Published3.Riemannian.curvatureDerivNormSq g k := by
  refine (compSq_eq_tensorNormSq g _).trans ?_
  rw [CovariantDerivative.covIter_eq, Links.Riemannian.rmComp_eq]
  rfl

/-- The squared norm of the `k`-th covariant derivative of the curvature tensor at a point of a
Riemannian manifold. -/
theorem globalDerivSq_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (k : ℕ) (x : M) :
    Global.derivSq g k x = Published3.Riemannian.curvatureDerivNormSqAt g k x :=
  congrFun (derivSq_eq _ k) _

end Published3.Links.CurvatureDerivativeNorm
