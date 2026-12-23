import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCurvature
import Canon.Lemmas.Riemannian.Surgery.Harnack.InitialTime
import Canon.Published3.Riemannian.CurvatureOperatorAt

/-!
# The curvature operator at a point of a manifold

The proof of the Harnack inequality takes the curvature operator at a point of a manifold as a
function of four indices.  Its values are the official components of the curvature operator.

## Main result

* `Published3.Links.CurvatureOperator.curvatureOperator_eq`
-/

open scoped Manifold ContDiff

namespace Published3.Links.CurvatureOperator

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The curvature operator of the proofs has the official components. -/
theorem curvatureOperator_eq (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (i j k l : Fin n) :
    _root_.Riemannian.Global.curvatureOperator g x i j k l =
      Riemannian.curvatureOperatorAt g x ![i, j, k, l] := by
  rw [Riemannian.curvatureOperatorAt, ← Riemannian.rmComp_eq]
  rfl

end Published3.Links.CurvatureOperator
