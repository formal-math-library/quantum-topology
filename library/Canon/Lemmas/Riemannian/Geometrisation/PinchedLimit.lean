/-
The field of forms that a map pulls back from a metric.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.BoundedLimit
import Canon.Lemmas.Riemannian.Geometrisation.ClosedLimit
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# Pulled back forms

* `Riemannian.comapForm`: the field of forms that a map pulls back from a metric. If immersions of
  open sets of a manifold pull metrics back to forms that converge, the manifold is a limit.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The field of forms that a map pulls back from a metric. -/
def comapForm (f : H → M)
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : H) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) f x
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := h.inner (f x)
  B.bilinearComp D D

end Riemannian

end
