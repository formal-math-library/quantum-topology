import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation

/-!
# Orientation-preserving continuous maps of oriented manifolds

For homeomorphisms and open embeddings of oriented smooth manifolds that need not be
differentiable, preserving orientation is read from the local degree in charts.
-/

namespace Port

open Module
open scoped Manifold

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A continuous map between oriented manifolds of the same dimension preserves
orientation in the topological sense when at every interior point, read in the preferred charts
and corrected by a linear isomorphism carrying the one tangent orientation to the other, it has
local degree `+1`. It is the notion for homeomorphisms and open embeddings.

-/
def IsTopologicallyOrientationPreserving (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation J N) (f : M → N) : Prop :=
  Continuous f ∧ ∀ x : M, I.IsInteriorPoint x →
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      PreservesOrientation L.toLinearEquiv.toLinearMap (o.orient x) (o'.orient (f x)) ∧
      IsOrientationPreservingAt
        (fun v ↦ L.symm (extChartAt J (f x) (f ((extChartAt I x).symm v))))
        (extChartAt I x x)

end Port
