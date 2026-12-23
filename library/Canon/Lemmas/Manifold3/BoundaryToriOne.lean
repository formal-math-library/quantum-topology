/-
The boundary of a manifold bounded by one torus.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.BoundaryTori

/-!
# A manifold bounded by one torus

## Main results

* `Manifold3.BoundaryTori.boundary_eq_range`: its boundary is the torus.
-/

open Set
open scoped Manifold

namespace Manifold3

/-- The boundary of a manifold bounded by one torus is this torus. -/
theorem BoundaryTori.boundary_eq_range {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : BoundaryTori M 1) :
    TopManifold.boundary 3 M = range (T.torus 0) := by
  rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
  exact iUnion_eq_const fun i => by rw [Fin.fin_one_eq_zero i]

end Manifold3
