import Canon.Lemmas.Port.Manifold.Boundary.Manifold
import Canon.Lemmas.Port.Topology.SingularHomology.FirstCohomology
import Canon.Lemmas.Port.Topology.SingularHomology.FundamentalChain

/-!
# Fundamental cycles of boundaries

A path connected boundary of a compact manifold without first homology modulo two has a
fundamental cycle with any coefficients, since there every one-cocycle is a coboundary.

## Main results

* `Port.IsTopologicalManifoldWithBoundary.exists_fundamentalChain_boundary`
-/

noncomputable section

open Finsupp Set Topology

namespace Port

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {m : ℕ}

namespace IsTopologicalManifoldWithBoundary

variable (hX : IsTopologicalManifoldWithBoundary (m + 3) X)
include hX

/-- The boundary is a manifold without boundary. -/
theorem isTopologicalManifoldWithBoundary_boundary :
    IsTopologicalManifoldWithBoundary (m + 2) (manifoldBoundary (m + 3) X) :=
  have := hX.t2Space
  have := hX.secondCountable
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hX.manifoldInterior_boundary_eq_univ

end IsTopologicalManifoldWithBoundary

end Port
