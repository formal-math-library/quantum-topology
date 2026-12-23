/-
Homeomorphic surfaces have the same number of boundary components.
-/
import Canon.Surface.BoundaryComponents
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.FinitePieces

/-!
# Boundary components of homeomorphic surfaces

A homeomorphism of surfaces carries boundary onto boundary, so it preserves the number of
boundary components.

## Main results

* `Surface.numBoundaryComponents_eq_of_homeomorph`: homeomorphic surfaces have the same number
  of boundary components.
-/

namespace Surface

/-- Homeomorphic surfaces have the same number of boundary components. -/
theorem numBoundaryComponents_eq_of_homeomorph {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] (e : S ≃ₜ S') : numBoundaryComponents S = numBoundaryComponents S' := by
  have h : e '' TopManifold.boundary 2 S = TopManifold.boundary 2 S' :=
    TopManifold.image_boundary e
  unfold numBoundaryComponents
  rw [← h]
  exact FinitePieces.card_connectedComponents_congr (e.image (TopManifold.boundary 2 S))

end Surface
