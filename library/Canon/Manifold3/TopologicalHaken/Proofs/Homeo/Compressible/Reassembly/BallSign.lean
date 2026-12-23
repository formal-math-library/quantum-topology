/-
Signs of homeomorphisms of connected pieces.
-/
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# Signs between connected pieces

A homeomorphism of connected compact oriented manifolds has a sign on the interiors, as the
interior is connected.

## Main results

* `LowDimensionalTopology.exists_hasOrientationSign_interiorMap`.
-/

open AlgebraicTopology Set Metric Topology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

variable {K L : Type} [TopologicalSpace K] [TopologicalSpace L] [CompactSpace K] [ConnectedSpace K]

/-- The interior of a connected compact manifold is connected. -/
theorem connectedSpace_manifoldInterior (hK : IsTopologicalManifoldWithBoundary 3 K) :
    ConnectedSpace (manifoldInterior 3 K) := by
  have hi : manifoldInterior 3 K = (TopManifold.boundary 3 K)ᶜ := by
    rw [TopManifold.boundary_eq_other_of_other hK]
    exact (compl_compl _).symm
  have := (TopManifold.IsTopologicalManifold.ofOther hK).pathConnectedSpace_manifoldInterior
  rw [hi, show (TopManifold.boundary 3 K)ᶜ = TopManifold.manifoldInterior 3 K from
    Set.ext fun x => ⟨fun h {_} => h, fun h => h⟩]
  infer_instance

variable {O : singularChain (manifoldInterior 3 K) 3 → manifoldInterior 3 K → Prop}
  {P : singularChain (manifoldInterior 3 L) 3 → manifoldInterior 3 L → Prop}

/-- **A homeomorphism of connected compact manifolds has a sign on the interiors.** -/
theorem exists_hasOrientationSign_interiorMap (hK : IsTopologicalManifoldWithBoundary 3 K)
    [T2Space L] (hO : IsOrientation O) (hP : IsOrientation P) (h : K ≃ₜ L) :
    ∃ u, HasOrientationSign (interiorMap h) O P u := by
  have := hK.t2Space
  have := connectedSpace_manifoldInterior hK
  exact exists_hasOrientationSign hO hP three_ne_zero (isOpenEmbedding_interiorMap h)

end LowDimensionalTopology

end
