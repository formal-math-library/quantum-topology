import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components of compact manifolds

A compact locally connected space, in particular a compact manifold, has finitely many connected
components, and these are disjoint open pieces that are compact and connected.
-/

open TopologicalSpace
open scoped Manifold

namespace Canon

/-- A compact locally connected space has finitely many connected components. -/
theorem finite_connectedComponents (M : Type*) [TopologicalSpace M] [CompactSpace M]
    [LocallyConnectedSpace M] : Finite (ConnectedComponents M) :=
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  finite_of_compact_of_discrete

/-- A compact locally connected space is cut into finitely many disjoint open pieces that are
compact and connected. -/
theorem exists_connected_opens.{u} (M : Type u) [TopologicalSpace M] [CompactSpace M]
    [LocallyConnectedSpace M] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Opens M), (∀ x, ∃ i, x ∈ U i) ∧
      (Pairwise fun i j => Disjoint (U i : Set M) (U j)) ∧
      ∀ i, CompactSpace (U i) ∧ ConnectedSpace (U i) := by
  have := finite_connectedComponents M
  let U : ConnectedComponents M → Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c}, by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent⟩
  refine ⟨ConnectedComponents M, inferInstance, U, fun x => ⟨ConnectedComponents.mk x, rfl⟩,
    fun c d hcd => Set.disjoint_left.2 fun x hc hd => hcd (hc.symm.trans hd), fun c => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hU : (U (ConnectedComponents.mk x) : Set M) = connectedComponent x :=
    connectedComponents_preimage_singleton
  refine ⟨isCompact_iff_compactSpace.1 ?_, isConnected_iff_connectedSpace.1 ?_⟩
  · rw [hU]
    exact isClosed_connectedComponent.isCompact
  · rw [hU]
    exact isConnected_connectedComponent

instance {d : ℕ} (X : ClosedOrientedManifold d) : Finite (ConnectedComponents X.carrier) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) X.carrier
  finite_connectedComponents X.carrier

end Canon
