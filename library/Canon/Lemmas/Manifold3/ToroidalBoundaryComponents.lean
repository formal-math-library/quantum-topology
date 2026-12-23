/-
A compact 3-manifold whose boundary components are tori has toroidal boundary.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.FinCopies
import Canon.Manifold3.ToroidalBoundary

/-!
# Toroidal boundary from the boundary components

* `Manifold3.hasToroidalBoundary_of_forall_component`: a compact 3-manifold each of whose
  boundary components is a torus has toroidal boundary, as there are finitely many components.
-/

open Set Topology TopManifold

namespace Manifold3

/-- A compact 3-manifold whose boundary components are tori has toroidal boundary. -/
theorem hasToroidalBoundary_of_forall_component {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M)
    (h : ∀ x ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle)) :
    HasToroidalBoundary M := by
  let S := TopManifold.boundary 3 M
  have hS := IsTopologicalManifold.isTopologicalManifold_boundary (n := 2) hM
  obtain ⟨-, hT, ⟨cs⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hS
  have : LocallyConnectedSpace ↥S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).isCompact
  have : Finite (ConnectedComponents ↥S) := finite_of_compact_of_discrete
  let c : Fin (Nat.card (ConnectedComponents ↥S)) ≃ ConnectedComponents ↥S :=
    (Finite.equivFin _).symm
  choose r hr using fun i => ConnectedComponents.surjective_coe (c i)
  let Y : Fin (Nat.card (ConnectedComponents ↥S)) → Set ↥S := fun i => connectedComponent (r i)
  have hY : Pairwise (Function.onFun Disjoint Y) := fun i j hij =>
    connectedComponent_disjoint fun he => hij (c.injective (by
      rw [← hr i, ← hr j, ConnectedComponents.coe_eq_coe.2 he]))
  have htorus : ∀ i, Nonempty (↥(Y i) ≃ₜ Circle × Circle) := fun i =>
    ⟨((h _ (r i).2).some.symm.trans (Homeomorph.setCongr
      (connectedComponentIn_eq_image (r i).2))).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm |>.symm⟩
  have hU : ⋃ i, Y i = univ := eq_univ_of_forall fun x => mem_iUnion.2
    ⟨c.symm x, ConnectedComponents.coe_eq_coe'.1 (by rw [hr, Equiv.apply_symm_apply])⟩
  obtain ⟨g⟩ := nonempty_homeomorph_fin_prod hY htorus
  exact ⟨_, ⟨((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hU.symm)).trans g⟩⟩

end Manifold3
