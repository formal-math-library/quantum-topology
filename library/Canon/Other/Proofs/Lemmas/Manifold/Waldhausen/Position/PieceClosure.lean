import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PiecePush

/-!
# The closure of a one-sided piece is π₁-injective

A π₁-injective surface with its edge in the crossed set loses only π₁-injective circles to it, so
each piece of it off that set is π₁-injective, and so is the closure of a one-sided piece, as it can
be pushed into the piece.

## Main results

* `Canon.SideCrossing.isPi1Injective_closure_piece`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The closure of a one-sided piece of a π₁-injective surface, crossed in π₁-injective circles, is
π₁-injective. -/
theorem SideCrossing.isPi1Injective_closure_piece {M : Type} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] {S : Set M} {D' : TwoSidedCut M}
    (C : SideCrossing S D'.surface (manifoldBoundary 3 M)) (hS : IsClosed S)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface) (hTinj : IsPi1Injective D'.surface)
    (hinj : IsPi1Injective ((S ∩ D'.surface) \ manifoldBoundary 3 M))
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ S) {y₀ : M}
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀)) :
    IsPi1Injective (closure (pathComponentIn (D'.surface \ S) y₀)) := by
  have := hTm.locallyPathConnectedSpace
  have hi : IsOpenEmbedding (inclusion (sdiff_subset : D'.surface \ S ⊆ D'.surface)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ D'.surface))) using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have := hi.locallyPathConnectedSpace
  have hTS : IsPi1Injective (D'.surface \ S) := by
    have h := C.isPi1Injective_sdiff hTm hTinj isClopen_univ hinj
    convert h using 1
    refine Set.ext fun z => ⟨fun hz => ⟨hz.1, ?_⟩, fun hz => ⟨hz.1, fun hzS => hz.2 (.inl ?_)⟩⟩
    · rintro (⟨p, -, rfl⟩ | h')
      exacts [hz.2 p.2.1, hz.2 (hTE ⟨hz.1, h'⟩)]
    · exact ⟨⟨z, hzS, hz.1⟩, trivial, rfl⟩
  have hPinj : IsPi1Injective (pathComponentIn (D'.surface \ S) y₀) :=
    hTS.of_components_subset pathComponentIn_subset fun y hy z hz => by
      rw [← pathComponentIn_congr hy]
      refine (joinedIn_iff_joined (pathComponentIn_subset hy)
        (connectedComponentIn_subset _ _ hz)).2 ?_
      rw [connectedComponentIn_eq_image (pathComponentIn_subset hy)] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rwa [← pathComponent_eq_connectedComponent] at hw
  obtain ⟨Φ, hΦ, hΦ0, -, hΦP⟩ := C.exists_push D'.isCompact.isClosed hS hP
  exact isPi1Injective_of_push subset_closure hΦ hΦ0 hΦP hPinj

end Canon

end
