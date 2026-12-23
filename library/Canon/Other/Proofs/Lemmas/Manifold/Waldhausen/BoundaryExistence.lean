import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySeparation
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PeripheralPairing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TopologicalRigidity

/-!
# Existence of the inducing homeomorphism for non-empty boundary

In a Haken manifold with π₁-injective boundary that is no interval bundle, different boundary
components have different classes of groups. So an isomorphism of fundamental groups that preserves
peripheral structure pairs the boundary components, and peripheral rigidity of the side models
turns the pairing into a homeomorphism that induces the isomorphism, as chains of stages in the
models are finite.

## Main results

* `Canon.IsHaken.boundary_groups_separate`
* `Canon.IsHaken.exists_homeomorph_inducing_of_boundary`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

/-- Boundary components of a Haken manifold with π₁-injective boundary that is no interval bundle
are one when their groups are equal along a path. -/
theorem IsHaken.boundary_groups_separate {M : Type} [TopologicalSpace M]
    (hM : IsHaken M) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    (hI : ¬ IsIntervalBundleOverSurface M) (a c : manifoldBoundary 3 M) (γ : Quotient (a : M) c)
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩))
    (hge : ∀ α : Quotient a a, ∃ β : Quotient c c,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) :
    c ∈ connectedComponent a := by
  by_contra hac
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, -, hne, e, he⟩ :=
    hM.exists_sideModel ⟨a, a.2⟩ hM₀
  exact hI (hh.isIntervalBundleOverSurface_of_boundary_groups hb hne
    (Chartwise.isPeripherallyRigid_of_chains o o (Chartwise.not_forall_isStageChain_univ hP) hh hb
      (subset_univ _) hr hne) e he
    hM.isOrientable
    (hM.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hM.isOrientable ⟨a, a.2⟩)
    hM₀ (hM.isEmpty_connectedComponent_homeomorph_sphere a) hac γ hle hge)

/-- An isomorphism of the groups of Haken manifolds with π₁-injective non-empty boundary that
preserves peripheral structure is induced by a homeomorphism if the target is no interval
bundle over a surface. -/
theorem IsHaken.exists_homeomorph_inducing_of_boundary {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N]
    (hM : IsHaken M) (hN : IsHaken N) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    (hN₀ : IsPi1Injective (manifoldBoundary 3 N)) (hI : ¬ IsIntervalBundleOverSurface M)
    (hMb : (manifoldBoundary 3 M).Nonempty) (hNb : (manifoldBoundary 3 N).Nonempty)
    {y : N} {x : M} (φ : FundamentalGroup N y ≃* FundamentalGroup M x)
    (hφ : PreservesPeripheralStructure φ) :
    ∃ H : N ≃ₜ M, InducesOnFundamentalGroup (H : C(N, M)) φ.toMonoidHom := by
  have := hM.compactSpace
  have := hN.compactSpace
  have := hM.connectedSpace
  have := hN.connectedSpace
  have := hM.isIrreducible.1.locallyPathConnectedSpace
  have := hN.isIrreducible.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nonempty (manifoldBoundary 3 N) := hNb.to_subtype
  have hsepM := hM.boundary_groups_separate hM₀ hI
  have hns := fun a => hM.isEmpty_connectedComponent_homeomorph_sphere a
  have hsepN := hφ.boundary_groups_separate hM.isOrientable hN.isIrreducible.1
    (hN.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hN.isOrientable hNb)
    hM₀ hN₀ hns hsepM
  obtain ⟨e, Θ, hΘ⟩ := hφ.exists_boundary_pairing hM.isOrientable hN.isOrientable hM₀ hN₀
    (fun b => hN.isEmpty_connectedComponent_homeomorph_sphere b) hsepM hsepN
  obtain ⟨H, hH, hHΘ⟩ := hN.isIrreducible.exists_homeomorph_of_boundaryPathIso hM.isIrreducible
    hN.isOrientable hM.isOrientable IsEmbedding.subtypeVal Subtype.range_coe
    IsEmbedding.subtypeVal Subtype.range_coe Θ
  exact ⟨H, hΘ H hH hHΘ⟩

end Canon

end
