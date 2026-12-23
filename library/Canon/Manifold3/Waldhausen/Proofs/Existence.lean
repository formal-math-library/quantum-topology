import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Other.Proofs.Lemmas.Manifold.HakenTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PeripheralPairing

/-!
# Waldhausen's existence theorem without a hypothesis on interval bundles

An isomorphism of the fundamental groups of Haken manifolds with π₁-injective boundary that
preserves the peripheral structures is induced by a homeomorphism, interval bundles included.  The
other part of the library excludes interval bundles only to know that different boundary components have
different classes.  When two components have the same class, both manifolds are products of closed
surfaces with the interval, and the theorem of Dehn, Nielsen and Baer on the surfaces gives the
homeomorphism.

## Main results

* `Canon.IsHaken.exists_surface_prod_of_not_separated`: two boundary components with one class
  make the manifold a product.
* `Canon.exists_homeomorph_inducing_of_prod`: the case of two products.
* `Canon.exists_homeomorph_inducing_of_isHaken_all`: existence for all Haken manifolds with
  π₁-injective boundary.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold ContDiff Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

/-- Different components of the boundary have different classes of groups. -/
def BoundaryGroupsSeparated (M : Type) [TopologicalSpace M] : Prop :=
  ∀ (a c : manifoldBoundary 3 M) (γ : Quotient (a : M) c),
    (∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
    (∀ α : Quotient a a, ∃ β : Quotient c c,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) →
      c ∈ connectedComponent a

/-- A Haken manifold with π₁-injective boundary in which two boundary components have one class
is the product of a closed orientable surface that is no sphere with the interval. -/
theorem IsHaken.exists_surface_prod_of_not_separated {M : Type} [TopologicalSpace M]
    (hM : IsHaken M) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    (hsep : ¬ BoundaryGroupsSeparated M) :
    ∃ (A : Type) (_ : TopologicalSpace A), ConnectedSpace A ∧ IsClosedTopologicalManifold 2 A ∧
      IsOrientableManifold 2 A ∧ (∀ a : A, Nontrivial (FundamentalGroup A a)) ∧
      Nonempty (M ≃ₜ A × I) := by
  simp only [BoundaryGroupsSeparated, not_forall, exists_prop] at hsep
  obtain ⟨a, c, γ, hle, hge, hac⟩ := hsep
  have := hM.compactSpace
  have := hM.connectedSpace
  have := hM.isOrientable.1.t2Space
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, -, hne, e, he⟩ :=
    hM.exists_sideModel ⟨a, a.2⟩ hM₀
  have hns := hM.isEmpty_connectedComponent_homeomorph_sphere a
  obtain ⟨Φ⟩ := hh.nonempty_homeomorph_prod_of_boundary_groups hb hne
    (Chartwise.isPeripherallyRigid_of_chains o o (Chartwise.not_forall_isStageChain_univ hP) hh hb
      (subset_univ _) hr hne) e he hM.isOrientable
    (hM.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hM.isOrientable ⟨a, a.2⟩)
    hM₀ hns hac γ hle hge
  have hA := hM.isOrientable.isClosedTopologicalManifold_boundaryComponent a
  have hAc : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  exact ⟨connectedComponent a, inferInstance, hAc, hA,
    hM.isOrientable.isOrientableManifold_boundaryComponent a,
    fun z => nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hA hns z, ⟨Φ⟩⟩

/-- An isomorphism of the groups of two products of closed orientable surfaces with the interval
is induced by a product homeomorphism. -/
theorem exists_homeomorph_inducing_of_prod {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    [ConnectedSpace A] [ConnectedSpace C] (hA : IsClosedTopologicalManifold 2 A)
    (hC : IsClosedTopologicalManifold 2 C) (hAo : IsOrientableManifold 2 A)
    (hCo : IsOrientableManifold 2 C) {c : C × I} {a : A × I}
    [Nontrivial (FundamentalGroup C c.1)]
    (φ : FundamentalGroup (C × I) c ≃* FundamentalGroup (A × I) a) :
    ∃ H : C × I ≃ₜ A × I,
      InducesOnFundamentalGroup (H : C(C × I, A × I)) φ.toMonoidHom := by
  have := FundamentalGroup.simplyConnectedSpace_unitInterval
  obtain ⟨c, t⟩ := c
  obtain ⟨a, s⟩ := a
  let pA := FundamentalGroup.fstMulEquiv (Y := I) a s
  let pC := FundamentalGroup.fstMulEquiv (Y := I) c t
  obtain ⟨g, q, hq⟩ := exists_homeomorph_inducing hC hA hCo hAo ((pC.symm.trans φ).trans pA)
  refine ⟨g.prodCongr (Homeomorph.refl I), q.prod (PathConnectedSpace.somePath t s),
    fun γ => pA.injective ?_⟩
  have h := hq (pC γ)
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, pC.symm_apply_apply] at h
  refine h.symm.trans ?_
  refine Eq.trans ?_ (FundamentalGroup.map_fundamentalGroupMulEquivOfPath
    (ContinuousMap.fst : C(A × I, A)) (q.prod (PathConnectedSpace.somePath t s)) _).symm
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
    (q := (q.prod (PathConnectedSpace.somePath t s)).map continuous_fst) (p := q)
    (by rw [show (q.prod (PathConnectedSpace.somePath t s)).map continuous_fst = q from rfl])]
  congr 1
  induction γ using Path.Homotopic.Quotient.ind with | mk l => rfl

/-- An isomorphism of the groups of Haken manifolds with π₁-injective non-empty boundary that
preserves the peripheral structures is induced by a homeomorphism. -/
theorem IsHaken.exists_homeomorph_inducing_of_boundary_all {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N]
    (hM : IsHaken M) (hN : IsHaken N) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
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
  have hnsM := fun a => hM.isEmpty_connectedComponent_homeomorph_sphere a
  have hnsN := fun b => hN.isEmpty_connectedComponent_homeomorph_sphere b
  have hπM := hM.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hM.isOrientable hMb
  have hπN := hN.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hN.isOrientable hNb
  by_cases hsepM : BoundaryGroupsSeparated M
  · have hsepN := hφ.boundary_groups_separate hM.isOrientable hN.isIrreducible.1 hπN hM₀ hN₀
      hnsM hsepM
    obtain ⟨e, Θ, hΘ⟩ := hφ.exists_boundary_pairing hM.isOrientable hN.isOrientable hM₀ hN₀
      hnsN hsepM hsepN
    obtain ⟨H, hH, hHΘ⟩ := hN.isIrreducible.exists_homeomorph_of_boundaryPathIso hM.isIrreducible
      hN.isOrientable hM.isOrientable IsEmbedding.subtypeVal Subtype.range_coe
      IsEmbedding.subtypeVal Subtype.range_coe Θ
    exact ⟨H, hΘ H hH hHΘ⟩
  have hsepN : ¬ BoundaryGroupsSeparated N := fun h => hsepM
    (hφ.symm.boundary_groups_separate hN.isOrientable hM.isIrreducible.1 hπM hN₀ hM₀ hnsN h)
  obtain ⟨A, _, _, hA, hAo, -, ⟨eM⟩⟩ := hM.exists_surface_prod_of_not_separated hM₀ hsepM
  obtain ⟨C, _, _, hC, hCo, hCn, ⟨eN⟩⟩ := hN.exists_surface_prod_of_not_separated hN₀ hsepN
  exact exists_homeomorph_inducing_of_model hφ eN eM fun φ' _ =>
    have := hCn (eN y).1
    exists_homeomorph_inducing_of_prod hA hC hAo hCo φ'

/-- An isomorphism of the groups of Haken manifolds with π₁-injective boundary that preserves the
peripheral structures is induced by a homeomorphism. -/
theorem exists_homeomorph_inducing_of_isHaken_all
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N)
    (hM₀ : IsPi1Injective (manifoldBoundary 3 M)) (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
    {y : N} {x : M} (φ : FundamentalGroup N y ≃* FundamentalGroup M x)
    (hφ : PreservesPeripheralStructure φ) :
    ∃ h : N ≃ₜ M, InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom := by
  have := hM.pathConnectedSpace
  have := hN.pathConnectedSpace
  rcases eq_empty_or_nonempty (manifoldBoundary 3 N) with hNb | hNb
  · exact exists_homeomorph_inducing_of_isHaken_closed hN hM hNb
      (hφ.manifoldBoundary_eq_empty_iff.1 hNb) φ
  obtain ⟨N', _, ⟨eN⟩⟩ := hN.isIrreducible.1.exists_homeomorph_type
  obtain ⟨M', _, ⟨eM⟩⟩ := hM.isIrreducible.1.exists_homeomorph_type
  have hMb : (manifoldBoundary 3 M).Nonempty := nonempty_iff_ne_empty.2 fun h =>
    hNb.ne_empty (hφ.manifoldBoundary_eq_empty_iff.2 h)
  exact exists_homeomorph_inducing_of_model hφ eN eM fun φ' hφ' =>
    IsHaken.exists_homeomorph_inducing_of_boundary_all (hM.of_homeomorph eM) (hN.of_homeomorph eN)
      (image_manifoldBoundary eM ▸ hM₀.image eM) (image_manifoldBoundary eN ▸ hN₀.image eN)
      (image_manifoldBoundary eM ▸ hMb.image eM)
      (image_manifoldBoundary eN ▸ hNb.image eN) φ' hφ'

end Canon

end
