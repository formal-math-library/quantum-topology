/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Double
import Canon.Lemmas.FundamentalGroup.CompactExhaustion
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Skein.FiniteGeneration.SublevelBordism
import Canon.Lemmas.Surface.InteriorModel

/-!
# Surface groups are limits of retracts of closed surface groups

Let `F` be a compact oriented surface, over any model with corners.  Its fundamental group is
that of its interior (`Manifold.exists_interior_fundamentalGroup_mulEquiv`), an oriented surface
without boundary (`Manifold.exists_interior_model`), every compact subset of which lies in a
compact domain with smooth boundary, a bordism from the empty manifold
(`Surface.exists_bordism_of_isCompact`).  Such a domain is a retract of its double, a closed
oriented surface (`BordismB.exists_double_retraction`).  A homomorphism from a finitely presented
group to the fundamental group of `F` uses finitely many loops and homotopies, so it lifts to
one of the domains (`FundamentalGroup.exists_lift_of_forall_isCompact_subset_range`).

## Main results

* `FundamentalGroup.mapOfEq_map_of_comp_eq_id`: a map with a continuous left inverse induces a
  split injection of fundamental groups.
* `Surface.exists_factor_closed_retract`: every homomorphism from a finitely presented group to
  the fundamental group of a compact oriented surface factors through a retract of the
  fundamental group of a closed oriented surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

/-- A continuous map with a continuous left inverse induces a split injection of fundamental
groups: the map induced by the left inverse, brought back to the base point, undoes it. -/
theorem FundamentalGroup.mapOfEq_map_of_comp_eq_id {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X)) (h : g.comp f = ContinuousMap.id X) (x : X)
    (hx : g (f x) = x) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hx (FundamentalGroup.map f x p) = p := by
  have key : ∀ k : C(X, X), k = ContinuousMap.id X → ∀ (hk : k x = x)
      (q : FundamentalGroup X x),
      (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk hk)).conj
        (FundamentalGroup.map k x q) = q := by
    rintro k rfl hk q
    rw [FundamentalGroup.map_id_apply]
    show (CategoryTheory.eqToIso
      (rfl : FundamentalGroupoid.mk x = FundamentalGroupoid.mk x)).conj q = q
    rw [CategoryTheory.eqToIso_refl, CategoryTheory.Iso.refl_conj]
  have h2 := key (g.comp f) h hx p
  rw [FundamentalGroup.map_comp_apply] at h2
  exact h2

/-- **Surface groups are limits of retracts of closed surface groups.**  Let `F` be a compact
Hausdorff oriented surface over any model with corners.  Every homomorphism `φ` from a free group
of finite rank to the fundamental group of `F` which kills finitely many relators factors,
through a homomorphism which kills the relators, through a group `Γ` which is a retract of the
fundamental group of a closed oriented surface `D`, a bordism from the empty manifold to
itself. -/
theorem Surface.exists_factor_closed_retract {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F] [CompactSpace F]
    (o : Manifold.Orientation J F) (x : F) {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (φ : FreeGroup (Fin k) →* FundamentalGroup F x) (hφ : ∀ r ∈ R, φ r = 1) :
    ∃ (D : BordismB (BordismB.ClosedOrientedManifold.empty 1)
        (BordismB.ClosedOrientedManifold.empty 1)) (d : D.carrier) (Γ : Type) (_ : Group Γ)
      (i : Γ →* FundamentalGroup D.carrier d) (ρ : FundamentalGroup D.carrier d →* Γ)
      (ι : Γ →* FundamentalGroup F x) (φ' : FreeGroup (Fin k) →* Γ),
      (∀ g, ρ (i g) = g) ∧ (∀ r ∈ R, φ' r = 1) ∧ ∀ g, ι (φ' g) = φ g := by
  obtain ⟨y, ⟨e⟩⟩ := Manifold.exists_interior_fundamentalGroup_mulEquiv (J := J) x
  obtain ⟨M, _, _, _, _, _, _, oM, h, hh, hrange⟩ := Manifold.exists_interior_model hE o
  -- the interior is homeomorphic to the small model
  let g : M ≃ₜ J.interior F :=
    hh.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨m₀, rfl⟩ := g.surjective y
  let e₁ : FundamentalGroup M m₀ ≃* FundamentalGroup (J.interior F) (g m₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map (g : C(M, J.interior F)) m₀)
      (FundamentalGroup.map_homeomorph_bijective g m₀)
  let φ₁ : FreeGroup (Fin k) →* FundamentalGroup M m₀ :=
    e₁.symm.toMonoidHom.comp (e.symm.toMonoidHom.comp φ)
  have hφ₁ : ∀ r ∈ R, φ₁ r = 1 := fun r hr => by
    show e₁.symm (e.symm (φ r)) = 1
    rw [hφ r hr, map_one, map_one]
  -- the compact pieces of the model
  choose L W j hjc hji hjK using fun a : {K : Set M // IsCompact K} =>
    Surface.exists_bordism_of_isCompact oM a.2
  obtain ⟨a, w, hw, φ', hφ', hlift⟩ :=
    FundamentalGroup.exists_lift_of_forall_isCompact_subset_range
      (W := fun a => (W a).carrier) (fun a => ⟨j a, hjc a⟩) hji
      (fun K hK => ⟨⟨K, hK⟩, hjK ⟨K, hK⟩⟩) m₀ R φ₁ hφ₁
  -- the double of the piece
  obtain ⟨D, i, r, hri⟩ := BordismB.exists_double_retraction (W a)
  have hrw : r (i w) = w := by
    have h1 := congrArg (fun f : C((W a).carrier, (W a).carrier) => f w) hri
    exact h1
  refine ⟨D, i w, FundamentalGroup (W a).carrier w, inferInstance, FundamentalGroup.map i w,
    FundamentalGroup.mapOfEq r hrw,
    e.toMonoidHom.comp (e₁.toMonoidHom.comp
      (FundamentalGroup.mapOfEq (⟨j a, hjc a⟩ : C((W a).carrier, M)) hw)),
    φ', fun p => FundamentalGroup.mapOfEq_map_of_comp_eq_id i r hri w hrw p, hφ', fun p => ?_⟩
  have h1 := hlift p
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe] at h1 ⊢
  rw [h1]
  simp [φ₁]
