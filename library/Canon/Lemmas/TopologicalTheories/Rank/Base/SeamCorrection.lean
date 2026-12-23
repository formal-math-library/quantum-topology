/-
The correction of cocycles of the sphere on the band, and its invisibility in the products.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Classes
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.Duality.Orientation

/-!
# Correcting cocycles on a band

Two cocycles that vanish off a set and agree on small simplices of a band containing it
differ on the band by a coboundary of a cochain vanishing off the set.  On a closed chain that
avoids two such sets, one in each summand, such corrections do not change the products.

## Main results

* `FarTopology.Rank.Base.exists_bandCorrection`: the correction.
* `FarTopology.Rank.Base.cupValue_add_correction`: its invisibility.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank SingularSubdivision

noncomputable section

namespace FarTopology.Rank.Base

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1}

/-- **The correction on the band.** -/
theorem exists_bandCorrection (ha : IsGroupCocycle a) {b : C(Y, X)} (hb : IsEmbedding b)
    {S : Set X} {W : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hW : equivariantCoboundary a W = 0) (hWS : W ∈ vanishingCochains Sᶜ 2)
    {ψ : singularCochain Y (MonoidAlgebra ℂ Γ) 2}
    (hψ : equivariantCoboundary (pullCochain b a) ψ = 0)
    (hψS : ψ ∈ vanishingCochains (b ⁻¹' Sᶜ) 2) {𝒰 : Set (Set Y)} (h𝒰 : ∀ V ∈ 𝒰, IsOpen V)
    (h𝒰' : ⋃₀ 𝒰 = univ)
    (h : ∀ σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌, (∃ V ∈ 𝒰, ∀ t, toMap σ t ∈ V) →
      ψ σ = pullCochain b W σ) :
    ∃ θ ∈ vanishingCochains Sᶜ 1, pullCochain b (W + equivariantCoboundary a θ) = ψ := by
  have hba : IsGroupCocycle (pullCochain b a) := fun σ =>
    ha ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)
  set D := ψ - pullCochain b W
  have hD : equivariantCoboundary (pullCochain b a) D = 0 := by
    rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply, hψ,
      equivariantCoboundary_pullCochain, hW]
    exact sub_self _
  set C := b ⁻¹' Sᶜ
  have hcov : ⋃ V ∈ insert C 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨V, hV, hy⟩ := mem_sUnion.1 (h𝒰'.ge (mem_univ y))
    exact mem_biUnion (mem_insert_of_mem _ hV) ((h𝒰 V hV).interior_eq.symm ▸ hy)
  have hsmall : ∀ σ, IsSmall (insert C 𝒰) (toMap σ) →
      equivariantCoboundary (pullCochain b a) 0 σ = D σ := by
    rintro σ ⟨V, rfl | hV, hσV⟩ <;> rw [range_subset_iff] at hσV <;>
      rw [← twistedCoboundary_apply, map_zero] <;> symm
    · exact (sub_eq_zero.2 ((mem_relativeCochains_iff_forall.1 hψS σ hσV).trans
        (mem_relativeCochains_iff_forall.1 hWS _ fun t => by
          rw [toMap_toSSet_map]
          exact hσV t).symm))
    · exact sub_eq_zero.2 (h σ ⟨V, hV, hσV⟩)
  obtain ⟨η, hη, hηs⟩ := exists_eq_coboundary_of_small hcov hba hD 0 hsmall
  refine ⟨Rho.extendCochain b η, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · by_cases hr : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋1⦌) τ = σ
    · obtain ⟨τ, rfl⟩ := hr
      show pullCochain b (Rho.extendCochain b η) τ = 0
      rw [Rho.pullCochain_extendCochain hb,
        hηs τ ⟨C, mem_insert _ _, range_subset_iff.2 fun t => ?_⟩]
      · rfl
      · have := hσ t
        rw [toMap_toSSet_map] at this
        exact this
    · exact Function.extend_apply' _ _ _ hr
  · show pullCochain b W + pullCochain b (equivariantCoboundary a (Rho.extendCochain b η)) = ψ
    rw [← equivariantCoboundary_pullCochain, Rho.pullCochain_extendCochain hb, hη]
    exact add_sub_cancel _ _

/-- **Corrections do not change the products.** -/
theorem cupValue_add_correction (ha : IsGroupCocycle a) {S S' : Set X} {c : singularChain X 3}
    (hc : singularChainBoundary X 3 c = 0)
    (hcS : c ∈ singularChainsIn X Sᶜ 3 ⊔ singularChainsIn X S'ᶜ 3)
    {L θ : singularCochain X (MonoidAlgebra ℂ Γ) 1} {W' : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    {θ' : singularCochain X (MonoidAlgebra ℂ Γ) 1}
    (hL : equivariantCoboundary a L ∈ vanishingCochains Sᶜ 2) (hθ : θ ∈ vanishingCochains Sᶜ 1)
    (hW' : W' ∈ vanishingCochains S'ᶜ 2) (hθ' : θ' ∈ vanishingCochains S'ᶜ 1) :
    cupValue a 1 2 3 c (L + θ) (W' + equivariantCoboundary a θ') =
      cupValue a 1 2 3 c L W' := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hcS
  have hsplit : ∀ {p q : ℕ} (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
      (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q), φ ∈ vanishingCochains Sᶜ p →
      ψ ∈ vanishingCochains S'ᶜ q → cupValue a p q 3 (c₁ + c₂) φ ψ = 0 := fun φ ψ hφ hψ => by
    rw [cupValue_apply, map_add, ← cupValue_apply, ← cupValue_apply,
      cupValue_eq_zero_of_left hc₁ hφ, cupValue_eq_zero_of_right hc₂ φ hψ, add_zero]
  have hst := cupValue_singularChainBoundary ha 1 1 (c₁ + c₂) L θ'
  rw [hc, hsplit _ θ' hL hθ', zero_add, pow_one, neg_smul, one_smul] at hst
  have h0 : cupValue a 1 2 3 (c₁ + c₂) L (equivariantCoboundary a θ') = 0 := by
    have h1 : cupValue a 1 1 2 (0 : singularChain X 2) L θ' = 0 := by
      rw [cupValue_apply, map_zero]
    rw [h1] at hst
    exact neg_eq_zero.1 hst.symm
  rw [cupValue_add_left, map_add, h0, add_zero, hsplit θ _ hθ
    ((relativeCochains ℤ X (MonoidAlgebra ℂ Γ) S'ᶜ 2).add_mem hW'
      (coboundary_mem_vanishing hθ')), add_zero]

/-- An oriented fundamental chain of a whole space is closed. -/
theorem singularChainBoundary_eq_zero_of_univ {O : singularChain X 3 → X → Prop}
    {c : singularChain X 3} (h : IsOrientedFundamentalChain O univ c) :
    singularChainBoundary X 3 c = 0 := by
  have h1 := h.1
  rw [compl_univ] at h1
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) h1 h1

end FarTopology.Rank.Base

end
