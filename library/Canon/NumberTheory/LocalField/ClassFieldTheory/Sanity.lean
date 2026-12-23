import Canon.NumberTheory.LocalField.ClassFieldTheory
import Canon.NumberTheory.LocalField.ClassFieldTheory.Existence
import Mathlib.GroupTheory.Index

namespace IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ks : Type*} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- Agreement with the source's phrasing: `r` is a reciprocity homomorphism iff for every finite
abelian `L ⊆ K^ab` there is an isomorphism `e : Kˣ/N_{L/K}Lˣ ≃* Gal(L/K)` with
`e(a mod N_{L/K}Lˣ) = r(a)|_L`. -/
theorem isLocalReciprocityLaw_iff_exists_mulEquiv
    (r : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)) :
    IsLocalReciprocityLaw K Ks r ↔
      ∀ (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
        [IsAbelianGalois K L],
        ∃ e : Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range ≃* Gal(L/K),
          ∀ a : Kˣ, e (a : Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range) =
            AlgEquiv.restrictNormalHom L (r a) := by
  constructor
  · intro h L _ _
    obtain ⟨hs, hk⟩ := h L
    refine ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hs), fun a => ?_⟩
    rfl
  · intro h L _ _
    obtain ⟨e, he⟩ := h L
    refine ⟨fun σ => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := e.surjective σ
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨a, (he a).symm⟩
    · ext a
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← he a, map_eq_one_iff e e.injective,
        QuotientGroup.eq_one_iff]

/-- The norm index equality: if `r` is a reciprocity homomorphism, then for every finite abelian
`L ⊆ K^ab` the norm group `N_{L/K}Lˣ` has index `[L : K]` in `Kˣ`. -/
theorem IsLocalReciprocityLaw.index_normGroup {r : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)}
    (h : IsLocalReciprocityLaw K Ks r) (L : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    (Units.map (Algebra.norm K : L →* K)).range.index = Module.finrank K L := by
  obtain ⟨hs, hk⟩ := h L
  rw [← hk, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- Non-instance: if `K^ab` contains a finite abelian extension `L` of `K` with `[L : K] > 1`,
then the trivial homomorphism `Kˣ → Gal(K^ab/K)` is not a reciprocity homomorphism. -/
theorem not_isLocalReciprocityLaw_one (L : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K L] [IsAbelianGalois K L] (hL : 1 < Module.finrank K L) :
    ¬ IsLocalReciprocityLaw K Ks (1 : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)) := by
  intro h
  obtain ⟨hs, -⟩ := h L
  have h1 : ∀ σ : Gal(L/K), σ = 1 := fun σ => by
    obtain ⟨a, ha⟩ := hs σ
    simpa only [MonoidHom.comp_one, MonoidHom.one_apply] using ha.symm
  have hc : Nat.card Gal(L/K) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun σ τ => (h1 σ).trans (h1 τ).symm⟩, ⟨1⟩⟩
  rw [IsGalois.card_aut_eq_finrank] at hc
  omega

/-- No normalisation is imposed: if `r` is a reciprocity homomorphism, then so is
`a ↦ r(a⁻¹)`; so the definition, like its source, does not single out a unique homomorphism. -/
theorem IsLocalReciprocityLaw.comp_inv {r : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)}
    (h : IsLocalReciprocityLaw K Ks r) : IsLocalReciprocityLaw K Ks (r.comp invMonoidHom) := by
  intro L _ _
  obtain ⟨hs, hk⟩ := h L
  refine ⟨fun σ => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hs σ
    exact ⟨a⁻¹, by
      simp only [MonoidHom.coe_comp, coe_invMonoidHom, Function.comp_apply, inv_inv]⟩
  · ext a
    have : a ∈ ((AlgEquiv.restrictNormalHom L).comp (r.comp invMonoidHom)).ker ↔
        a⁻¹ ∈ ((AlgEquiv.restrictNormalHom L).comp r).ker := by
      simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, coe_invMonoidHom, Function.comp_apply,
        map_inv, inv_eq_one, inv_mem_iff]
    rw [this, hk, inv_mem_iff]

/-- Agreement with the nt variant `LocalArtinMap` (nt-def-local-artin-map): the homomorphism of
every local Artin map is a reciprocity homomorphism. -/
theorem LocalArtinMap.isLocalReciprocityLaw (φ : LocalArtinMap K Ks) :
    IsLocalReciprocityLaw K Ks φ.toMonoidHom := by
  intro L _ _
  refine ⟨fun σ => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := φ.restrict_surjective L σ
    exact ⟨a, ha⟩
  · ext a
    exact φ.restrict_eq_one_iff L a

end IsNonarchimedeanLocalField
