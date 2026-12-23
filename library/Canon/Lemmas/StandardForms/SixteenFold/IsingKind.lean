import Canon.Lemmas.ModularExtension.Mext.FermionExtension
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.TensorCat.IsingBraiding

/-!
# Extensions of super vector spaces with an Ising object

A braided fusion category with simple objects `𝟙`, `ψ`, `σ` and the Ising fusion rules is a
minimal extension of super vector spaces with fermion `ψ`, and its braiding invariant is read
off the two eigenvalues of the braiding of `σ` with itself.  Conversely, in a minimal extension
with invariant `ξ`, `ξ ^ 8 = -1`, these eigenvalues are the standard R-symbols of `ξ`.
-/

universe v u

namespace StandardForms.SixteenFold

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Sixteen

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- A braided fusion category with the Ising fusion rules on `𝟙`, `ψ`, `σ` is a minimal
extension of super vector spaces with the fermion going to `ψ`; if the braiding of `σ` with
itself has eigenvalues `r₁`, `r₂` on the summands `𝟙`, `ψ` of `σ ⊗ σ`, every number `ξ` with
`ξ √2 = r₁ + r₂` is its braiding invariant. -/
theorem exists_minimalExtension_of_ising [IsFusion ℂ M] {ψ σ : M} (hψ : Simple ψ) (hσ : Simple σ)
    (hne : IsEmpty (ψ ≅ 𝟙_ M))
    (hall : ∀ Y : M, Simple Y → Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ))
    (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ M)) (hψσ : Nonempty (ψ ⊗ σ ≅ σ))
    (hσψ : Nonempty (σ ⊗ ψ ≅ σ)) (b : BinaryBicone (𝟙_ M) ψ) (hb : b.IsBilimit)
    (t : σ ⊗ σ ≅ b.pt) {r₁ r₂ : ℂ}
    (h₁ : (b.inl ≫ t.inv) ≫ (β_ σ σ).hom = r₁ • (b.inl ≫ t.inv))
    (h₂ : (b.inr ≫ t.inv) ≫ (β_ σ σ).hom = r₂ • (b.inr ≫ t.inv)) :
    ∃ (ι : SVec.1 ⥤ M) (_ : ι.Braided), IsMinimalExtension ι ∧
      Nonempty (ι.obj SVec.fermion ≅ ψ) ∧
      ∀ ξ : ℂ, ξ * (Real.sqrt 2 : ℝ) = r₁ + r₂ → IsInvariant ι ξ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hns : ¬ Simple b.pt := fun hs => by
    have : Mono b.inl := (SplitMono.mk b.fst b.inl_fst).mono
    have hne0 : b.inl ≠ 0 := fun h0 => id_nonzero (𝟙_ M) (by rw [← b.inl_fst, h0, zero_comp])
    have hiso : IsIso b.inl := (Simple.mono_isIso_iff_nonzero _).mpr hne0
    have h0 : b.snd = 0 := by rw [← cancel_epi b.inl, b.inl_snd, comp_zero]
    exact id_nonzero ψ (by rw [← b.inr_snd, h0, comp_zero])
  have hσ1 : IsEmpty (σ ≅ 𝟙_ M) :=
    ⟨fun i => hns (Simple.of_iso (t.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ M)))⟩
  have hσψ' : IsEmpty (σ ≅ ψ) :=
    ⟨fun i => hns (Simple.of_iso (t.symm ≪≫ (i ⊗ᵢ i) ≪≫ hψψ.some))⟩
  obtain ⟨hβ, hmon, -⟩ := exists_isingBraidingScalars ℂ hψ hσ hne hσ1 hσψ' hall hψψ hψσ hσψ
    ⟨b, ⟨hb⟩, ⟨t⟩⟩
  obtain ⟨e⟩ := hψψ
  have hM : HasTrivialMugerCenter M := hasTrivialMugerCenter_of_isIsing ℂ
    ⟨h1s, ψ, σ, hψ, hσ, hne, hall, ⟨e⟩, hψσ, hσψ, b, ⟨hb⟩, ⟨t⟩⟩
  have ho : Anticentralize ψ σ := hmon
  obtain ⟨ι, hB, hι, ⟨φ⟩⟩ := exists_isMinimalExtension_of_fermion hM e
    (by rw [hβ, neg_one_smul]) (fun Y hY hc => by
      rcases hall Y hY with h | h | ⟨⟨i⟩⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (ho.not_centralize e ((hc.of_iso_left i).symm)).elim)
  refine ⟨ι, hB, hι, ⟨φ⟩, fun ξ hξ => Or.inr ⟨σ, b.inl ≫ t.inv, φ.hom ≫ b.inr ≫ t.inv, r₁, r₂,
    hσ, isOdd_of_iso φ.symm hmon, ?_, ?_, h₁, ?_, hξ⟩⟩
  · intro h0
    apply id_nonzero (𝟙_ M)
    have h3 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inl_fst, h3, h0, zero_comp, zero_comp]
  · intro h0
    apply id_nonzero ψ
    have h3 : b.inr = φ.inv ≫ (φ.hom ≫ b.inr ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inr_snd, h3, h0, zero_comp, comp_zero, zero_comp]
  · simp only [Category.assoc] at h₂ ⊢
    rw [h₂, Linear.comp_smul]

/-- In a minimal extension of super vector spaces with invariant `ξ`, `ξ ^ 8 = -1`, the simple
objects are `𝟙`, the image `ψ` of the fermion and an object `σ` with the Ising fusion rules,
and the braiding of `σ` with itself acts on the summands of `σ ⊗ σ` by the standard R-symbols
`(ξ ∓ ξ ^ 5) / √2`. -/
theorem exists_isingData {ι : SVec.1 ⥤ M} [ι.Braided] (hι : IsMinimalExtension ι) {ξ : ℂ}
    (h : IsInvariant ι ξ) (h8 : ξ ^ 8 = -1) :
    ∃ σ : M, Simple σ ∧ IsEmpty (σ ≅ 𝟙_ M) ∧ IsEmpty (σ ≅ ι.obj SVec.fermion) ∧
      (∀ Y : M, Simple Y →
        Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ)) ∧
      Nonempty (ι.obj SVec.fermion ⊗ σ ≅ σ) ∧ Nonempty (σ ⊗ ι.obj SVec.fermion ≅ σ) ∧
      ∃ (b : BinaryBicone (𝟙_ M) (ι.obj SVec.fermion)) (_ : b.IsBilimit) (t : σ ⊗ σ ≅ b.pt),
        (b.inl ≫ t.inv) ≫ (β_ σ σ).hom =
            ((ξ - ξ ^ 5) / (Real.sqrt 2 : ℝ)) • (b.inl ≫ t.inv) ∧
          (b.inr ≫ t.inv) ≫ (β_ σ σ).hom =
            ((ξ + ξ ^ 5) / (Real.sqrt 2 : ℝ)) • (b.inr ≫ t.inv) := by
  have := hι.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hψs := hι.simple_fermion
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, ho, hσ1, hσψ, hall, ⟨l⟩, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, ha1, haψ, hψa, hall, hinv⟩
  swap
  · exfalso
    rcases hι.isCyclicType_or_isKleinType_of_isInvariant h ha ho ha1 haψ hψa hall hinv with
      ⟨h4, -⟩ | ⟨h4, -⟩
    · exact pow_eight_ne_neg_one (Or.inl h4) h8
    · exact pow_eight_ne_neg_one (Or.inr h4) h8
  refine ⟨σ, hσ, hσ1, hσψ, hall, ⟨l⟩, ⟨(β_ σ _) ≪≫ l⟩, b, hb, t, ?_⟩
  rcases hι.hasType h with ⟨-, hT⟩ | ⟨h4, -⟩ | ⟨h4, -⟩
  rotate_left
  · exact (pow_eight_ne_neg_one (Or.inl h4) h8).elim
  · exact (pow_eight_ne_neg_one (Or.inr h4) h8).elim
  obtain ⟨Q, ε, -, hg, -, hR, ⟨φ⟩⟩ := hT
  have hv : ∀ a : Multiplicative (ZMod 2), Q.v none none (some a) ≠ 0 := fun a h0 => by
    have h1 := Q.v_w none none (some a) (by simp [TambaraYamagami.fusion])
    rw [h0, zero_comp] at h1
    have h2 := Q.coeff_id (some a)
    rw [← h1, Q.coeff_zero] at h2
    exact zero_ne_one h2
  have : Simple (Q.X none) := Q.simple hg none
  have hodd : IsOdd ι (Q.X none) := by
    refine isOdd_of_iso φ (Q.braiding_comp_braiding_eq_smul fun u hu => ?_)
    obtain rfl : u = none := hu
    rw [hR]
    simp only [isingR, ofAdd_one_ne_one, if_false]
    linear_combination h8
  obtain ⟨θ⟩ : Nonempty (Q.X none ≅ σ) := by
    rcases hall (Q.X none) inferInstance with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h'
    · exact ((hι.isEmpty_iso_unit_of_isOdd hodd).false u).elim
    · exact ((hι.isEmpty_iso_fermion_of_isOdd hodd).false u).elim
    · exact h'
  have hi₀ : b.inl ≫ t.inv ≠ 0 := fun h0 => by
    apply id_nonzero (𝟙_ M)
    have h2 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inl_fst, h2, h0, zero_comp, zero_comp]
  have hj₀ : b.inr ≫ t.inv ≠ 0 := fun h0 => by
    apply id_nonzero (ι.obj SVec.fermion)
    have h2 : b.inr = (b.inr ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inr_snd, h2, h0, zero_comp, zero_comp]
  obtain ⟨s₁, hs₁⟩ := exists_eq_smul_inl_comp b hb t
    (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M)) hι.hom_unit_fermion_eq_zero
    ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom)
  obtain ⟨s₂, hs₂⟩ := exists_eq_smul_inr_comp b hb t
    (IsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj SVec.fermion))
    hι.hom_fermion_unit_eq_zero ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom)
  have hi : ε.hom ≫ Q.v none none (some 1) ≠ 0 := fun h0 => by
    apply hv 1
    rw [← cancel_epi ε.hom, h0, comp_zero]
  have hj : φ.inv ≫ Q.v none none isingFermion ≠ 0 := fun h0 => by
    apply hv (Multiplicative.ofAdd 1)
    rw [← cancel_epi φ.inv, h0, comp_zero]
  have e₁ : Q.rSymbol none none (some 1) = s₁ := eq_of_comp_eq_smul (b.inl ≫ t.inv)
    (exists_eq_smul_inl_comp b hb t (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M))
      hι.hom_unit_fermion_eq_zero) (β_ σ σ).hom (comp_tensorHom_ne_zero θ hi) hi₀
    (comp_tensorHom_comp_braiding θ (by rw [Category.assoc, Q.v_braiding, Linear.comp_smul])) hs₁
  have e₂ : Q.rSymbol none none isingFermion = s₂ := eq_of_comp_eq_smul (b.inr ≫ t.inv)
    (exists_eq_smul_inr_comp b hb t
      (IsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj SVec.fermion))
      hι.hom_fermion_unit_eq_zero) (β_ σ σ).hom (comp_tensorHom_ne_zero θ hj) hj₀
    (comp_tensorHom_comp_braiding θ (by rw [Category.assoc, Q.v_braiding, Linear.comp_smul])) hs₂
  rw [hR] at e₁ e₂
  refine ⟨?_, ?_⟩
  · rw [hs₁, ← e₁]
    simp [isingR]
  · rw [hs₂, ← e₂]
    simp [isingR]

end StandardForms.SixteenFold
