/-
The central charge of a minimal extension of super vector spaces is its braiding invariant.
-/
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.TensorCat.PivotalTwist

/-!
# The central charge of a minimal extension of super vector spaces

For a minimal extension `ι` of the category of super vector spaces with a ribbon structure that
gives every simple object a positive dimension, the multiplicative central charge is the
braiding invariant `TensorCat.Sixteen.IsInvariant` of the extension
(`TensorCat.IsMinimalExtension.centralCharge_eq_of_isPositiveTwist`); in particular this holds
for the twist of a positive spherical structure
(`TensorCat.IsMinimalExtension.centralCharge_eq_of_isInvariant`).

The proof runs through the two types of `TensorCat.IsMinimalExtension.exists_ising_or_pointed`.

* Ising type: the central charge is the twist `θ_σ` of the odd simple object `σ`
  (`TensorCat.centralCharge_eq_twistScalar_of_three`).  The braiding of `σ` with itself acts on
  the two summands of `σ ⊗ σ` by scalars `R₁`, `R₂` with `R₁ + R₂ = θ_σ dim(σ)` and
  `dim(σ)² = 2` (`TensorCat.Sixteen.braiding_scalars_add_eq_twistScalar_mul_dim`), and
  `R₁ + R₂ = ξ √2` for the invariant `ξ`.
* pointed type: the central charge is the twist `θ_a` of an odd simple object `a`
  (`TensorCat.centralCharge_eq_twistScalar_of_four`), which is its braiding with itself, that
  is, the invariant.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Sixteen

section Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]

/-- In a ribbon fusion category over `ℂ`, let `σ` be a simple object whose tensor square is
the direct sum of the unit object and of a simple object `f` of dimension `1`, with inclusions
`i₁`, `i₂` and projections `p₁`, `p₂`.  If the braiding of `σ` with itself acts on the two
summands by the scalars `R₁` and `R₂`, then `R₁ + R₂ = θ_σ dim(σ)` and `dim(σ)² = 2`. -/
theorem braiding_scalars_add_eq_twistScalar_mul_dim {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {f σ : C}
    [Simple f] [Simple σ] (hdf : ribbonScalarDim ℂ θ f = 1) {i₁ : 𝟙_ C ⟶ σ ⊗ σ}
    {i₂ : f ⟶ σ ⊗ σ} {p₁ : σ ⊗ σ ⟶ 𝟙_ C} {p₂ : σ ⊗ σ ⟶ f} (h11 : i₁ ≫ p₁ = 𝟙 _)
    (h22 : i₂ ≫ p₂ = 𝟙 _) (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (σ ⊗ σ)) {R₁ R₂ : ℂ}
    (hβ1 : i₁ ≫ (β_ σ σ).hom = R₁ • i₁) (hβ2 : i₂ ≫ (β_ σ σ).hom = R₂ • i₂) :
    R₁ + R₂ = twistScalar ℂ θ σ * ribbonScalarDim ℂ θ σ ∧ ribbonScalarDim ℂ θ σ ^ 2 = 2 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hσ : Function.Bijective (algebraMap ℂ (End σ)) :=
    IsLocallyFinite.bijective_algebraMap_end ℂ σ
  have h4 : endScalar ℂ (ribbonTrace θ (𝟙 (𝟙_ C))) = 1 :=
    hθ.ribbonScalarDim_unit ℂ (id_nonzero _)
  have h5 : endScalar ℂ (ribbonTrace θ (𝟙 f)) = 1 := hdf
  constructor
  · obtain ⟨β, hβ⟩ : ∃ β : σ ⊗ σ ⟶ σ ⊗ σ, β = (β_ σ σ).hom := ⟨_, rfl⟩
    rw [← hβ] at hβ1 hβ2
    have h : ribbonTrace θ β = ribbonTrace θ (θ.hom.app σ) := by
      rw [hβ, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
      exact congrArg (ribbonTrace θ) (Pivotal.rightPartialTrace_braiding σ σᘁ (θ.app σ))
    have hA : β = β ≫ (p₁ ≫ i₁) + β ≫ (p₂ ≫ i₂) := by
      rw [← Preadditive.comp_add, htot, Category.comp_id]
    have h2 : ribbonTrace θ β = ribbonTrace θ (i₁ ≫ β ≫ p₁) + ribbonTrace θ (i₂ ≫ β ≫ p₂) := by
      rw [← ribbonTrace_comm θ (β ≫ p₁) i₁, ← ribbonTrace_comm θ (β ≫ p₂) i₂, ← ribbonTrace_add,
        Category.assoc, Category.assoc, ← hA]
    have e1 : i₁ ≫ β ≫ p₁ = R₁ • 𝟙 (𝟙_ C) := by
      rw [← Category.assoc, hβ1, Linear.smul_comp, h11]
    have e2 : i₂ ≫ β ≫ p₂ = R₂ • 𝟙 f := by
      rw [← Category.assoc, hβ2, Linear.smul_comp, h22]
    rw [h2, e1, e2, ← twistScalar_smul_id ℂ θ hσ, ribbonTrace_smul, ribbonTrace_smul,
      ribbonTrace_smul] at h
    have h3 := congrArg (endScalar ℂ) h
    rw [endScalar_add hU, endScalar_smul hU, endScalar_smul hU, endScalar_smul hU, h4, h5] at h3
    have h6 : endScalar ℂ (ribbonTrace θ (𝟙 σ)) = ribbonScalarDim ℂ θ σ := rfl
    rw [h6] at h3
    linear_combination h3
  · have h : ribbonTrace θ (𝟙 (σ ⊗ σ)) = ribbonTrace θ (𝟙 (𝟙_ C)) + ribbonTrace θ (𝟙 f) := by
      rw [← htot, ribbonTrace_add, ribbonTrace_comm θ p₁ i₁, ribbonTrace_comm θ p₂ i₂, h11, h22]
    have h3 : ribbonScalarDim ℂ θ (σ ⊗ σ) = 2 := by
      change endScalar ℂ (ribbonTrace θ (𝟙 (σ ⊗ σ))) = 2
      rw [h, endScalar_add hU, h4, h5]
      norm_num
    rw [hθ.ribbonScalarDim_tensor ℂ hU] at h3
    rw [pow_two]
    exact h3

end Trace

end Sixteen

open Sixteen

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : SVec.1 ⥤ M} [ι.Braided]

/-- **The central charge of a minimal extension of super vector spaces is its invariant.**
For a ribbon structure with positive dimensions on a minimal extension of the category of
super vector spaces, the multiplicative central charge is the braiding invariant of the
extension. -/
theorem IsMinimalExtension.centralCharge_eq_of_isPositiveTwist [RightRigidCategory M]
    (hι : IsMinimalExtension ι) {θ : 𝟭 M ≅ 𝟭 M} (hpos : IsPositiveTwist (RingHom.id ℂ) θ)
    {ξ : ℂ} (h : IsInvariant ι ξ) : centralCharge (RingHom.id ℂ) θ = ξ := by
  have hpre : IsPremodular ℂ θ := hpos.1
  have hF : IsFusion ℂ M := hpre.1
  have hθ : IsTwist θ := hpre.2.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ M))) := IsTensor.unit_end
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have := hι.additive
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have hβ := braiding_map_fermion ι
  have hbij := hι.bijective_algebraMap_end_fermion
  have hψ : Simple (ι.obj SVec.fermion) := hι.simple_fermion
  have hne := hι.isEmpty_fermion_iso_unit
  have hposs : ∀ X : M, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ) :=
    ((isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).1 hpos).2
  -- the dimension and the twist of the fermion
  have hdψ : ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 := by
    obtain ⟨r, hr0, hr⟩ := hposs _ hψ
    have h1 : ribbonScalarDim ℂ θ (ι.obj SVec.fermion) *
        ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 := by
      rw [← hθ.ribbonScalarDim_tensor ℂ hU, ribbonScalarDim_eq_of_iso ℂ θ e]
      exact hθ.ribbonScalarDim_unit ℂ (id_nonzero _)
    rw [hr] at h1 ⊢
    have h2 : r * r = 1 := by exact_mod_cast h1
    have h3 : r = 1 := by nlinarith
    rw [h3, Complex.ofReal_one]
  have htψ : twistScalar ℂ θ (ι.obj SVec.fermion) = -1 := by
    have h := braiding_self_scalar_mul_dim_sq hθ hbij (q := -1) (by rw [hβ, neg_smul, one_smul])
    rw [hdψ] at h
    linear_combination -h
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, hoσ, hσ1, hσψ, hall, -, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, hoa, ha1, haψ, hψa, hall, hinv⟩
  · -- the Ising type
    have hz12 : ∀ g : 𝟙_ M ⟶ ι.obj SVec.fermion, g = 0 := hι.hom_unit_fermion_eq_zero
    have hz21 : ∀ g : ι.obj SVec.fermion ⟶ 𝟙_ M, g = 0 := hι.hom_fermion_unit_eq_zero
    have h11 : (b.inl ≫ t.inv) ≫ t.hom ≫ b.fst = 𝟙 _ := by simp
    have h22 : (b.inr ≫ t.inv) ≫ t.hom ≫ b.snd = 𝟙 _ := by simp
    have htot : (t.hom ≫ b.fst) ≫ b.inl ≫ t.inv + (t.hom ≫ b.snd) ≫ b.inr ≫ t.inv =
        𝟙 (σ ⊗ σ) := by
      have h := IsBilimit.binary_total hb
      simp only [Category.assoc]
      rw [← Preadditive.comp_add, ← Category.assoc b.fst, ← Category.assoc b.snd,
        ← Preadditive.add_comp, h, Category.id_comp, Iso.hom_inv_id]
    obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ =
        endScalar ℂ ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.fst) := ⟨_, rfl⟩
    obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ =
        endScalar ℂ ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.snd) := ⟨_, rfl⟩
    have hβ1 : (b.inl ≫ t.inv) ≫ (β_ σ σ).hom = R₁ • (b.inl ≫ t.inv) := by
      have h : (b.inl ≫ t.inv) ≫ (β_ σ σ).hom =
          ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.fst) ≫ b.inl ≫ t.inv +
            ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.snd) ≫ b.inr ≫ t.inv := by
        conv_lhs => rw [← Category.comp_id ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom), ← htot]
        simp only [Category.assoc, Preadditive.comp_add]
      rw [h, hz12 ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.snd), zero_comp, add_zero,
        ← endScalar_smul_id_eq hU ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.fst),
        Linear.smul_comp, Category.id_comp, hR₁]
    have hβ2 : (b.inr ≫ t.inv) ≫ (β_ σ σ).hom = R₂ • (b.inr ≫ t.inv) := by
      have h : (b.inr ≫ t.inv) ≫ (β_ σ σ).hom =
          ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.fst) ≫ b.inl ≫ t.inv +
            ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.snd) ≫ b.inr ≫ t.inv := by
        conv_lhs => rw [← Category.comp_id ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom), ← htot]
        simp only [Category.assoc, Preadditive.comp_add]
      rw [h, hz21 ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.fst), zero_comp, zero_add,
        ← endScalar_smul_id_eq hbij ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom ≫ t.hom ≫ b.snd),
        Linear.smul_comp, Category.id_comp, hR₂]
    obtain ⟨hsum, hdσ⟩ :=
      braiding_scalars_add_eq_twistScalar_mul_dim hθ hdψ h11 h22 htot hβ1 hβ2
    obtain ⟨hc, -⟩ := centralCharge_eq_twistScalar_of_three hpre hne hσ1 hσψ hall hdψ htψ hdσ
    have hξ := hι.mul_sqrt_two_eq_of_bicone hoσ hall b hb t hβ1 hβ2 h
    obtain ⟨r, hr0, hr⟩ := hposs σ hσ
    have hr2 : r = Real.sqrt 2 := by
      rw [hr] at hdσ
      have h2 : r ^ 2 = 2 := by exact_mod_cast hdσ
      exact ((Real.sqrt_eq_iff_mul_self_eq (by norm_num) hr0.le).2 (by nlinarith)).symm
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [hc]
    apply mul_right_cancel₀ hs2
    rw [hξ, hsum, hr, hr2]
  · -- the pointed type
    have hda : ribbonScalarDim ℂ θ a = 1 := by
      obtain ⟨r, hr0, hr⟩ := hposs a ha
      have h1 : ribbonScalarDim ℂ θ a * ribbonScalarDim ℂ θ a = 1 := by
        rw [← hθ.ribbonScalarDim_tensor ℂ hU]
        rcases hι.nonempty_tensor_self_iso_of_isOdd hoa hinv with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
        · rw [ribbonScalarDim_eq_of_iso ℂ θ u]
          exact hθ.ribbonScalarDim_unit ℂ (id_nonzero _)
        · rw [ribbonScalarDim_eq_of_iso ℂ θ u]
          exact hdψ
      rw [hr] at h1 ⊢
      have h2 : r * r = 1 := by exact_mod_cast h1
      have h3 : r = 1 := by nlinarith
      rw [h3, Complex.ofReal_one]
    have hsa := hinv.simple_tensor_left ℂ a
    have htb : twistScalar ℂ θ (ι.obj SVec.fermion ⊗ a) = twistScalar ℂ θ a := by
      have hsψa : Simple (ι.obj SVec.fermion ⊗ a) := hinv.simple_tensor_right ℂ _
      rw [hθ.twistScalar_tensor_of_doubleBraiding hbij
        (IsLocallyFinite.bijective_algebraMap_end ℂ a) (id_nonzero _) (c := -1)
        (by rw [neg_smul, one_smul]; exact hoa), htψ]
      ring
    obtain ⟨hc, -⟩ :=
      centralCharge_eq_twistScalar_of_four hpre e hne ha1 haψ hψa hall hdψ htψ hda htb
    have h1 := hθ.braiding_self_eq_twistScalar_smul hinv hda
    have h2 := hι.braiding_self_eq_smul_of_isInvariant h hoa hinv
    rw [hc]
    exact smul_id_injective ℂ (id_nonzero (a ⊗ a)) (h1.symm.trans h2)

/-- For a positive spherical structure on a minimal extension of the category of super vector
spaces, the multiplicative central charge for the twist of the spherical structure is the
braiding invariant of the extension. -/
theorem IsMinimalExtension.centralCharge_eq_of_isInvariant [RightRigidCategory M]
    [PivotalCategoryB M] (hι : IsMinimalExtension ι)
    (hs : IsPositiveSpherical maxCyclotomicReal.toReal M) {ξ : ℂ} (h : IsInvariant ι ξ) :
    centralCharge (RingHom.id ℂ) (pivotalTwist M pivotalIso pivotalIso_naturality) = ξ :=
  hι.centralCharge_eq_of_isPositiveTwist hs.isPositiveTwist_pivotalTwist h

end TensorCat
