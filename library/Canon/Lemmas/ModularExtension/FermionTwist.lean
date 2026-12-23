import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The twist of a fermion

In a braided fusion category with a ribbon structure `θ`, let `X` be an object with
`X ⊗ X ≅ 𝟙` whose braiding with itself is `-𝟙`.  Closing the inverse braiding removes a kink
at the cost of an inverse twist, so `-(dim X)² = θ_X⁻¹ dim X`, and `(dim X)² = 1`: the twist
of `X` is minus its dimension.

* `TensorCat.IsRibbon.twistScalar_eq_neg_ribbonScalarDim`: the statement.
* `TensorCat.IsSuperModular.twist_app_eq_neg_id`: in a super-modular category, whose ribbon
  structure has positive dimensions, such an object has dimension `1` and twist `-1`.
* `TensorCat.IsSuperModular.ne_refl`: the identity is not the ribbon structure of a
  super-modular category.
* `TensorCat.IsSuperModular.exists_fermion_twistScalar`: a super-modular category has a
  transparent fermion of twist `-1`, and its dimension is `1`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Ribbon

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  [RightRigidCategory C]

/-- In a braided fusion category with a ribbon structure, an object `X` with `X ⊗ X ≅ 𝟙`
whose braiding with itself is `-𝟙` has a dimension of square `1`, and its twist is minus its
dimension. -/
theorem IsRibbon.twistScalar_eq_neg_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) {X : C}
    (e : X ⊗ X ≅ 𝟙_ C) (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    ribbonScalarDim k θ X ^ 2 = 1 ∧ twistScalar k θ X = -ribbonScalarDim k θ X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩
  have hsX' : Simple (𝟙_ C ⊗ X) := hX.simple_tensor_right k (𝟙_ C)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  have hbX := IsLocallyFinite.bijective_algebraMap_end k X
  have hb1 : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  -- the dimension of `X ⊗ X` is `1`, and it is the square of the dimension of `X`
  have hdXX : ribbonScalarDim k θ (X ⊗ X) = 1 := by
    rw [ribbonScalarDim_eq_of_iso k θ e, hR.1.ribbonScalarDim_unit k h1]
  have hd2 : ribbonScalarDim k θ X * ribbonScalarDim k θ X = 1 := by
    rw [← hR.1.ribbonScalarDim_tensor k hb1 X X, hdXX]
  -- the inverse braiding is `-𝟙`, and the inverse twist is the inverse scalar
  have hinv : (β_ X X).inv = (-1 : k) • 𝟙 (X ⊗ X) := by
    have h := (β_ X X).hom_inv_id
    rw [hβ, Preadditive.neg_comp, Category.id_comp] at h
    rw [neg_one_smul, ← h, neg_neg]
  have ht := twistScalar_smul_id k θ hbX
  have ht0 := twistScalar_ne_zero k θ hbX
  have hθinv : θ.inv.app X = (twistScalar k θ X)⁻¹ • 𝟙 X := by
    have h := θ.hom_inv_id_app X
    simp only [Functor.id_obj] at h
    rw [← ht, Linear.smul_comp, Category.id_comp] at h
    rw [← h, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  -- closing the inverse braiding removes a kink at the cost of an inverse twist
  have htr := hR.ribbonTrace_braiding_inv_self X
  rw [hinv, hθinv, ribbonTrace_smul, ribbonTrace_smul] at htr
  have hsc := congrArg (endScalar k) htr
  rw [endScalar_smul hb1, endScalar_smul hb1] at hsc
  change -1 * ribbonScalarDim k θ (X ⊗ X) = (twistScalar k θ X)⁻¹ * ribbonScalarDim k θ X
    at hsc
  rw [hdXX, mul_one] at hsc
  refine ⟨by rw [sq, hd2], ?_⟩
  have h2 : twistScalar k θ X * -1 = ribbonScalarDim k θ X := by
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [← h2, mul_neg_one, neg_neg]

end Ribbon

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- In a super-modular category an object `X` with `X ⊗ X ≅ 𝟙` whose braiding with itself is
`-𝟙` has dimension `1` and twist `-1`: its twist is minus its dimension, the square of the
dimension is `1`, and the dimension is positive. -/
theorem IsSuperModular.ribbonScalarDim_twistScalar_of_fermion (h : IsSuperModular B θ) {X : B}
    (e : X ⊗ X ≅ 𝟙_ B) (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    ribbonScalarDim ℂ θ X = 1 ∧ twistScalar ℂ θ X = -1 := by
  obtain ⟨hd, ht⟩ := h.isRibbon.twistScalar_eq_neg_ribbonScalarDim ℂ e hβ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have hunit : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩
  have hsX' : Simple (𝟙_ B ⊗ X) := hX.simple_tensor_right ℂ (𝟙_ B)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  obtain ⟨r, hr, hdr⟩ := h.2.1 X hsX
  have hr1 : r = 1 := by
    have h2 : ((r ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← hdr, hd, Complex.ofReal_one]
    have h3 : r ^ 2 = 1 := Complex.ofReal_injective h2
    nlinarith
  have hd1 : ribbonScalarDim ℂ θ X = 1 := by rw [hdr, hr1, Complex.ofReal_one]
  exact ⟨hd1, by rw [ht, hd1]⟩

/-- The ribbon structure of a super-modular category is `-𝟙` on every object `X` with
`X ⊗ X ≅ 𝟙` whose braiding with itself is `-𝟙`. -/
theorem IsSuperModular.twist_app_eq_neg_id (h : IsSuperModular B θ) {X : B}
    (e : X ⊗ X ≅ 𝟙_ B) (hβ : (β_ X X).hom = -𝟙 (X ⊗ X)) : θ.hom.app X = -𝟙 X := by
  obtain ⟨-, ht⟩ := h.ribbonScalarDim_twistScalar_of_fermion e hβ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have hunit : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have hX : IsInvertible X := (exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩
  have hsX' : Simple (𝟙_ B ⊗ X) := hX.simple_tensor_right ℂ (𝟙_ B)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  have hbX := IsLocallyFinite.bijective_algebraMap_end ℂ X
  rw [← twistScalar_smul_id ℂ θ hbX, ht, neg_one_smul]

/-- The identity is not the ribbon structure of a super-modular category: on the transparent
fermion it would be both `𝟙` and `-𝟙`. -/
theorem IsSuperModular.ne_refl : ¬ IsSuperModular B (Iso.refl (𝟭 B)) := by
  intro h
  obtain ⟨X, -, hβ, ⟨t⟩, -⟩ := h.exists_fermion
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB ℂ
  have hunit : 𝟙 (𝟙_ B) ≠ 0 := by
    have : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
    exact id_nonzero _
  have h1 : 𝟙 X = -𝟙 X := h.twist_app_eq_neg_id t hβ
  have hX0 : 𝟙 X = 0 := by
    have h5 : (2 : ℂ) • 𝟙 X = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  apply hunit
  rw [← t.inv_hom_id, ← Category.id_comp t.hom, ← id_tensorHom_id, hX0,
    MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]

/-- A super-modular category has a transparent fermion, a transparent object `X` with
self-braiding `-𝟙`, with `X ⊗ X ≅ 𝟙` and `X` not isomorphic to the unit object, whose twist is
`-1` and whose dimension is `1`. -/
theorem IsSuperModular.exists_fermion_twistScalar (h : IsSuperModular B θ) :
    ∃ X : B, mugerCenter B X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ B) ∧
      ¬ Nonempty (X ≅ 𝟙_ B) ∧ twistScalar ℂ θ X = -1 ∧ ribbonScalarDim ℂ θ X = 1 := by
  obtain ⟨X, hX, hβ, ⟨e⟩, hne⟩ := h.exists_fermion
  obtain ⟨hd, ht⟩ := h.ribbonScalarDim_twistScalar_of_fermion e hβ
  exact ⟨X, hX, hβ, ⟨e⟩, hne, ht, hd⟩

/-- The ribbon structure of a super-modular category is positive: the chosen representative of
every class of simple objects has a positive dimension. -/
theorem IsSuperModular.isPositiveTwist (h : IsSuperModular B θ) :
    IsPositiveTwist (RingHom.id ℂ) θ :=
  (isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).2 ⟨h.1, h.2.1⟩

/-- A super-modular category has at most one ribbon structure: two ribbon structures with
positive dimensions are equal. -/
theorem IsSuperModular.eq_of_isSuperModular {θ' : 𝟭 B ≅ 𝟭 B} (h : IsSuperModular B θ)
    (h' : IsSuperModular B θ') : θ = θ' :=
  h.isPositiveTwist.eq_of_isPremodular h.isPremodular h'.isPremodular h'.isPositiveTwist

end SuperModular

end TensorCat
