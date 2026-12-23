import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.RibbonEquivalence
import Canon.TensorCat.Unitary

/-!
# Dimensions in a unitary ribbon category

Let `C` be a ribbon category over `ℂ` with a dagger for which the trace of `f† ∘ f` is positive
for `f ≠ 0`, with `End 𝟙 = ℂ`.

* `TensorCat.ribbonScalarDim_nonneg_of_dagger`: if the dagger of a coevaluation of `X` is the
  evaluation composed with the braiding and the twist, the dimension of `X` is a real number
  `≥ 0`.
* `TensorCat.IsRibbonEquivalent.exists_ribbonScalarDim_eq`: a ribbon equivalence carries every
  object to an object of the same dimension.
* `TensorCat.IsRibbonEquivalent.false_of_neg_dim`: a ribbon category with an object of negative
  dimension is not ribbon equivalent to such a category.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [RightRigidCategory D]
  [DaggerCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- When the dagger of the coevaluation of `X` is the evaluation composed with the braiding and
the twist, and the traces of `f† ∘ f` are positive, the dimension of `X` is a non-negative real
number. -/
theorem ribbonScalarDim_nonneg_of_dagger
    (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ D)))) (hθ : IsTwist θ')
    (hpos : ∀ {X Y : D} (f : X ⟶ Y), f ≠ 0 →
      ∃ c : ℂ, 0 < c ∧ ribbonTrace θ' (f ≫ dagger f) = c • 𝟙 (𝟙_ D))
    (X X' : D) [ExactPairing X X']
    (hη : dagger (η_ X X') = θ'.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X') :
    0 ≤ ribbonScalarDim ℂ θ' X := by
  have h1 : ribbonDim θ' X = η_ X X' ≫ dagger (η_ X X') := by
    rw [hη, ribbonDim, ribbonTrace_eq_of_exactPairing θ' X X' (𝟙 X), Category.id_comp]
  have hid : 𝟙 (𝟙_ D) ≠ 0 := id_ne_zero_of_bijective_algebraMap hu
  rw [ribbonScalarDim, h1]
  rcases eq_or_ne (η_ X X') 0 with h0 | h0
  · simpa [h0] using (endScalar_smul_id ℂ hid 0).ge
  · obtain ⟨c, hc, htr⟩ := hpos _ h0
    obtain ⟨a, ha⟩ := hu.2 (η_ X X' ≫ dagger (η_ X X'))
    have ha' : η_ X X' ≫ dagger (η_ X X') = a • 𝟙 (𝟙_ D) := by
      rw [← ha, Algebra.algebraMap_eq_smul_one, End.one_def]
    have hd : ribbonTrace θ' (𝟙 (𝟙_ D)) = 𝟙 (𝟙_ D) := ribbonDim_unit θ' hθ.app_unit
    rw [ha', ribbonTrace_smul, hd] at htr
    rw [ha', show a • 𝟙 (𝟙_ D) = c • 𝟙 (𝟙_ D) from htr, endScalar_smul_id ℂ hid]
    exact hc.le

omit [MonoidalPreadditive D] [MonoidalLinear ℂ D] [DaggerCategory D] in
/-- A ribbon equivalence sends every object to an object of the same dimension. -/
theorem IsRibbonEquivalent.exists_ribbonScalarDim_eq {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbonEquivalent ℂ θ θ') (X : C) :
    ∃ Y : D, ribbonScalarDim ℂ θ' Y = ribbonScalarDim ℂ θ X := by
  obtain ⟨-, -, F, hF, hFt, hFe, hθ⟩ := h
  have := hFt.1
  have := hFt.2.1
  exact ⟨F.obj X, ribbonScalarDim_map ℂ F hθ X⟩

/-- A ribbon category with an object of negative dimension is not ribbon equivalent to a ribbon
category with a dagger in which the traces of `f† ∘ f` are positive and the dagger of some
coevaluation of every object is the evaluation composed with the braiding and the twist. -/
theorem IsRibbonEquivalent.false_of_neg_dim {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbonEquivalent ℂ θ θ')
    (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ D))))
    (hpos : ∀ {X Y : D} (f : X ⟶ Y), f ≠ 0 →
      ∃ c : ℂ, 0 < c ∧ ribbonTrace θ' (f ≫ dagger f) = c • 𝟙 (𝟙_ D))
    (hdual : ∀ X : D, ∃ (X' : D) (_ : ExactPairing X X'),
      dagger (η_ X X') = θ'.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X')
    {X : C} {r : ℝ} (hX : ribbonScalarDim ℂ θ X = r) (hr : r < 0) : False := by
  obtain ⟨Y, hY⟩ := h.exists_ribbonScalarDim_eq X
  obtain ⟨Y', _, hη⟩ := hdual Y
  have h0 := ribbonScalarDim_nonneg_of_dagger hu h.2.1.1 hpos Y Y' hη
  rw [hY, hX, Complex.zero_le_real] at h0
  linarith

end TensorCat
