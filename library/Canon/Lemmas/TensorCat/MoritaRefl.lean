import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.TensorCat.Morita

/-!
# Reflexivity of Morita equivalence and the unit object

* `TensorCat.IsMoritaEquivalent.refl`: a finite tensor category is categorically Morita equivalent to
  itself, through its regular module category, whose dual category is the category itself
  with the opposite tensor product; `TensorCat.IsMoritaEquivalent.refl_of_isFusion` is the case
  of a fusion category.
* `TensorCat.IsMoritaEquivalent.id_unit_ne_zero`: the unit object of `C` is not zero when `C`
  is Morita equivalent to a category with non-zero unit object.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u v₁ u₁ v₂ u₂

/-- A finite tensor category is categorically Morita equivalent to itself, through its regular module
category: this module category is exact, and its dual category is the category itself with
the opposite tensor product. -/
theorem IsMoritaEquivalent.refl (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsFiniteAbelian k C] :
    IsMoritaEquivalent k C C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : ∀ X : C, PreservesFiniteColimits (tensorRight X) := preservesFiniteColimits_tensorRight
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, C, inferInstance, inferInstance, inferInstance,
    inferInstance, isExactModuleCategory_self k C, isTensorEquivalent_mop_moduleEnd_self C⟩

/-- A fusion category is categorically Morita equivalent to itself, through its regular module
category. -/
theorem IsMoritaEquivalent.refl_of_isFusion (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    IsMoritaEquivalent k C C :=
  IsMoritaEquivalent.refl k C

/-- If `C` is categorically Morita equivalent to `D` and the unit object of `D` is not zero,
then the unit object of `C` is not zero. -/
theorem IsMoritaEquivalent.id_unit_ne_zero {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsMoritaEquivalent k C D) (hD : 𝟙 (𝟙_ D) ≠ 0) : 𝟙 (𝟙_ C) ≠ 0 := by
  obtain ⟨-, -, M, _, _, _, _, _, F, _, hF, _⟩ := h
  have := hF.faithful
  have := hF.additive
  exact id_unit_ne_zero_of_faithful_mop_moduleEnd k M F hD

end TensorCat
