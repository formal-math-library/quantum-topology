/-
Morita equivalence of fusion categories through semisimple and through exact module categories.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.Bridge
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.FusionMorita

/-!
# Morita equivalence of fusion categories and of tensor categories

* `TensorCat.isFusionMoritaEquivalent_iff_isMoritaEquivalent`: between fusion categories, Morita
  equivalence through indecomposable semisimple module categories is categorical Morita
  equivalence through exact module categories.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]

/-- For fusion categories Morita equivalence through indecomposable semisimple module categories
is categorical Morita equivalence through exact module categories. -/
theorem isFusionMoritaEquivalent_iff_isMoritaEquivalent :
    IsFusionMoritaEquivalent k C D ↔ IsMoritaEquivalent k C D := by
  constructor
  · rintro ⟨-, -, M, _, _, _, _, _, hfin, hss, -, he⟩
    have := isExactModuleCategory_of_isSemisimple k C M
    exact IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M he
  · intro h
    obtain ⟨-, hD, M, _, _, _, _, _, he⟩ := h
    have : IsTensor k (ModuleEnd k C M)ᴹᵒᵖ := he.isTensor_iff.1 hD
    obtain ⟨hfin, hss, hind⟩ :=
      MoritaCentre.indecomposable_of_isExactModuleCategory (k := k) (C := C) M
    exact ⟨inferInstance, inferInstance, M, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hfin, hss, hind, he⟩

end TensorCat
