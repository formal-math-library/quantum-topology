/-
Unitary module categories are the semisimple C*-categories with a unitary action.
-/
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.TensorCat.UnitaryModule

/-!
# Unitary module categories and C*-categories

A unitary module category over a unitary fusion category is a semisimple C*-category with finitely
many simple objects and an action by a bilinear functor that commutes with the daggers, with unitary
constraints.

## Main result

* `TensorCat.isUnitaryModuleCategory_iff_isSemisimpleCStarCategory`: the two definitions agree.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] (M : Type u₂) [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M]

/-- **Unitary module categories** over a unitary fusion category `C` are the semisimple
C*-categories with finitely many simple objects on which `C` acts by a bilinear functor
`C × M ⥤ M` that commutes with the daggers, the constraints of the action being unitary. -/
theorem isUnitaryModuleCategory_iff_isSemisimpleCStarCategory :
    IsUnitaryModuleCategory C M ↔ IsSemisimpleCStarCategory M ∧
      (∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧
        ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
      ActionLinear ℂ C M ∧
      (∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
        dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
      (∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) ∧
      ∀ m : M, dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  constructor
  · intro h
    obtain ⟨hA, hS⟩ := h.finite_semisimple
    have : IsCStarCat M := ⟨fun f => h.eq_zero_of_dagger_comp_self f, h.cstarPositive⟩
    exact ⟨.of_isCStarCat M, hA.finite_simples, inferInstance, h.dagger_actionHom,
      h.dagger_actionAssocIso, h.dagger_actionUnitIso⟩
  · rintro ⟨hM, hfin, hlin, hdag, hα, hl⟩
    have := IsSemisimpleCStarCategory.isLocallyFinite M
    have hS := IsSemisimpleCStarCategory.isSemisimple M
    have := isExactModuleCategory_of_isSemisimple ℂ C M
    have hproj : EnoughProjectives M := ⟨fun X => ⟨{
      p := X
      projective := projective_of_isSemisimple_of_isLocallyFinite ℂ X
      f := 𝟙 X }⟩⟩
    exact { finite_semisimple := ⟨⟨hproj, hfin⟩, hS⟩
            eq_zero_of_dagger_comp_self := fun f =>
              IsCStarCategory.eq_zero_of_dagger_comp_self M f
            cstarPositive := IsCStarCategory.cstarPositive
            dagger_actionHom := hdag
            dagger_actionAssocIso := hα
            dagger_actionUnitIso := hl }

end TensorCat
