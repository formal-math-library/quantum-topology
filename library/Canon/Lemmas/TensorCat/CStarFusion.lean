/-
C*-fusion categories and their module categories by norms.
-/
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.TensorCat.CStarModule

/-!
# C*-fusion categories by norms

A C*-fusion category and a C*-module category over it are given by positivity laws of the dagger.
Their spaces of morphisms are finite-dimensional, so these are the same categories as those of the
usual definition, where the spaces of morphisms carry complete norms with the C*-identity.

## Main results

* `TensorCat.isCStarFusion_iff_isCStarTensorCategory`: C*-fusion categories are the fusion
  categories that are C*-tensor categories.
* `TensorCat.isCStarModuleCategory_iff_isCStarCategory`: C*-module categories are the finite
  semisimple module categories on a C*-category with a dagger that fits the action.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- **C*-fusion categories by norms.**  A fusion category with a dagger is a C*-fusion category
exactly when it is a C*-tensor category: its spaces of morphisms have complete norms with the
C*-identity. -/
theorem isCStarFusion_iff_isCStarTensorCategory {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [hC : IsFusion ℂ C] [DaggerCategory C] :
    IsCStarFusion C ↔ IsCStarTensorCategory C := by
  constructor
  · intro h
    have := hC.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
    have : IsCStarCat C := ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, h.cstarPositive⟩
    exact
      { toIsCStarCategory := (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory
        monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ)
        monoidalLinear := IsMultitensor.monoidalLinear
        dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
        dagger_associator := IsUnitaryFusion.dagger_associator
        dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
        dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor }
  · intro h
    exact
      { eq_zero_of_dagger_comp_self := IsCStarCategory.eq_zero_of_dagger_comp_self C
        exists_comp_dagger_eq := fun f => h.cstarPositive f
        dagger_tensorHom := h.dagger_tensorHom
        dagger_associator := h.dagger_associator
        dagger_leftUnitor := h.dagger_leftUnitor
        dagger_rightUnitor := h.dagger_rightUnitor
        cstarPositive := h.cstarPositive }

/-- **C*-module categories by norms.**  A module category with a dagger over a C*-fusion category is
a C*-module category exactly when it is finite and semisimple and a C*-category, with complete norms
on its spaces of morphisms, the action commutes with the daggers, and the constraints of the action
are unitary. -/
theorem isCStarModuleCategory_iff_isCStarCategory {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [Preadditive C]
    [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] :
    IsCStarModuleCategory C M ↔ IsModuleCategory ℂ C M ∧ IsFiniteAbelian ℂ M ∧ IsSemisimple M ∧
      IsCStarCategory M ∧
      (∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
        dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
      (∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) ∧
      ∀ m : M, dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  constructor
  · intro h
    have : IsCStarCat M := ⟨h.eq_zero_of_dagger_comp_self, h.cstarPositive⟩
    have := h.finite_semisimple.1.toIsLocallyFinite
    have := h.finite_semisimple.2
    exact ⟨h.toIsModuleCategory, h.finite_semisimple.1, h.finite_semisimple.2,
      (IsSemisimpleCStarCategory.of_isCStarCat M).toIsCStarCategory, h.dagger_actionHom,
      h.dagger_actionAssocIso, h.dagger_actionUnitIso⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact
      { toIsModuleCategory := h1
        finite_semisimple := ⟨h2, h3⟩
        eq_zero_of_dagger_comp_self := IsCStarCategory.eq_zero_of_dagger_comp_self M
        cstarPositive := h4.cstarPositive
        dagger_actionHom := h5
        dagger_actionAssocIso := h6
        dagger_actionUnitIso := h7 }

end TensorCat
