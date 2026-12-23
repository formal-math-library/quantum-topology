import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.UnitaryModule

/-!
# Daggers in a unitary module category

In a unitary module category `M` over a unitary fusion category `C` the dagger of a module
product of morphisms is the module product of the daggers, and the associativity and unit
constraints of the action are unitary. This file records the forms of these laws for the two
whiskerings and for the inverses of the constraints.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsUnitaryModuleCategory C M]

/-- In a unitary module category, acting by a morphism of `C` on an object of `M` commutes with
the daggers. -/
theorem IsUnitaryModuleCategory.dagger_actionHomLeft {c c' : C} (f : c ⟶ c') (m : M) :
    dagger (f ⊵ₗ m) = dagger f ⊵ₗ m := by
  rw [← actionHom_id, IsUnitaryModuleCategory.dagger_actionHom, DaggerCategory.dagger_id,
    actionHom_id]

/-- In a unitary module category, acting by an object of `C` on a morphism of `M` commutes with
the daggers. -/
theorem IsUnitaryModuleCategory.dagger_actionHomRight (c : C) {m m' : M} (g : m ⟶ m') :
    dagger (c ⊴ₗ g) = c ⊴ₗ dagger g := by
  rw [← id_actionHom, IsUnitaryModuleCategory.dagger_actionHom, DaggerCategory.dagger_id,
    id_actionHom]

/-- The dagger of the inverse of the associativity constraint of the action is the
constraint. -/
theorem IsUnitaryModuleCategory.dagger_actionAssocIso_inv (c c' : C) (m : M) :
    dagger (αₗ c c' m).inv = (αₗ c c' m).hom :=
  dagger_inv_of_dagger_hom _ (IsUnitaryModuleCategory.dagger_actionAssocIso c c' m)

end TensorCat
