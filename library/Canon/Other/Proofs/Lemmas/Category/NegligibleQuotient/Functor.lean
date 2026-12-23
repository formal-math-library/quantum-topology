import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Category.Ribbon.Functor
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The quotient functor as a linear ribbon functor

The functor to the quotient by negligible morphisms is the identity on objects, so it is strictly
monoidal, and it carries braiding and twist to their classes.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

variable {T : Type u} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [BraidedCategory T] [RightRigidCategory T] [RibbonCategory T]

/-- The quotient functor is strictly monoidal. -/
def functorCoreMonoidal : (functor T).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right X f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
    rfl
  left_unitality X := by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality X := by
    simp only [Iso.refl_hom]
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

instance functorMonoidal : (functor T).Monoidal := functorCoreMonoidal.toMonoidal

/-- The quotient functor is a ribbon functor. -/
theorem isRibbonFunctor_functor : IsRibbonFunctor (functor T) where
  map_braiding _ _ := (Category.id_comp _).trans (Category.comp_id _).symm
  map_twist _ := rfl

/-- The quotient functor is linear. -/
theorem functor_linear (k : Type w) [Semiring k] [Linear k T] [MonoidalLinear k T] :
    Functor.Linear k (functor T) where
  map_smul _ _ := rfl

end Canon.NegligibleQuotient
