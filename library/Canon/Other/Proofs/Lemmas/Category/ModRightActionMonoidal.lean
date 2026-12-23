import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable

/-!
# The action from the right on modules as a monoidal functor

Acting from the right by one object and then by another is acting by their product, coherently: a
monoidal functor to the endofunctors of the category of modules.

## Main definitions

* `Canon.moduleRightActionMonoidal`: the monoidal structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The action from the right is monoidal. -/
@[instance_reducible]
def moduleRightActionMonoidal : (moduleRightAction a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (moduleRightActionUnitIso a).symm
      μIso := moduleRightActionTensorIso a
      μIso_hom_natural_left := fun {X Y} f X' => by
        ext M : 2
        refine Monad.Algebra.Hom.ext ?_
        show (M.A ◁ f) ▷ X' ≫ (α_ M.A Y X').hom = (α_ M.A X X').hom ≫ M.A ◁ f ▷ X'
        exact associator_naturality_middle _ _ _
      μIso_hom_natural_right := fun {X Y} X' f => by
        ext M : 2
        refine Monad.Algebra.Hom.ext ?_
        show (M.A ⊗ X') ◁ f ≫ (α_ M.A X' Y).hom = (α_ M.A X' X).hom ≫ M.A ◁ X' ◁ f
        exact associator_naturality_right _ _ _
      associativity := fun X Y Z => by
        ext M : 2
        refine Monad.Algebra.Hom.ext ?_
        show (α_ M.A X Y).hom ▷ Z ≫ (α_ M.A (X ⊗ Y) Z).hom ≫ M.A ◁ (α_ X Y Z).hom =
          𝟙 _ ≫ (α_ (M.A ⊗ X) Y Z).hom ≫ (α_ M.A X (Y ⊗ Z)).hom
        monoidal
      left_unitality := fun X => by
        ext M : 2
        refine Monad.Algebra.Hom.ext ?_
        show 𝟙 (M.A ⊗ X) = (ρ_ M.A).inv ▷ X ≫ (α_ M.A (𝟙_ A) X).hom ≫ M.A ◁ (λ_ X).hom
        monoidal
      right_unitality := fun X => by
        ext M : 2
        refine Monad.Algebra.Hom.ext ?_
        show 𝟙 (M.A ⊗ X) = (ρ_ (M.A ⊗ X)).inv ≫ (α_ M.A X (𝟙_ A)).hom ≫ M.A ◁ (ρ_ X).hom
        monoidal }

end Canon

end
