import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Modules over an algebra in a category with an action

An algebra in a monoidal category is a monad on every category on which the monoidal category acts
from the left; its algebras are the modules over the algebra in that category.

## Main definitions

* `Canon.actionMonad`: acting by an algebra, as a monad.
* `Canon.moduleAct`: the action of the algebra on one of its modules.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe v u v' u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (B : Mon A)
  (M : Type u') [Category.{v'} M] [MonoidalLeftAction A M]

/-- Acting by an algebra, as a monad. -/
@[simps! obj map η_app μ_app]
def actionMonad : Monad M where
  toFunctor := actionLeft M B.X
  η :=
    { app := fun m ↦ (λₗ[A] m).inv ≫ (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ m
      naturality := fun m m' f ↦ by
        change f ≫ (λₗ[A] m').inv ≫ (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ m' =
            ((λₗ[A] m).inv ≫ (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ m) ≫ B.X ⊴ₗ f
        rw [Category.assoc, ← action_exchange, actionUnitIso_inv_naturality_assoc] }
  μ :=
    { app := fun m ↦ (αₗ B.X B.X m).inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m
      naturality := fun m m' f ↦ by
        change B.X ⊴ₗ B.X ⊴ₗ f ≫ (αₗ B.X B.X m').inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m' =
          ((αₗ B.X B.X m).inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m) ≫ B.X ⊴ₗ f
        rw [Category.assoc, ← action_exchange]
        simp }
  assoc m := by
    change B.X ⊴ₗ ((αₗ B.X B.X m).inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m) ≫ (αₗ B.X B.X m).inv ≫
        (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m =
      ((αₗ B.X B.X (B.X ⊙ₗ m)).inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ (B.X ⊙ₗ m)) ≫
          (αₗ B.X B.X m).inv ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m
    have h : (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ▷ B.X ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) = (α_ B.X B.X
        B.X).hom ≫ B.X ◁ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ≫ (MonObj.mul : B.X ⊗ B.X ⟶ B.X) :=
      MonObj.mul_assoc B.X
    rw [← cancel_epi (αₗ B.X B.X (B.X ⊙ₗ m)).hom, ← cancel_epi (αₗ (B.X ⊗ B.X) B.X m).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% (whiskerRight_actionHomLeft B.X (MonObj.mul : B.X ⊗ B.X ⟶ B.X) m),
        ← comp_actionHomLeft, h]
    simp only [comp_actionHomLeft, actionHomRight_comp, whiskerLeft_actionHomLeft, Category.assoc]
    rw [← associator_actionHom_assoc]
    simp
  left_unit m := by
    change ((λₗ[A] (B.X ⊙ₗ m)).inv ≫ (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ (B.X ⊙ₗ m)) ≫ (αₗ B.X B.X m).inv ≫
        (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m = 𝟙 _
    rw [← cancel_epi (λₗ[A] (B.X ⊙ₗ m)).hom, ← cancel_epi (αₗ (𝟙_ A) B.X m).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← reassoc_of% (whiskerRight_actionHomLeft B.X (MonObj.one : 𝟙_ A ⟶ B.X) m),
        ← comp_actionHomLeft, MonObj.one_mul]
    simp
  right_unit m := by
    change B.X ⊴ₗ ((λₗ[A] m).inv ≫ (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ m) ≫ (αₗ B.X B.X m).inv ≫
        (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ m = 𝟙 _
    rw [← cancel_epi (B.X ⊴ₗ (λₗ[A] m).hom), ← cancel_epi (αₗ B.X (𝟙_ A) m).hom]
    simp only [actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc, Category.comp_id]
    rw [← whiskerLeft_actionHomLeft_assoc, ← comp_actionHomLeft, MonObj.mul_one]
    simp

variable {B M}

/-- The action of the algebra on a module. -/
def moduleAct (X : (actionMonad B M).Algebra) : B.X ⊙ₗ X.A ⟶ X.A := X.a

/-- Maps of modules commute with the action. -/
@[reassoc]
theorem moduleAct_comm {X Y : (actionMonad B M).Algebra} (g : X ⟶ Y) :
    B.X ⊴ₗ g.f ≫ moduleAct Y = moduleAct X ≫ g.f :=
  g.h

/-- The unit of the algebra acts as the identity. -/
@[reassoc]
theorem moduleAct_one (X : (actionMonad B M).Algebra) :
    (MonObj.one : 𝟙_ A ⟶ B.X) ⊵ₗ X.A ≫ moduleAct X = (λₗ[A] X.A).hom := by
  rw [← cancel_epi (λₗ[A] X.A).inv, Iso.inv_hom_id, ← Category.assoc]
  exact X.unit

/-- The product of the algebra acts as acting twice. -/
@[reassoc]
theorem moduleAct_mul (X : (actionMonad B M).Algebra) :
    (MonObj.mul : B.X ⊗ B.X ⟶ B.X) ⊵ₗ X.A ≫ moduleAct X =
      (αₗ B.X B.X X.A).hom ≫ B.X ⊴ₗ moduleAct X ≫ moduleAct X := by
  rw [← cancel_epi (αₗ B.X B.X X.A).inv, Iso.inv_hom_id_assoc, ← Category.assoc]
  exact X.assoc

end Canon

end
