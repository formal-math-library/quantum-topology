import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# The internal endomorphism monad of an object of a module category

Acting by the algebra of internal endomorphisms of an object of a left module category is a monad
on every right module category.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon.InternalEnd

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)

variable (M : Type u₃) [Category.{v₃} M] [MonoidalRightAction A M]

variable {M} in
/-- Acting on `m ⊙ᵣ U n` through `U n` is associative. -/
lemma action_assoc (m : M) (n : N) :
    ((αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n) ⊵ᵣ U.obj g ≫
        (αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n =
      ((αᵣ (m ⊙ᵣ U.obj n) (U.obj g) (U.obj g)).inv ≫ (m ⊙ᵣ U.obj n) ⊴ᵣ act adj g) ≫
        (αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n := by
  have h1 : (m ⊴ᵣ act adj n) ⊵ᵣ U.obj g = (αᵣ m (U.obj n ⊗ U.obj g) (U.obj g)).inv ≫
      m ⊴ᵣ (act adj n ▷ U.obj g) ≫ (αᵣ m (U.obj n) (U.obj g)).hom := by simp
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, h1]
  simp only [Category.assoc, MonoidalRightAction.action_actionHomRight, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_comp, ← act_mul,
    MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp,
    ← cancel_epi ((αᵣ m (U.obj n) (U.obj g)).hom ⊵ᵣ U.obj g),
    ← cancel_epi (αᵣ m (U.obj n ⊗ U.obj g) (U.obj g)).hom]
  simp only [MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHom_associator_assoc (U.obj n) (U.obj g) (U.obj g) m]
  simp only [Iso.hom_inv_id_assoc]

variable {M} in
/-- Acting on `m ⊙ᵣ U n` through `U n` is unital. -/
lemma action_unit (m : M) (n : N) :
    ((ρᵣ (m ⊙ᵣ U.obj n)).inv ≫ (m ⊙ᵣ U.obj n) ⊴ᵣ one adj) ≫
      (αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n = 𝟙 (m ⊙ᵣ U.obj n) := by
  simp only [Category.assoc, MonoidalRightAction.action_actionHomRight, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_comp, act_one]
  simp

/-- Acting by the internal endomorphism algebra, as a monad. -/
def monad : Monad M where
  toFunctor := MonoidalRightAction.actionRight M (U.obj g)
  η :=
    { app := fun m ↦ (ρᵣ m).inv ≫ m ⊴ᵣ one adj
      naturality := fun m m' f ↦ by
        change f ≫ (ρᵣ m').inv ≫ m' ⊴ᵣ one adj = ((ρᵣ m).inv ≫ m ⊴ᵣ one adj) ≫ f ⊵ᵣ U.obj g
        rw [Category.assoc, MonoidalRightAction.action_exchange,
          MonoidalRightAction.actionUnitIso_inv_naturality_assoc] }
  μ :=
    { app := fun m ↦ (αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g
      naturality := fun m m' f ↦ by
        change (f ⊵ᵣ U.obj g) ⊵ᵣ U.obj g ≫ (αᵣ m' _ _).inv ≫ m' ⊴ᵣ act adj g =
          ((αᵣ m _ _).inv ≫ m ⊴ᵣ act adj g) ≫ f ⊵ᵣ U.obj g
        rw [Category.assoc, MonoidalRightAction.action_exchange]
        simp }
  assoc m := action_assoc adj m g
  left_unit m := action_unit adj m g
  right_unit m := by
    change ((ρᵣ m).inv ≫ m ⊴ᵣ one adj) ⊵ᵣ U.obj g ≫
      (αᵣ m _ _).inv ≫ m ⊴ᵣ act adj g = 𝟙 (m ⊙ᵣ U.obj g)
    have h1 : (m ⊴ᵣ one adj) ⊵ᵣ U.obj g = (αᵣ m (𝟙_ A) (U.obj g)).inv ≫
        m ⊴ᵣ (one adj ▷ U.obj g) ≫ (αᵣ m (U.obj g) (U.obj g)).hom := by simp
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalRightAction.actionHomRight_comp, one_act]
    simp

end Canon.InternalEnd
