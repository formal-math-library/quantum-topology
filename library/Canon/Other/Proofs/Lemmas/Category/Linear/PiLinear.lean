import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Families of objects in linear categories

A product of preadditive categories is preadditive, and a product of linear categories is linear,
componentwise. These are not instances: they are made so for the categories where they are used.
-/

namespace CategoryTheory

universe w v u t

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- A product of preadditive categories is preadditive. -/
@[implicit_reducible]
def piPreadditive [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

attribute [local instance] piPreadditive

/-- A product of linear categories is linear. -/
@[implicit_reducible]
def piLinear {k : Type t} [Semiring k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] :
    Linear k (∀ i, C i) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ _ _ _ := funext fun _ => Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := funext fun _ => Linear.comp_smul _ _ _ _ _ _

end CategoryTheory
