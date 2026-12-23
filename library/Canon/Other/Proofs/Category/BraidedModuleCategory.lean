import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided module categories

A braided module category over a braided monoidal category `A` is a module category with a natural
automorphism of the action, the loop of an object of `A` around one of the module, which obeys the
two relations of the braid group of the annulus.

## Main definitions

* `Canon.BraidedModuleCategory`: the structure on a left module category.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe v u v' u'

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  (M : Type u') [Category.{v'} M] [MonoidalLeftAction A M]

/-- A braided module category: a natural automorphism `loop X m` of `X ⊙ₗ m` such that the loop of
`X` around `Y ⊙ₗ m` is the loop around `m` between two braidings of `X` with `Y`, and the loop of
`X ⊗ Y` is made of the two loops and the inverse double braiding of `X` with `Y`.


-/
class BraidedModuleCategory where
  /-- The loop of an object of `A` around an object of the module. -/
  loop : ∀ (X : A) (m : M), X ⊙ₗ m ≅ X ⊙ₗ m
  loop_naturality_left : ∀ {X Y : A} (f : X ⟶ Y) (m : M),
    f ⊵ₗ m ≫ (loop Y m).hom = (loop X m).hom ≫ f ⊵ₗ m
  loop_naturality_right : ∀ (X : A) {m m' : M} (g : m ⟶ m'),
    X ⊴ₗ g ≫ (loop X m').hom = (loop X m).hom ≫ X ⊴ₗ g
  loop_action : ∀ (X Y : A) (m : M), (loop X (Y ⊙ₗ m)).hom =
    (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (loop X m).hom ≫
      (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom
  loop_tensor : ∀ (X Y : A) (m : M), (loop (X ⊗ Y) m).hom =
    ((β_ Y X).inv ≫ (β_ X Y).inv) ⊵ₗ m ≫ (αₗ X Y m).hom ≫ X ⊴ₗ (loop Y m).hom ≫
      (loop X (Y ⊙ₗ m)).hom ≫ (αₗ X Y m).inv

end Canon

end
