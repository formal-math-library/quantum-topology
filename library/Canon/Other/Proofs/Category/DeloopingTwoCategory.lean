import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The delooping of a monoidal category as a 2-category

A monoidal category deloops to the 2-category with one object whose category of endomorphisms is
the given category. It differs from `CategoryTheory.MonoidalSingleObj` in the order of composition:
here `f ∘ g`, which is `g ≫ f` in Mathlib's notation, is `f ⊗ g`.

## Main definitions

* `Canon.deloopingTwoCategory`: the delooping.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Canon

/-- The delooping of a monoidal category, as a bicategory structure on one object: the
objects of the category are the 1-morphisms, composed by the tensor product, and its morphisms
are the 2-morphisms.


-/
@[implicit_reducible]
def deloopingTwoCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Bicategory.{v, u} Unit where
  Hom _ _ := C
  id _ := 𝟙_ C
  comp f g := g ⊗ f
  whiskerLeft f _ _ η := η ▷ f
  whiskerRight η h := h ◁ η
  associator f g h := (α_ h g f).symm
  leftUnitor f := ρ_ f
  rightUnitor f := λ_ f
  whisker_exchange η θ := (MonoidalCategory.whisker_exchange θ η).symm

end Canon
