/-
Restriction of a bimodule object along homomorphisms of monoid objects.
-/
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Restriction of scalars for bimodule objects

Let `A`, `A'`, `B`, `B'` be monoid objects of a monoidal category and `f : A' ⟶ A`, `g : B' ⟶ B`
homomorphisms of monoid objects. An `(A, B)`-bimodule object becomes an `(A', B')`-bimodule
object: `A'` acts on the left through `f` and `B'` acts on the right through `g`.

* `CategoryTheory.Bimod.restrict f g M`: the restriction of the bimodule object `M` along `f`
  and `g`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The restriction of an `(A, B)`-bimodule object `M` along homomorphisms of monoid objects
`f : A' ⟶ A` and `g : B' ⟶ B`: the object of `M`, on which `A'` acts on the left through `f` and
`B'` acts on the right through `g`. -/
def Bimod.restrict {A A' B B' : Mon C} (f : A' ⟶ A) (g : B' ⟶ B) (M : Bimod A B) :
    Bimod A' B' where
  X := M.X
  actLeft := f.hom ▷ M.X ≫ M.actLeft
  one_actLeft := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, IsMonHom.one_hom, M.one_actLeft]
  left_assoc := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, IsMonHom.mul_hom, tensorHom_def',
      MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc,
      M.left_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whisker_exchange_assoc]
    monoidal
  actRight := M.X ◁ g.hom ≫ M.actRight
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, M.actRight_one]
  right_assoc := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      M.right_assoc, MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
    monoidal
  middle_assoc := by
    rw [MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      M.middle_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange_assoc]
    monoidal

end CategoryTheory
