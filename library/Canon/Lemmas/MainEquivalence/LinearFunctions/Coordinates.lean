import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Data.Multiset.Defs

/-!
# Coordinates

Let `F : C ⥤ D` be a monoidal functor, for example pullback of sheaves along an affine map `Z ⟶ Y`.
Functions `x j` on `Z`, endomorphisms of the unit of `D`, are coordinates when all functions on `Z`
are polynomials in them over `Y`: the object of `C` with a couniversal arrow to the unit has the
monomials as a basis.

See more: Lurie, *Spectral algebraic geometry*, Section 19.2.

## Main definitions

* `MainEquivalence.HasCoordinates F x`: the functions `x` are coordinates.
-/

open CategoryTheory MonoidalCategory Limits

namespace MainEquivalence

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {J : Type w}

/-- The functions `x` are **coordinates**: the functions are the polynomials in them, so the
monomials are a basis. -/
def HasCoordinates (x : J → End (𝟙_ D)) : Prop :=
  ∃ (b : C) (β : F.obj b ⟶ 𝟙_ D) (t : Multiset J → (𝟙_ C ⟶ b)),
    (∀ N, Function.Bijective fun φ : N ⟶ b => F.map φ ≫ β) ∧
      Nonempty (IsColimit (Cofan.mk b t)) ∧
        ∀ l : List J, F.map (t l) ≫ β = (Functor.Monoidal.εIso F).inv ≫ (l.map x).prod

end MainEquivalence
