import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Category.Ribbon.Functor
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Full subcategories of the quotient by negligible morphisms

The modular categories of quantum groups, and their subcategories of integer weights, are full
subcategories of quotients by negligible morphisms, cut out by a class of objects upstairs. This
file says when a linear ribbon category is one of these, up to equivalence.
-/

universe w v u v' u'

namespace Canon

open CategoryTheory

/-- `C` is, up to equivalence of linear ribbon categories, the full subcategory of the quotient of
`T` by negligible morphisms whose objects are those isomorphic to the image of an object in `P`:
some linear ribbon functor from `C` to the quotient is fully faithful and has these objects as
its essential image. No semisimplicity is asserted, the pivotal structure that defines negligibility
is the one of the twist of `T`, and when the images of `P` are not closed under tensor products up
to isomorphism no such `C` exists. -/
def IsQuotientSubcategory (k : Type w) [Semiring k] {T : Type u} [Category.{v} T] [Preadditive T]
    [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
    [BraidedCategory T] [RightRigidCategory T] [RibbonCategory T] (P : ObjectProperty T)
    (C : Type u') [Category.{v'} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] : Prop :=
  ∃ (F : C ⥤ NegligibleQuotient T) (_ : F.Monoidal),
    IsRibbonFunctor F ∧ F.Additive ∧ Functor.Linear k F ∧ F.Full ∧ F.Faithful ∧
      ∀ Y, F.essImage Y ↔ ∃ X, P X ∧ Nonempty (Y ≅ (NegligibleQuotient.functor T).obj X)

end Canon
