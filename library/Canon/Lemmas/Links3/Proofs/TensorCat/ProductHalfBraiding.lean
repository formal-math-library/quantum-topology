import Canon.Other.Proofs.Lemmas.Category.ModularExtension.TensorAlgebra
import Canon.Published3.Category.PairFunctor

/-!
# The half-braiding of a product of two objects

The tensor product of two objects of a braided category passes any object by the inverse braiding of
the second factor and the braiding of the first.  This is the half-braiding of the value of the
canonical functor to the Drinfeld centre at the two objects.

## Main results

* `halfBraiding_pairFunctor`: the isomorphisms of the half-braiding.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.ProductHalfBraiding

universe v u

/-- **The half-braiding of a product** of two objects is that of the value of the canonical functor
to the Drinfeld centre. -/
theorem halfBraiding_pairFunctor {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (x : B × B) (Z : B) :
    (((DrinfeldCenter.pairFunctor B).obj x).2.β Z).hom = Canon.TensorAlgebra.halfBraiding x Z :=
  rfl

end Published3.Links.ProductHalfBraiding
