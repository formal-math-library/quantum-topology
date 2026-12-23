import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product

/-!
# Invertible braided tensor categories

An object of the symmetric monoidal Morita 4-category of braided tensor categories is invertible
when its product with some object is equivalent to the unit, by 1-morphisms inverse to each other
up to equivalence.
-/

namespace Canon

universe w

variable {k : Type w} [CommRing k]

/-- A braided tensor category `A` is invertible in the Morita 4-category if for some braided
tensor category `A'` the product of `A` and `A'` is equivalent to the category of vector spaces:
there are central algebras in both directions whose two composites are equivalent, as
1-morphisms, to the identities: by centred bimodules inverse to each other, that is by invertible
2-morphisms, and not necessarily by an equivalence of tensor categories.


-/
def BraidedTensorCat.IsInvertible (A : BraidedTensorCat.{w, w, w + 1} k) : Prop :=
  ∃ (A' P : BraidedTensorCat.{w, w, w + 1} k) (_ : BraidedTensorCatProduct A A' P)
    (C : CentralAlgebra P (BraidedTensorCat.vect k))
    (D : CentralAlgebra (BraidedTensorCat.vect k) P)
    (X : CentralAlgebra P P)
    (Y : CentralAlgebra (BraidedTensorCat.vect k) (BraidedTensorCat.vect k)),
    Nonempty (CentralAlgebraComposition C D X) ∧ X.AreEquivalent (CentralAlgebra.id P) ∧
      Nonempty (CentralAlgebraComposition D C Y) ∧
      Y.AreEquivalent (CentralAlgebra.id (BraidedTensorCat.vect k))

end Canon
