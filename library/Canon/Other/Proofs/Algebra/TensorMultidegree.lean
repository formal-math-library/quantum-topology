import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# The tensor product of multigraded modules

A module graded by tuples of length `a` tensored with one graded by tuples of length `b` is
graded by tuples of length `a + b`: the part of a concatenated tuple is the image of the tensor
product of the two parts.

## Main definitions

* `Canon.tensorMultidegreePart A B j`: the part of multidegree `j` of the tensor product.
-/

namespace Canon

open scoped TensorProduct

variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] {ι : Type*} {a b : ℕ}

/-- The part of multidegree `j = (k, k')` of the tensor product of two multigraded modules with
parts `A k` and `B k'`: the image of `A k ⊗ B k'`, with `k` the first `a` entries of `j` and `k'`
the last `b`.

-/
def tensorMultidegreePart (A : (Fin a → ι) → Submodule R M) (B : (Fin b → ι) → Submodule R N)
    (j : Fin (a + b) → ι) : Submodule R (M ⊗[R] N) :=
  LinearMap.range (TensorProduct.mapIncl (A fun i ↦ j (i.castAdd b)) (B fun i ↦ j (i.natAdd a)))

end Canon
