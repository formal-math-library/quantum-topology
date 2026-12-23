import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Positive bases of algebras

A basis of an algebra over the integers is positive when its structure constants are non-negative.

## Main definitions

* `Canon.IsPositiveBasis`.
-/

namespace Canon

/-- A basis `b` of an algebra over `ℤ`, free as a `ℤ`-module, is positive when every coefficient
of every product of two basis vectors in the basis `b` is a non-negative integer.
-/
def IsPositiveBasis {κ A : Type*} [Semiring A] [Algebra ℤ A] (b : Module.Basis κ ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k

end Canon
