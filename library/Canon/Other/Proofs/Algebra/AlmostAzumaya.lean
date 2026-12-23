import Canon.Other.Proofs.Algebra.CenterSpectrum
import Canon.Other.Proofs.Algebra.PrimeRing
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.FiniteType

/-!
# Affine almost-Azumaya algebras and the PI degree

The class of algebras to which the unicity theorem applies, and the integer whose square is their
rank over the centre.
-/

namespace Canon

/-- A `k`-algebra is affine almost-Azumaya if it is finitely generated as an algebra, is a prime
ring, and is finitely generated as a module over its centre.



-/
structure IsAffineAlmostAzumaya (k A : Type*) [CommRing k] [Ring A] [Algebra k A] : Prop where
  finiteType : Algebra.FiniteType k A
  isPrimeRing : IsPrimeRing A
  finite_center : Module.Finite (Subalgebra.center k A) A

/-- A natural number `D` is the PI degree of a ring if the ring is prime and `D ^ 2` is its rank
over the centre, a domain: the dimension of the ring tensored with the field of fractions of the
centre.



-/
def HasPIDegree (A : Type*) [Ring A] (D : ℕ) : Prop :=
  IsPrimeRing A ∧ rankOverCenter A = (D : Cardinal) ^ 2

/-- A ring has at most one PI degree. -/
theorem HasPIDegree.unique {A : Type*} [Ring A] {D D' : ℕ} (h : HasPIDegree A D)
    (h' : HasPIDegree A D') : D = D' := by
  have : ((D ^ 2 : ℕ) : Cardinal) = ((D' ^ 2 : ℕ) : Cardinal) := by
    push_cast
    exact h.2.symm.trans h'.2
  exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective this)

end Canon
