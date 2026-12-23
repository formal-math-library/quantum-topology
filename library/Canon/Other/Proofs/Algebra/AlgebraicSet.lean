import Mathlib.RingTheory.Nullstellensatz

/-!
# Algebraic sets in affine space
-/

namespace Canon

/-- A subset of the affine space `σ → k` is algebraic when it is the zero locus of an ideal of
polynomials in the coordinates.


-/
def IsAlgebraicSet {k : Type*} [Field k] {σ : Type*} (S : Set (σ → k)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ k), S = MvPolynomial.zeroLocus k I

end Canon
