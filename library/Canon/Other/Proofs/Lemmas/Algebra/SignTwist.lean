import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Int.Units

/-!
# Matrices twisted by a field map and signs

A ring map `σ` of the scalars and a sign for each index act on square matrices by applying `σ`
to the entries and changing the sign of the entry `(a, b)` by those of `a` and `b`. This is a ring
endomorphism, and it keeps traces up to `σ`.

## Main definitions

* `Matrix.signTwist_o`: this endomorphism.
-/

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A sign is its own inverse in every ring. -/
private lemma sign_mul_self (u : ℤˣ) : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The entries mapped by `σ`, the entry `(a, b)` with the sign `ε a * ε b`. -/
def signTwist_o (σ : R →+* R) (ε : ι → ℤˣ) : Matrix ι ι R →+* Matrix ι ι R where
  toFun A := of fun a b => ((ε a * ε b : ℤˣ) : ℤ) * σ (A a b)
  map_one' := by
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp [sign_mul_self]
    · simp [one_apply_ne h]
  map_zero' := by ext a b; simp
  map_add' A B := by ext a b; simp [mul_add]
  map_mul' A B := by
    ext a b
    simp only [of_apply, mul_apply, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h : ((ε c : ℤ) : R) * ((ε c : ℤ) : R) = 1 := sign_mul_self _
    push_cast
    linear_combination
      (((ε a : ℤ) : R) * ((ε b : ℤ) : R) * σ (A a c) * σ (B c b)) * (-h)

@[simp]
lemma signTwist_apply (σ : R →+* R) (ε : ι → ℤˣ) (A : Matrix ι ι R) (a b : ι) :
    signTwist_o σ ε A a b = ((ε a * ε b : ℤˣ) : ℤ) * σ (A a b) := rfl

/-- A diagonal matrix is only mapped by `σ`. -/
lemma signTwist_diagonal (σ : R →+* R) (ε : ι → ℤˣ) (d : ι → R) :
    signTwist_o σ ε (diagonal d) = diagonal (σ ∘ d) := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · simp [sign_mul_self]
  · simp [diagonal_apply_ne _ h]

/-- A twisted matrix has for its trace the image of that of the matrix. -/
lemma trace_signTwist (σ : R →+* R) (ε : ι → ℤˣ) (A : Matrix ι ι R) :
    (signTwist_o σ ε A).trace = σ A.trace := by
  simp [Matrix.trace, sign_mul_self]

/-- A twist fixes the inverse of a unit that it fixes. -/
lemma signTwist_inv_eq {σ : R →+* R} {ε : ι → ℤˣ} {A : (Matrix ι ι R)ˣ}
    (h : signTwist_o σ ε A = A) : signTwist_o σ ε ↑A⁻¹ = ↑A⁻¹ := by
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  conv_lhs => enter [1]; rw [← h]
  rw [← map_mul, Units.mul_inv, map_one]

end Matrix
