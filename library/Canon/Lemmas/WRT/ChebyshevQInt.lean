/-
Chebyshev polynomials at the value of a loop of the Kauffman bracket are quantum integers.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Chebyshev polynomials at a loop value

For a unit `v` of a commutative ring, the Chebyshev polynomial `S_n` (Mathlib's
`Polynomial.Chebyshev.S`) takes the value `(-1)^n [n+1]_v` at `-(v + v⁻¹)`, where `[n]_v` is the
balanced quantum integer `QuantumGroup.qInt v n`.  With `v = A²` this is the Kauffman bracket of
the unknot coloured by `S_n`.
-/

open Polynomial

namespace WRT

variable {R : Type*} [CommRing R]

/-- `S_n(-(v + v⁻¹)) = (-1)^n [n+1]_v`. -/
theorem eval_S_neg_qInt_two (v : Rˣ) (n : ℕ) :
    (Chebyshev.S R n).eval (-(v : R) - ((v⁻¹ : Rˣ) : R)) =
      (-1) ^ n * QuantumGroup.qInt v ((n : ℤ) + 1) := by
  have h2 : QuantumGroup.qInt v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := QuantumGroup.qInt_two v
  induction n using Nat.twoStepInduction with
  | zero => simp [QuantumGroup.qInt_one]
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X, pow_one]
    rw [show ((1 : ℤ) + 1) = 2 by norm_num, h2]
    ring
  | more n ih0 ih1 =>
    have hS : Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.S R ((n + 1 : ℕ) : ℤ) - Chebyshev.S R (n : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two R n
    rw [hS, eval_sub, eval_mul, eval_X, ih1, ih0]
    have h3 := QuantumGroup.qInt_two_mul v ((n : ℤ) + 2)
    rw [h2] at h3
    have e1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 + 1 := by push_cast; ring
    have e3 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    rw [e1, e2]
    rw [e3] at h3
    rw [pow_succ (-1 : R) (n + 1), pow_succ (-1 : R) n]
    linear_combination ((-1 : R) ^ n) * h3

end WRT
