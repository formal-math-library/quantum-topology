import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Power series expansions of Laurent polynomial invariants

Quantum invariants of knots are Laurent polynomials in a variable `q` (or in a root of `q`).
Substituting `q = exp h` turns them into formal power series in `h` with rational coefficients.

## Main definitions

* `Canon.KnotPolynomial.expSubst c`: the ring homomorphism `ℤ[T;T⁻¹] →+* ℚ⟦h⟧` with
  `T ↦ exp (c * h)`.
-/

noncomputable section

open PowerSeries LaurentPolynomial

namespace Canon.KnotPolynomial

/-- The power series `exp (c * h)` as a unit of `ℚ⟦h⟧`, with inverse `exp (-c * h)`. -/
def expUnit (c : ℚ) : ℚ⟦X⟧ˣ where
  val := rescale c (PowerSeries.exp ℚ)
  inv := rescale (-c) (PowerSeries.exp ℚ)
  val_inv := by rw [exp_mul_exp_eq_exp_add]; simp
  inv_val := by rw [exp_mul_exp_eq_exp_add]; simp

/-- Substitution of `exp (c * h)` for the variable of an integral Laurent polynomial, giving a
power series in `h`.

For `c = 1` this is the substitution `q = exp h`; a Laurent polynomial in a variable `v` with
`v ^ k = q` is expanded with `c = 1 / k`.


-/
def expSubst (c : ℚ) : LaurentPolynomial ℤ →+* ℚ⟦X⟧ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) (expUnit c)

end Canon.KnotPolynomial
