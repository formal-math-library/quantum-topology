import Canon.Other.Proofs.KnotPolynomial.HExpansion
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The Melvin–Morton expansion of a family of coloured invariants

The coloured Jones polynomials of a knot form a family indexed by the dimension `N` of the colour.
After `q = exp h` the coefficient of `h ^ n` is a polynomial in `N` of degree at most `n`. Its
top degree part is the series that the Melvin–Morton–Rozansky theorem compares with the Alexander
polynomial. Rozansky's integral form of the same expansion is a power series in `q - 1` and
`α² = t + t⁻¹ - 2`, with `t` specialised to `q ^ N`.

Everything here is stated for an arbitrary family, so that it does not depend on how the coloured
Jones polynomial is computed.

## Main definitions

* `IsMelvinMortonExpansion f b`: `b n j` is the coefficient of `N ^ j * h ^ n` in the family `f`.
* `highestOrderPart b`: the diagonal series `∑ b n n * x ^ n`.
* `alexanderConwaySeries C`: the power series of a Conway polynomial `C`.
* `alphaSq`: the element `t + t⁻¹ - 2`.
* `IsIntegralMelvinMortonExpansion j F`: `F ∈ ℤ⟦q - 1, α²⟧` specialises to every `j N`.
-/

noncomputable section

open Finset

namespace Canon.KnotPolynomial

open PowerSeries in
/-- The numbers `b n j` are the Melvin–Morton coefficients of the family `f`: for every colour
`N ≥ 1`, the coefficient of `h ^ n` in `f N` is `∑ j ≤ n, b n j * N ^ j`.



-/
def IsMelvinMortonExpansion (f : ℕ → ℚ⟦X⟧) (b : ℕ → ℕ → ℚ) : Prop :=
  (∀ n j, n < j → b n j = 0) ∧
    ∀ N, 1 ≤ N → ∀ n, coeff n (f N) = ∑ j ∈ range (n + 1), b n j * (N : ℚ) ^ j

/-- The highest order part of Melvin–Morton coefficients `b`: the series whose coefficient in
degree `n` is the diagonal entry `b n n`.

-/
def highestOrderPart (b : ℕ → ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => b n n

/-- The power series `exp (h / 2) - exp (-h / 2)`. -/
def halfExpDiff : PowerSeries ℚ :=
  PowerSeries.rescale (1 / 2) (PowerSeries.exp ℚ) -
    PowerSeries.rescale (-(1 / 2)) (PowerSeries.exp ℚ)

/-- The power series `(exp (h / 2) - exp (-h / 2)) / h`, whose constant term is `1`. -/
def halfExpDiffDivX : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) halfExpDiff

/-- The Alexander–Conway power series of a Conway polynomial `C`: the series
`h / (exp (h / 2) - exp (-h / 2)) * C (exp (h / 2) - exp (-h / 2))`.

-/
def alexanderConwaySeries (C : Polynomial ℤ) : PowerSeries ℚ :=
  halfExpDiffDivX⁻¹ * Polynomial.aeval halfExpDiff C

open LaurentPolynomial in
/-- The element `α² = t + t⁻¹ - 2` of `ℤ[t, t⁻¹]`.

-/
def alphaSq : LaurentPolynomial ℤ :=
  T 1 + T (-1) - 2

/-- The unit `1 + (q - 1)` of `ℤ⟦q - 1⟧`. -/
def oneAddX : (PowerSeries ℤ)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (by simp)
  inv_val := by rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)

/-- The expansion of an integral Laurent polynomial in `q` in powers of `q - 1`. -/
def qSubOneExpansion : LaurentPolynomial ℤ →+* PowerSeries ℤ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) oneAddX

open PowerSeries in
/-- For a series `F` in `α²` and `q - 1` (the outer variable is `q - 1`), the series in `q - 1`
obtained by putting `t = q ^ N`, that is `α² = q ^ N + q ^ (-N) - 2`. -/
def specializeAlphaSq (N : ℕ) (F : ℤ⟦X⟧⟦X⟧) : ℤ⟦X⟧ :=
  let w := qSubOneExpansion (LaurentPolynomial.T N + LaurentPolynomial.T (-(N : ℤ)) - 2)
  mk fun n => ∑ i ∈ range (n + 1), coeff (n - i) ((coeff i F).subst w)

open PowerSeries in
/-- An integral Melvin–Morton expansion of a family `j` of Laurent polynomials in `q`: a series
in `ℤ⟦q - 1, α²⟧` which becomes `j N`, expanded in powers of `q - 1`, when `α²` is set equal to
`q ^ N + q ^ (-N) - 2`, for every `N ≥ 1`.



-/
def IsIntegralMelvinMortonExpansion (j : ℕ → LaurentPolynomial ℤ) (F : ℤ⟦X⟧⟦X⟧) : Prop :=
  ∀ N, 1 ≤ N → specializeAlphaSq N F = qSubOneExpansion (j N)

end Canon.KnotPolynomial
