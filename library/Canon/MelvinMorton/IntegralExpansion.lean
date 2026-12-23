/-
Rozansky's integral Melvin–Morton expansion of a knot given by a braid word.
-/
import Canon.ColoredJones.Braid
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The integral Melvin–Morton expansion

The coloured Jones polynomials `J N` of a knot, `N = 1, 2, …` the dimension of the colour, are
Laurent polynomials in `q`. Rozansky's integral Melvin–Morton expansion gathers them into one
power series in the two variables `q - 1` and `α²`: putting `α² = q ^ N + q ^ (-N) - 2` gives back
`J N`, expanded in powers of `q - 1`.

A series in `q - 1` and `α²` is kept here as a power series in `q - 1` whose coefficients are
power series in `α²`, so that the coefficient of `(q - 1) ^ n` is at hand as a series in `α²`.
The knot is given as the closure of a braid word, as for `ColoredJones.normalized`.

## Main definitions

* `MelvinMorton.expandAtOne`: the expansion of a Laurent polynomial in `q` in powers of `q - 1`.
* `MelvinMorton.alphaSq`: the series `q ^ N + q ^ (-N) - 2` in powers of `q - 1`.
* `MelvinMorton.specialize`: the substitution `α² = q ^ N + q ^ (-N) - 2`.
* `MelvinMorton.IsFamilyExpansion`: the series `F` gives back every member of a family `J` of
  Laurent polynomials.
* `MelvinMorton.IsIntegralExpansion`: the series `F` is the integral Melvin–Morton expansion of
  a braid word.
-/

namespace MelvinMorton

open PowerSeries

/-- The power series `1 + X`, as a unit of `ℤ⟦X⟧`; its inverse is `∑ k, (-1) ^ k * X ^ k`. -/
noncomputable def onePlusX : (PowerSeries ℤ)ˣ where
  val := 1 + X
  inv := PowerSeries.mk fun k => (-1) ^ k
  val_inv := by
    ext n
    rcases n with _ | n
    · simp
    · simp [add_mul, coeff_succ_X_mul, pow_succ]
  inv_val := by
    ext n
    rcases n with _ | n
    · simp
    · simp [mul_add, coeff_succ_mul_X, pow_succ]

/-- The expansion of a Laurent polynomial in `q` as a power series in `q - 1`: the ring
homomorphism `ℤ[q, q⁻¹] → ℤ⟦X⟧` sending `q` to `1 + X`. -/
noncomputable def expandAtOne : LaurentPolynomial ℤ →+* PowerSeries ℤ :=
  LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ)) onePlusX

/-- The Laurent polynomial `q ^ N + q ^ (-N) - 2`, expanded in powers of `q - 1`. It is the value
of `α² = t + t⁻¹ - 2` at `t = q ^ N`, and has no constant term. -/
noncomputable def alphaSq (N : ℕ) : PowerSeries ℤ :=
  expandAtOne (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2)

/-- The value at `α² = q ^ N + q ^ (-N) - 2` of a series `F = ∑ n, fₙ(α²) * (q - 1) ^ n` in the
two variables `q - 1` (outer) and `α²` (inner), as a power series in `q - 1`: the series
`∑ n, fₙ(q ^ N + q ^ (-N) - 2) * (q - 1) ^ n`, whose coefficient of `(q - 1) ^ k` is the sum over
`n + l = k` of the coefficient of `(q - 1) ^ l` in `fₙ(q ^ N + q ^ (-N) - 2)`. -/
noncomputable def specialize (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun k => ∑ p ∈ Finset.antidiagonal k,
    coeff p.2 ((coeff p.1 F).subst (alphaSq N))

/-- The series `F` in `q - 1` and `α²` gives back the family `J` of Laurent polynomials in `q`:
for every `N ≥ 1`, putting `α² = q ^ N + q ^ (-N) - 2` in `F` gives the expansion of `J N` in
powers of `q - 1`. The member `J 0` plays no part. -/
def IsFamilyExpansion (J : ℕ → LaurentPolynomial ℤ) (F : PowerSeries (PowerSeries ℤ)) : Prop :=
  ∀ N : ℕ, 1 ≤ N → specialize N F = expandAtOne (J N)

/-- `F`, a power series in `q - 1` whose coefficients are power series in `α²` with integer
coefficients, is the *integral Melvin–Morton expansion* of the braid word `w` on `m` strands,
that is, of the knot that is the closure of `w`. The coloured Jones polynomials of `w` with
value `1` on the unknot are Laurent polynomials `J N` in `q`, for all dimensions `N ≥ 1` of the
colour, and putting `α² = q ^ N + q ^ (-N) - 2` in `F` gives the expansion of `J N` in powers of
`q - 1`.

The polynomial `ColoredJones.normalized N m w` is written in the variable `T = q^{1/4}`; the
Laurent polynomial `J N` in `q` gives it when `q` is replaced by `T⁴`. When the closure of `w`
is a link of several components, some `ColoredJones.normalized N m w` need not be of this form,
and then `w` has no expansion.

Here `q` is the variable of the Jones polynomial: for `N = 2` the right-handed trefoil, the
closure of `σ₀³`, has `J 2 = q + q³ - q⁴`, and the left-handed trefoil, the closure of `σ₀⁻³`,
has `J 2 = q⁻¹ + q⁻³ - q⁻⁴`.

See more: habiro-unified-wrt p.26
See more: habiro-unified-wrt p.25
See more: gukov-a-polynomial p.47
Convention: the colour is named by its dimension `N ≥ 1`; `α² = t + t⁻¹ - 2` at `t = q ^ N`; the knot is given by a braid word; `q = T⁴`, `T` as in `ColoredJones.normalized`, is the variable of the Jones polynomial: the right-handed trefoil `σ₀³` has `q + q³ - q⁴` for `N = 2`. -/
def IsIntegralExpansion (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (F : PowerSeries (PowerSeries ℤ)) : Prop :=
  ∃ J : ℕ → LaurentPolynomial ℤ,
    (∀ N : ℕ, 1 ≤ N →
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (J N) = ColoredJones.normalized N m w) ∧
      IsFamilyExpansion J F

end MelvinMorton
