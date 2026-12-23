import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist

/-!
# The colour coefficients of a Whitehead double

With `a = A²` and `{n} = a^n - a^(-n)`, the coloured Jones polynomials `J'_N` of an untwisted
Whitehead double, normalised to `1` on the unknot, are given by
`{N} J'_N = ∑ c < N, colourCoeff N c * {1} J_(2c+1)`, where `J` are the framing-zero coloured Jones
polynomials of the companion. The coefficients do not depend on the companion.

## Main definitions

* `Canon.WhiteheadDouble.colourCoeff`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.WhiteheadDouble

/-- The variable `a = A²` as a unit. -/
def squareUnit : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 2).unit

theorem val_squareUnit : (squareUnit : ℤ[T;T⁻¹]) = T 2 := rfl

/-- The coefficient `a^(c(c+1)/2 - N c - (N-1)) ∑ i, a^(-2 N i) [c+i, i] {N-1-i}_c` of the
companion in colour `2c + 1`, for the double with the clasp of positive crossings in colour `N`. -/
def colourCoeff (N c : ℕ) : ℤ[T;T⁻¹] :=
  T ((c : ℤ) * ((c : ℤ) + 1) - 2 * (N : ℤ) * c - 2 * ((N : ℤ) - 1)) *
    ∑ i ∈ range (N - c), T (-(4 * (N : ℤ) * i)) *
      qBinom squareUnit (c + i) i * qBraceProd squareUnit ((N - 1 - i : ℕ) : ℤ) c

end Canon.WhiteheadDouble

end
