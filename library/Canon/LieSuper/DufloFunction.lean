/-
The Duflo function of a Lie superalgebra.
-/
import Canon.LieSuper.Duflo

/-!
# The power series `j`

For a finite-dimensional Lie algebra `g` over a field of characteristic zero, the Duflo function
is the formal power series `j (x) = det (sinh (ad x / 2) / (ad x / 2))` on `g`, with constant
term one. A formal power series on `g` is a linear functional on the symmetric algebra `S(g)`,
and the product of power series is the convolution of functionals.

## Main definitions

* `LieSuper.dufloFunction g`: the power series `j`, as a functional on `S(g)`.
-/

namespace LieSuper

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- The **Duflo function** `j (x) = det (sinh (ad x / 2) / (ad x / 2))` of a finite-dimensional
Lie algebra `g` over a field of characteristic zero, or of a Lie superalgebra, with the
superdeterminant: the formal power series on `g` obtained by putting the operator `ad x`,
`y ↦ [x, y]`, for the variable of `sinh (t / 2) / (t / 2) = ∑ₙ t²ⁿ / (2²ⁿ (2 n + 1)!)` and taking
the determinant. Its constant term is one. It is given as the linear functional on the symmetric
algebra `S(g)` that pairs the series with polynomials, the component `jₙ` of degree `n` pairing
with `xⁿ` to `n! jₙ (x)`.

See more: cdm-vassiliev-book p.469
See more: cdm-vassiliev-book p.470
Convention: the determinant of a power series of operators with constant term one is the exponential of the trace of its logarithm, so `j = exp (2 ∑ₙ bₙ str ((ad x)ⁿ))` with `∑ₙ bₙ tⁿ = (1/2) log (sinh (t/2) / (t/2))`; this is the square, for the product of power series, of `LieSuper.dufloSqrt g = exp (∑ₙ bₙ str ((ad x)ⁿ))`, and it is defined so. No invariant form is used. -/
noncomputable def dufloFunction [CharZero k] [FiniteDimensional k L] (g : LieSuperalgebraB k L) :
    SuperSymmetricAlgebra g →ₗ[k] k :=
  UniversalEnveloping.convolve (LieSuperalgebraB.abelian g.part g.isCompl) (dufloSqrt g)
    (dufloSqrt g)

end LieSuper
