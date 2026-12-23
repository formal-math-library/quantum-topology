/-
The Duflo–Kirillov map as an operator on the symmetric algebra of a Lie superalgebra.
-/
import Canon.LieSuper.Duflo

/-!
# The Duflo–Kirillov map on the symmetric algebra

For a finite-dimensional Lie superalgebra `g` over a field of characteristic zero, the square
root `j^(1/2)` of the Duflo function is a formal power series on `g` with constant term one. It
acts on the symmetric algebra `S(g)` as a differential operator of infinite order with constant
coefficients, and this operator `S(g) → S(g)` is the Duflo–Kirillov map.

## Main definitions

* `LieSuper.dufloOperator g`: the operator `∂_{j^(1/2)}` on `S(g)`.
-/

namespace LieSuper

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- The **Duflo–Kirillov map** `j^(1/2) : S(g) → S(g)` of a finite-dimensional Lie superalgebra
`g` over a field of characteristic zero: the differential operator of infinite order on the
symmetric algebra `S(g)` (supersymmetric when `g` has odd elements) whose symbol is the power
series `j^(1/2) (x) = det (sinh (ad x / 2) / (ad x / 2))^(1/2) = exp (∑ₙ b₂ₙ str ((ad x)²ⁿ))`, the
square root with constant term one of the Duflo function, where `str` is the supertrace (the
trace for a Lie algebra) and `∑ₙ b₂ₙ z²ⁿ = (1/2) log (sinh (z/2) / (z/2))`. The homogeneous
component of degree `n` of the series lowers the degree in `S(g)` by `n`, so on each element only
finitely many components act.

See more: cdm-vassiliev-book p.469
See more: cdm-vassiliev-book p.470
See more: bar-natan-le-thurston-wheels p.2
Convention: the power series is the functional `LieSuper.dufloSqrt g` on `S(g)` and acts through the coproduct, as `LieSuper.diffOp` says, so no invariant form enters and `g` need not be metrized; composing with the symmetrization map gives `LieSuper.dufloKirillov g : S(g) → U(g)`. -/
noncomputable def dufloOperator [CharZero k] [FiniteDimensional k L] (g : LieSuperalgebraB k L) :
    SuperSymmetricAlgebra g →ₗ[k] SuperSymmetricAlgebra g :=
  diffOp g (dufloSqrt g)

end LieSuper
