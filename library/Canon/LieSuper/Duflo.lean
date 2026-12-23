/-
The Duflo function and the Duflo–Kirillov map of a Lie superalgebra.
-/
import Canon.LieSuper.SymmetricAlgebra
import Canon.LieSuper.Supertrace
import Canon.NumberTheory.ModifiedBernoulli

/-!
# The Duflo–Kirillov map

Let `g` be a finite-dimensional Lie superalgebra over a field `k` of characteristic zero.

A formal power series on `g` is a linear functional on the symmetric algebra `S(g)`: the series
`f = ∑ₙ fₙ`, with `fₙ` homogeneous of degree `n`, pairs with `xⁿ` to `n! fₙ(x)`, the `n`-th
derivative of `t ↦ f (t x)` at `t = 0`.  Products of power series become convolutions of
functionals.  A functional `F` acts on `S(g)` as the differential operator with constant
coefficients `∂_F = (F ⊗ id) ∘ Δ`; for a linear form on `g` this is the derivation of `S(g)`
extending it.

The Duflo function is `j(x) = det (sinh (ad x / 2) / (ad x / 2))`, with the superdeterminant in
the super case.  Its square root is the power series
`j^(1/2) (x) = exp (∑ₙ bₙ str ((ad x)ⁿ))`, where `str` is the supertrace and
`∑ₙ bₙ tⁿ = (1/2) log (sinh (t/2) / (t/2))` defines the modified Bernoulli numbers.  The
Duflo–Kirillov map is the composite `χ ∘ ∂_{j^(1/2)} : S(g) → U(g)` of the differential operator
of `j^(1/2)` and the symmetrization map.  Some authors give this name to the operator
`∂_{j^(1/2)} : S(g) → S(g)` itself; it is `LieSuper.dufloOperator`.

## Main definitions

* `LieSuper.diffOp g F`: the differential operator `∂_F` on `S(g)` of a functional `F`.
* `LieSuper.dufloSqrt g`: the power series `j^(1/2)`, as a functional on `S(g)`.
* `LieSuper.dufloKirillov g`: the Duflo–Kirillov map.
-/

namespace LieSuper

section DiffOp

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]

/-- The **differential operator** `∂_F : S(g) → S(g)` with constant coefficients attached to a
linear functional `F` on the symmetric algebra `S(g)`, that is, to a formal power series on `g`:
`∂_F u = ∑ F(u') u''` for `Δ u = ∑ u' ⊗ u''`.  For a linear form `ξ` on `g`, read as a functional
that vanishes off degree one, `∂_ξ` is the derivation of `S(g)` with `∂_ξ x = ξ x` for `x ∈ g`:
`∂_ξ (x y) = ξ(x) y + (-1)^(|x| |y|) ξ(y) x` for homogeneous `x`, `y ∈ g`.  When an invariant
form identifies `g` with its dual, this is the operator of an element of the completed `S(g)`.

See more: cdm-vassiliev-book p.469
See more: bar-natan-le-thurston-wheels p.2
Convention: a power series on `g` is given as the functional on `S(g)` that pairs it with polynomials on the dual, so no form is needed to let it act; the functional is paired with the first tensor factor of the coproduct, which matters only for odd functionals. -/
noncomputable def diffOp (g : LieSuperalgebraB R L) (F : SuperSymmetricAlgebra g →ₗ[R] R) :
    SuperSymmetricAlgebra g →ₗ[R] SuperSymmetricAlgebra g :=
  UniversalEnveloping.convolve (LieSuperalgebraB.abelian g.part g.isCompl)
    (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ F) LinearMap.id

end DiffOp

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- The polynomial map `x ↦ (ad x)ⁿ` from `g` to the endomorphisms of `g`, as a linear map on
`S(g)`: the `n`-fold convolution power of `S(g) → g → End g`, which sends `xⁿ` to `n! (ad x)ⁿ`
and vanishes on the components of degree other than `n`. -/
noncomputable def adPow [CharZero k] (g : LieSuperalgebraB k L) (n : ℕ) :
    SuperSymmetricAlgebra g →ₗ[k] Module.End k L :=
  UniversalEnveloping.convPow (LieSuperalgebraB.abelian g.part g.isCompl)
    (g.bracket ∘ₗ SuperSymmetricAlgebra.linearPart g) n

/-- The logarithm of the square root of the Duflo function, the power series
`x ↦ ∑ₙ bₙ str ((ad x)ⁿ)` on `g` with the modified Bernoulli numbers `bₙ`, as a functional on
`S(g)`. -/
noncomputable def dufloLog [CharZero k] (g : LieSuperalgebraB k L) :
    SuperSymmetricAlgebra g →ₗ[k] k :=
  SuperSymmetricAlgebra.byDegree g fun n : ℕ =>
    (modifiedBernoulli n : k) • (g.supertrace ∘ₗ adPow g n)

/-- The **square root of the Duflo function** of a finite-dimensional Lie superalgebra `g` over a
field of characteristic zero: the formal power series
`j^(1/2) (x) = det (sinh (ad x / 2) / (ad x / 2))^(1/2)` on `g`, given as a linear functional on
`S(g)`.  It is the exponential, for the product of power series, of
`F : x ↦ ∑ₙ bₙ str ((ad x)ⁿ) = (1/2) str (log (sinh (ad x / 2) / (ad x / 2)))`.  As `F` has no
constant term, only the terms `F ^ m / m!` with `m ≤ n` of the exponential series contribute to
the component of degree `n`.

See more: bar-natan-le-thurston-wheels p.2
See more: cdm-vassiliev-book p.469
Convention: the determinant of a power series of operators with constant term one is the exponential of the trace of its logarithm; in the super case determinant and trace are the superdeterminant and the supertrace. -/
noncomputable def dufloSqrt [CharZero k] [FiniteDimensional k L] (g : LieSuperalgebraB k L) :
    SuperSymmetricAlgebra g →ₗ[k] k :=
  SuperSymmetricAlgebra.byDegree g fun n : ℕ =>
    ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ •
      UniversalEnveloping.convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) m

/-- The **Duflo–Kirillov map** `χ ∘ ∂_{j^(1/2)} : S(g) → U(g)` of a finite-dimensional Lie
superalgebra `g` over a field of characteristic zero: the differential operator on `S(g)` of the
square root of the Duflo function, followed by the symmetrization map.

See more: bar-natan-le-thurston-wheels p.2
See more: bar-natan-le-thurston-wheels p.23
Convention: sources differ on the name; here, as at the second cited page, it means the composite with values in `U(g)`, while other authors give it to the operator `∂_{j^(1/2)} : S(g) → S(g)` alone, which is `LieSuper.dufloOperator g`; the map here is that operator followed by the symmetrization map. -/
noncomputable def dufloKirillov [CharZero k] [FiniteDimensional k L] (g : LieSuperalgebraB k L) :
    SuperSymmetricAlgebra g →ₗ[k] UniversalEnveloping g :=
  symmetrization g ∘ₗ diffOp g (dufloSqrt g)

end LieSuper
