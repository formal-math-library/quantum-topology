import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.PowerSeries.Basic

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- A power series `f = ∑ aₙ Xⁿ` over a commutative ring `A` has *bounded denominators* when there
is one integer `N ≥ 1` such that `N · aₙ` is an algebraic integer (integral over `ℤ`) for every
`n`. Applied to a `q`-expansion (Mathlib's `qExpansion h f`, or CDT's `q = e^{πiτ}` through width
`2N`) this is the bounded-denominators property of a modular form with algebraic coefficients;
its negation is ⸢unbounded denominators⸣. The integer `N` is chosen before `n` and must be
positive; over a field of characteristic zero the property forces every coefficient to be
algebraic, so no separate algebraicity hypothesis is carried.
See more: Calegari–Dimitrov–Tang, *The unbounded denominators conjecture*, J. Amer. Math.
Catalogue: nt-def-bounded-denominators-of-a-q-expansion. -/
def HasBoundedDenominators (f : PowerSeries A) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, IsIntegral ℤ ((N : A) * coeff n f)

end PowerSeries
