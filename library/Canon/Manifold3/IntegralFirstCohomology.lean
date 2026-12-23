/-
Integral first cohomology through the fundamental group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Integral first cohomology

For a path-connected space `X` with base point `x₀` one has `H¹(X; ℤ) = Hom(π₁(X, x₀), ℤ)`.

## Main definitions

* `Manifold3.IntegralFirstCohomology X x₀`: the group `H¹(X; ℤ) = Hom(π₁(X, x₀), ℤ)`.
-/

namespace Manifold3

universe u

/-- The **first integral cohomology** `H¹(X; ℤ)` of a path-connected space `X` with base point
`x₀`: the abelian group of homomorphisms from `π₁(X, x₀)` to `ℤ`, added pointwise.

See more: kitayama-survey-thurston-norm p.5
Convention: `H¹(X; ℤ)` is read as `Hom(π₁(X, x₀), ℤ)`, which it is when `X` is path connected, the source's manifolds being connected; the target is `Multiplicative ℤ`, so the sum of `φ` and `ψ` is written `φ * ψ` and `n φ` is `φ ^ n`. -/
abbrev IntegralFirstCohomology (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  FundamentalGroup X x₀ →* Multiplicative ℤ

end Manifold3
