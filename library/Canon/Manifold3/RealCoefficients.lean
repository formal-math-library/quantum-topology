/-
First cohomology and homology with real coefficients, through the fundamental group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.RCLike.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Real first cohomology and real first homology

For a path-connected space `X` with base point `x₀` one has `H¹(X; A) = Hom(π₁(X, x₀), A)` for
every abelian group `A`, and `H₁(X; ℤ)` is the abelianisation of `π₁(X, x₀)`, so that
`H₁(X; ℝ) = ℝ ⊗ π₁(X, x₀)ᵃᵇ`.

## Main definitions

* `Manifold3.RealFirstCohomology X x₀`: the space `H¹(X; ℝ) = Hom(π₁(X, x₀), ℝ)`.
* `Manifold3.RealFirstHomology X x₀`: the space `H₁(X; ℝ) = ℝ ⊗ H₁(X; ℤ)`.
-/

open scoped TensorProduct

namespace Manifold3

universe u

/-- The **first real cohomology** `H¹(X; ℝ)` of a path-connected space `X` with base point `x₀`:
the real vector space of homomorphisms from `π₁(X, x₀)` to the additive group `ℝ`.

See more: kitayama-survey-thurston-norm p.5
Convention: `H¹(X; ℝ)` is read as `Hom(π₁(X, x₀), ℝ)`, as integral classes are read as `Hom(π₁(X, x₀), ℤ)`; this is first cohomology when `X` is path connected, the source's manifolds being connected. -/
abbrev RealFirstCohomology (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  Additive (FundamentalGroup X x₀) →+ ℝ

/-- The **first real homology** `H₁(X; ℝ)` of a path-connected space `X` with base point `x₀`:
`ℝ` tensored over `ℤ` with `H₁(X; ℤ)`, which is the abelianisation of `π₁(X, x₀)`.

See more: kitayama-survey-thurston-norm p.6
Convention: `H₁(X; ℤ)` is read as the abelianised fundamental group, which it is for path-connected `X` by the Hurewicz theorem, and `H₁(X; ℝ)` as its tensor product with `ℝ`. -/
abbrev RealFirstHomology (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  ℝ ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x₀))

end Manifold3
