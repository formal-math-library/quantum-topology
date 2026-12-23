/-
The cap product of an integral cohomology class with a relative homology class.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.RelChainClass

/-!
# The relative cap product

For a subspace `A` of a space `X` the cap product `H^q(X) × H_{p+q}(X, A) → H_p(X, A)` with integer
coefficients sends the classes of a cocycle `α` and of a chain `μ` with boundary in `A` to the class
of the chain `α ∩ μ`, whose boundary lies in `A` as well.

## Main definition

* `ComparisonTheorems.ThurstonNorm.IsRelativeCapProduct γ w y`: the class `y` is the cap product `γ ∩ w`.
-/

open AlgebraicTopology Set

universe u

namespace ComparisonTheorems.ThurstonNorm

/-- The relative homology class `y ∈ H_p(X, A; ℤ)` is the **cap product** `γ ∩ w` of the cohomology
class `γ ∈ H^q(X; ℤ)` with the relative homology class `w ∈ H_{p+q}(X, A; ℤ)`: it is the class of
the cap product `α ∩ μ` of a cocycle `α` representing `γ` and a chain `μ` of `X` with boundary in
`A` representing `w`, where a simplex goes to its front `p`-face weighted by the value of `α` on its
back `q`-face.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.83.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.5
Convention: integer coefficients, and the case of an absolute cohomology class; a relation, satisfied by exactly one class y for given γ and w; cochains evaluate on back faces. -/
def IsRelativeCapProduct {X : Type u} [TopologicalSpace X] {A : Set X} {p q : ℕ}
    (γ : singularCohomologyB ℤ X ℤ q)
    (w : relativeHomology ℤ (univ : Set X) A (subset_univ A) (p + q))
    (y : relativeHomology ℤ (univ : Set X) A (subset_univ A) p) : Prop :=
  ∃ (α : singularCocyclesB ℤ X ℤ q) (μ : singularChain X (p + q)),
    Submodule.Quotient.mk α = γ ∧
    singularChainBoundary X (p + q) μ ∈ singularChainsIn X A (p + q - 1) ∧
    relChainClass A (p + q) μ = w ∧
    relChainClass A p (capChain p q (p + q) (α : singularCochain X ℤ q) μ) = y

end ComparisonTheorems.ThurstonNorm
