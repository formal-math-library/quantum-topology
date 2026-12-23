/-
Integral Poincaré duality on open subsets of an oriented manifold: the statement.
-/
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.RelativeCohomology.CapCycle

/-!
# Duality between cycles and cocycles with compact support

Let `M` be an oriented manifold of dimension `n` and `W` an open subset.  An integral cocycle of `M`
with compact support in `W` is dual to the cycles of `W` that are homologous in `W` to its cap
product with a fundamental chain of the support.  Duality holds on `W` when every cycle of `W` is
dual to such a cocycle and the cocycles that are dual to zero are coboundaries with compact support.

## Main definitions

* `MixedLemmas.Duality.boundariesIn W p`: the boundaries of the chains carried by `W`.
* `MixedLemmas.Duality.IsDual O W p q α z`: the cocycle `α` is dual to the cycle `z` in `W`.
* `MixedLemmas.Duality.IsCompactCoboundary W α`: `α` is a coboundary with compact support in `W`.
* `MixedLemmas.Duality.HasDuality O W`: integral duality on `W`.
-/

open AlgebraicTopology Set

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-- The boundaries of degree `p` of the chains carried by `W`. -/
def boundariesIn (W : Set M) (p : ℕ) : Submodule ℤ (singularChain M p) :=
  (singularChainsIn M W (p + 1)).map (singularChainBoundary M (p + 1))

/-- The cocycle `α` with compact support in `W` is **dual** in `W` to the chain `z`: the cap product
of `α` with a fundamental chain of its support, carried by `W`, is homologous to `z` in `W`. -/
def IsDual (O : singularChain M n → M → Prop) (W : Set M) (p q : ℕ) (α : singularCochain M ℤ q)
    (z : singularChain M p) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ W ∧ α ∈ relativeCocycles ℤ M ℤ Kᶜ q ∧
    ∃ μ ∈ singularChainsIn M W n, IsOrientedFundamentalChain O K μ ∧
      capChain p q n α μ - z ∈ boundariesIn W p

/-- The cochain `α` is a **coboundary with compact support** in `W`. -/
def IsCompactCoboundary {q : ℕ} (W : Set M) (α : singularCochain M ℤ q) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ W ∧ α ∈ relativeCoboundaries ℤ M ℤ Kᶜ q

/-- **Integral duality** on the subset `W` of an oriented manifold of dimension `n`. -/
structure HasDuality (O : singularChain M n → M → Prop) (W : Set M) : Prop where
  /-- Every cycle carried by `W` has a dual cocycle. -/
  exists_isDual : ∀ {p q : ℕ}, p + q = n → ∀ z ∈ singularChainsIn M W p,
    singularChainBoundary M p z = 0 → ∃ α, IsDual O W p q α z
  /-- A cocycle dual to zero is a coboundary with compact support. -/
  isCompactCoboundary : ∀ {p q : ℕ}, p + q = n → ∀ {α : singularCochain M ℤ q},
    IsDual O W p q α 0 → IsCompactCoboundary W α
  /-- Above the dimension every cocycle with compact support is such a coboundary. -/
  isCompactCoboundary_of_lt : ∀ {q : ℕ}, n < q → ∀ {K : Set M} {α : singularCochain M ℤ q},
    IsCompact K → K ⊆ W → α ∈ relativeCocycles ℤ M ℤ Kᶜ q → IsCompactCoboundary W α

end MixedLemmas.Duality
