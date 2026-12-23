/-
Fundamental cycles of oriented manifolds, as singular chains.
-/
import Canon.Manifold.Orientation
import Canon.AlgebraicTopology.SingularChain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Fundamental cycles

The fundamental class `[M, ∂M]` of a compact oriented manifold `M` of dimension `n` is the class
in `H_n(M, ∂M; ℤ)` whose image in the local homology group `H_n(M, M ∖ {x}; ℤ)` is, at every
interior point `x`, the generator given by the orientation.  That generator is the class of a
small affine simplex around `x` in a chart whose edge vectors form a positively oriented frame.

This file defines the singular chains that represent the fundamental class, with chains taken as
finite integer combinations of singular simplices (`AlgebraicTopology.singularChain`).  Working
with representing chains, the value of a relative cocycle on the fundamental class is the value
`Finsupp.linearCombination ℤ φ z` of the cocycle `φ` on any fundamental cycle `z`.

## Main definition

* `Manifold.IsFundamentalCycle o z`: the singular chain `z` represents the fundamental class of
  the manifold with orientation `o`.
-/

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The integral singular `n`-chain `z` of the manifold `M` is a **fundamental cycle** for the
orientation `o`: it represents the fundamental class `[M, ∂M]` in `H_n(M, ∂M; ℤ)`.  In full:

* `n` is the dimension of `M`;
* the boundary of `z` is carried by the boundary of `M`;
* at every interior point `x`, the chain `z` is homologous, relative to the complement of `x`, to
  a positively oriented affine simplex around `x`, or to minus a negatively oriented one: there
  are points `a_0, …, a_n` of the model vector space whose affine simplex lies in the target of
  the preferred chart at `x` and contains the image of `x` in its open interior, with edge
  vectors `a_1 - a_0, …, a_n - a_0` forming a basis of the tangent space at `x`, an
  `(n + 1)`-chain `w` and an `n`-chain `u` carried by the complement of `x` with
  `∂w = z - c τ - u`, where `τ` is the affine simplex read through the inverse of the chart and
  `c` is `1` if the basis of edge vectors has the orientation given by `o`, and `-1` if it has
  the opposite one (as for a point with the negative orientation).

See more: turaev-hqft-dimension-2-group-algebras p.5
See more: freed-quinn-finite-gauge-group p.40
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.173.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §68.1, Definition after Theorem 68.1, (2);
Freed, Bordism: old and new, (11.1)
Convention: chains are finite integer combinations of singular simplices; an affine simplex with vertices `a_0, …, a_n` is positively oriented when `(a_1 - a_0, …, a_n - a_0)` is a positive basis, so that the boundary of a positive interval is its end point minus its starting point. -/
def IsFundamentalCycle (o : Orientation I M) {n : ℕ} (z : singularChain M n) : Prop :=
  finrank ℝ E = n ∧
    singularChainBoundary M n z ∈ singularChainsIn M (I.boundary M) (n - 1) ∧
    ∀ x : M, I.IsInteriorPoint x →
      ∃ (a : Fin (n + 1) → E) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
        (t₀ : stdSimplex ℝ (Fin (n + 1))) (τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
        (w : singularChain M (n + 1)) (u : singularChain M n) (c : ℤ),
        (∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0) ∧
          (b.orientation = o.toFun x ∧ c = 1 ∨ b.orientation = -o.toFun x ∧ c = -1) ∧
          (∀ k, 0 < t₀.1 k) ∧ ∑ k, t₀.1 k • a k = extChartAt I x x ∧
          (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
            TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
              (extChartAt I x).symm (∑ k, t.1 k • a k)) ∧
          u ∈ singularChainsIn M {x}ᶜ n ∧
          singularChainBoundary M (n + 1) w = z - Finsupp.single τ c - u

end Manifold
