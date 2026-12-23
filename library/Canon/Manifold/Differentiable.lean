/-
Differentiable manifolds: manifolds whose coordinate changes are local diffeomorphisms of class
`C^r`.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Differentiable manifolds

Following Thurston, a kind of manifold is given by a pseudogroup of gluing maps, and a manifold
of that kind is a space with charts whose coordinate changes lie in the pseudogroup.  For the
pseudogroup of local diffeomorphisms of class `C^r` this gives the `C^r`-manifolds, called
differentiable manifolds when `r ≥ 1`.

## Main definition

* `IsDifferentiableManifold r E M`: the space `M`, with charts in the real normed space `E`, is a
  `C^r`-manifold.
-/

open scoped Manifold ContDiff

/-- A space `M` with charts in a real normed space `E` is a `C^r`-manifold when the coordinate
change between any two charts of its atlas belongs to the pseudogroup of local `C^r`
diffeomorphisms of `E`: the homeomorphisms between open subsets of `E` that are of class `C^r`
and have an inverse of class `C^r`.  For `r ≥ 1` such a space is also called a differentiable
manifold.

See more: thurston-gt3m-notes p.37
See more: thurston-gt3m-notes p.37
Convention: the charts take values in any real normed space `E`, the source's `ℝⁿ` being `EuclideanSpace ℝ (Fin n)`; the degree `r` may be any element of `ℕ∞ω`, so beside the source's `1 ≤ r ≤ ∞` it may be `0` (no condition) or `ω` (analytic); the Hausdorff property and second countability are not part of the definition. -/
def IsDifferentiableManifold (r : WithTop ℕ∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  HasGroupoid M (contDiffGroupoid r 𝓘(ℝ, E))
