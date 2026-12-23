/-
Oriented cobordisms between closed oriented manifolds.
-/
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Sum
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Oriented cobordisms

An oriented cobordism from a closed oriented manifold `M` to a closed oriented manifold `M'` of
the same dimension is a compact oriented manifold `X` with boundary, of one dimension more,
together with an identification of its boundary with the disjoint union of `M` and `M'` that
reverses orientation over `M` and preserves it over `M'`.

## Main definition

* `Manifold.IsOrientedCobordism oM oM' oX j`: the compact manifold `X` with the orientation `oX`
  and the map `j : M ⊕ M' → X` onto its boundary form an oriented cobordism from `M` with the
  orientation `oM` to `M'` with the orientation `oM'`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M']
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X]

/-- The pair `(X, j)` is an **oriented cobordism** from `M`, the incoming end, to `M'`, the
outgoing end.  Here `M` and `M'` are smooth manifolds without boundary of dimension `n` with the
orientations `oM` and `oM'`, the space `X` is a compact Hausdorff smooth manifold with boundary
of dimension `n + 1` with the orientation `oX`, and `j : M ⊕ M' → X` is the inverse of the
diffeomorphism `φ` of the boundary of `X` onto the disjoint union of `M` and `M'`:

* `j` is smooth;
* by `j`, the disjoint union of `M` with the reversed orientation `-oM` and of `M'` with the
  orientation `oM'` is the oriented boundary of `X` with the orientation `oX`
  (`Manifold.Orientation.IsBoundary`): the map `j` is an embedding onto the boundary of `X` with
  injective differentials, and it carries the orientation of the disjoint union to the boundary
  orientation of `oX`.

So `φ` reverses orientation over `M` and preserves it over `M'`.

See more: kronheimer-mrowka-unknot-detector p.48
See more: moore-segal-dbranes-ktheory-2d-tft p.6
Convention: the diffeomorphism `φ` of the boundary of `X` onto `M + M'` is given by its inverse `j`, a smooth embedding of the disjoint union onto the boundary, which is a set in Mathlib; the boundary orientation is outward normal first; compactness of `M` and `M'` is not assumed: it follows. -/
def IsOrientedCobordism [T2Space X] [CompactSpace X] (oM : Orientation (𝓡 n) M)
    (oM' : Orientation (𝓡 n) M') (oX : Orientation (𝓡∂ (n + 1)) X) (j : M ⊕ M' → X) : Prop :=
  ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j ∧ ((-oM).sum oM').IsBoundary j oX

end Manifold
