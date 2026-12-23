/-
The self-intersection number of an immersed surface in an oriented 4-manifold.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Self-intersection numbers of surfaces

Let `g : A → N` be an immersion of an oriented surface in an oriented 4-manifold whose only
singularities are transverse double points.  A double point has a sign, and, the surface being
even-dimensional, the sign does not depend on which of the two sheets is taken first.  The
self-intersection number of `g` is the sum of these signs, one for each double point.

## Main definitions

* `Manifold.selfIntersectionNumber oA oN g`: the signed number of double points of `g`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

open scoped Classical in
/-- The self-intersection number `μ(g)` of an immersed oriented surface `g : A → N` in an oriented
4-manifold: the sum over the double points of their signs.  It is written as half the sum, over
all ordered pairs of distinct points of `A`, of the sign of the pair for `g` and `g`; in these
dimensions the two orders of a double point have one sign, so the sum is twice `μ(g)`.

See more: cot-knot-concordance-whitney p.50
Convention: the case `N = π₁(X)` of the source, so `μ` is an integer, with no correction by the normal Euler number; meant for a surface in a 4-manifold with finitely many transverse double points; pairs whose differentials give no basis count 0, and infinitely many nonzero signs give 0. -/
def selfIntersectionNumber (oA : Orientation IA A) (oN : Orientation IN N) (g : A → N) : ℤ :=
  (∑ᶠ p : A × A, if p.1 = p.2 then 0 else intersectionSign oA oA oN g g p.1 p.2) / 2

end Manifold
