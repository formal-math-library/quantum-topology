/-
The local sign of a map into an oriented manifold.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Topology.OrientationPreserving

/-!
# The local sign of a map into an oriented manifold

A continuous map from `ℝⁿ` into an oriented `n`-manifold that is a local homeomorphism near a
point has a sign there: whether it carries the standard orientation to that of the manifold. For
maps without derivatives it is read from the local degree in a chart, against a linear map.

## Main definitions

* `Manifold.Orientation.HasLocalSign o f y s`: the map `f` has the sign `s` at `y`.
-/

noncomputable section

open scoped Manifold
open Module

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The map `f` of `ℝⁿ` into the oriented `n`-manifold `M` has the local sign `s` at `y`, for the
standard orientation of `ℝⁿ` and the orientation `o` of `M`: read in the preferred chart at `f y`
it has, relative to some linear automorphism `A` of `ℝⁿ`, local degree one at `y`, and `A` carries
the standard orientation to `s` times the orientation of `M` at `f y`. Where `f` is continuous
this says that it has local degree `s = ±1`: `s = 1` where it preserves orientation and `s = -1`
where it reverses it, the sign of the Jacobian where `f` is differentiable. No map has two signs
at a point, and a map continuous at `y` with a sign there is continuous near `y`.

See more: standard textbooks
Convention: generalised to any map `f`, read in the chart at `f y`, so chart values outside the domain enter unless `f` is continuous at `y`; then it is the local degree of a map of oriented `n`-manifolds from `ℝⁿ` with its standard orientation, only where that is `±1`, with no derivative or triangulation. -/
def Orientation.HasLocalSign (o : Orientation I M) (f : EuclideanSpace ℝ (Fin n) → M)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℤ) : Prop :=
  ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
    (s = 1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Orientation.euclidean n).toFun y) = o.toFun (f y) ∨
      s = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Orientation.euclidean n).toFun y) = -o.toFun (f y)) ∧
    IsOrientationPreservingAt (fun z => A.symm (extChartAt I (f y) (f z))) y

end Manifold

end
