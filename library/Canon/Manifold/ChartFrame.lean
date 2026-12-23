/-
Coordinate frames of the charts of a manifold, and their signs for an orientation.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Manifold.Orientation

/-!
# Coordinate frames of charts

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`, with `E` of finite
dimension `n`; boundary and corners are allowed.  This file holds what is needed to write a
differential form of top degree in the charts of `M`, for its integral (`Manifold.integral`).

## Main definitions

* `Manifold.chartFrame I c x`: the frame at `x` of the coordinate vector fields of the preferred
  chart at `c`.
* `Manifold.frameSign o v`: the sign `±1` of a frame `v` for an orientation `o` of a vector space.
* `Manifold.chartPartition I M`: a smooth partition of unity subordinate to the domains of the
  preferred charts.
* `Manifold.ContinuousInCharts I α`: the differential form `α` has continuous coefficients in
  every preferred chart.

## Implementation notes

In Mathlib the tangent space at `x` is the model vector space `E`, read through the preferred
chart at `x`.  The frame of coordinate vector fields of the preferred chart at `c` is therefore
the image of a basis of `E` under the derivative of the change of coordinates from the chart at
`c` to the chart at `x`, which is `tangentCoordChange I c x x`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The frame of coordinate vector fields at `x` of the preferred chart at `c`: the `i`-th vector
is the tangent vector at `x` whose coordinates in the chart at `c` are those of the `i`-th vector
of the basis `Module.finBasis ℝ E` of the model space.  It is a basis of the tangent space when
`x` lies in the domain of the chart at `c`. -/
def chartFrame [FiniteDimensional ℝ E] (c x : M) : Fin (finrank ℝ E) → TangentSpace I x :=
  fun i => tangentCoordChange I c x x (finBasis ℝ E i)

/-- The sign of a family of vectors for an orientation of a real vector space: `1` if the family
is a basis which defines the given orientation, and `-1` otherwise. -/
def frameSign {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o : _root_.Orientation ℝ V ι) (v : ι → V) : ℝ :=
  open Classical in if ∃ b : Basis ι ℝ V, ⇑b = v ∧ b.orientation = o then 1 else -1

variable (M) in
/-- A smooth partition of unity on `M`, indexed by the points of `M`, in which the function of
index `c` has its support inside the domain of the preferred chart at `c`.  One exists on every
Hausdorff, `σ`-compact manifold with finite-dimensional model space. -/
def chartPartition [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    {ρ : SmoothPartitionOfUnity M I M Set.univ // ρ.IsSubordinate fun c => (chartAt H c).source} :=
  Classical.indefiniteDescription _ (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differential form `α` on `M`, given pointwise, is continuous in charts when its
coefficients in every preferred chart are continuous: for every chart and every family `v` of
vectors of the model space, the value of `α` at `x` on the tangent vectors at `x` with
coordinates `v` in that chart depends continuously on `x` in the domain of the chart. -/
def ContinuousInCharts {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) : Prop :=
  ∀ (c : M) (v : Fin k → E),
    ContinuousOn (fun x => α x (fun i => tangentCoordChange I c x x (v i))) (extChartAt I c).source

end Manifold
