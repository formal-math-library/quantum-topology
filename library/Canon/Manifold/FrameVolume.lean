/-
The volume measure of a frame of vector fields on a manifold.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The volume measure of a frame

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`, with `E` of finite
dimension, and let `e` be a frame of vector fields on `M`, indexed by a finite type.  The frame
is orthonormal for exactly one Riemannian metric, and the Riemannian volume of that metric is a
measure on `M` which is given in every chart by an explicit density.

## Main definition

* `Manifold.frameVolume e`: the volume measure of the frame `e`.

## Implementation notes

In Mathlib the tangent space at `x` is the model vector space `E`, read through the preferred
chart at `x`.  A tangent vector `v` at `x` has, in the chart at `x₀`, the coordinates
`tangentCoordChange I x x₀ x v`.
-/

open scoped Manifold ContDiff
open MeasureTheory Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  {ι : Type*} [Fintype ι]

/-- The volume of the family of vector fields `e`, computed in the preferred chart at `x₀` and
carried to `M`.  On the image of the chart in the model space `E`, take the measure whose density
with respect to Lebesgue measure is, at the coordinates `y` of a point `x`, the inverse of the
Lebesgue volume of the parallelepiped spanned by the vectors `e i x` read in the chart; this is
`1 / |det|` for the determinant of these vectors in any basis of Lebesgue volume one.  The result
is pushed forward to `M` by the inverse of the chart, and gives measure zero to the complement of
the domain of the chart. -/
def chartVolume [BorelSpace M] (e : ι → (x : M) → TangentSpace I x) (x₀ : M) : Measure M :=
  Measure.map (extChartAt I x₀).symm
    ((((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target).withDensity fun y =>
      ((finBasis ℝ E).addHaar (parallelepiped fun i =>
        tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
          (e i ((extChartAt I x₀).symm y))))⁻¹)

/-- The volume measure on `M` of a frame `e` of vector fields: the Riemannian volume measure of
the metric for which the frame is orthonormal.  In the domain of every chart it is the measure
`Manifold.chartVolume`, whose density with respect to Lebesgue measure in the chart is the
inverse of the volume of the parallelepiped spanned by the frame; these measures agree where two
charts overlap, and `frameVolume e` is their supremum over all charts, the least measure which is
at least each of them.

See more: standard textbooks
Convention: the volume density dual to the frame, |θ¹ ∧ … ∧ θⁿ| for its coframe θ; no other metric is in question; it is the supremum of the chart measures, which agree on overlaps for a frame; for any finite family the density is the inverse volume of the parallelepiped spanned by the e i x, infinite where they do not span. -/
def frameVolume [BorelSpace M] (e : ι → (x : M) → TangentSpace I x) : Measure M :=
  ⨆ x₀ : M, chartVolume e x₀

end Manifold
