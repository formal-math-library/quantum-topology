/-
The boundary read in charts, without the lemmas on submanifolds.
-/
import Canon.TopManifold.Boundary
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Boundary points and charts

Copies of four lemmas of Canon.Lemmas.TopManifold.Boundary, for files that must not import
Canon.TopManifold.Basic.
-/

open Set Metric
open scoped Manifold

namespace TopManifold.Charts

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- **A point cannot admit charts of both types**: a point in the domain of a chart with values
in `ℝⁿ` is not a boundary point. -/
theorem notMem_boundary_of_mem_source (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    {x : X} (hx : x ∈ Ψ.source) : x ∉ boundary n X := by
  rintro ⟨Φ, hΦ, h0⟩
  exact Brouwer.halfSpace_coord_ne_zero_of_mem_source Ψ Φ hx hΦ h0

/-- In the domain of a chart with values in the closed half-space, the boundary points are the
points that this chart sends to the bounding hyperplane. -/
theorem mem_boundary_iff_of_mem_source (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {x : X} (hx : x ∈ Φ.source) : x ∈ boundary n X ↔ (Φ x).1 0 = 0 :=
  ⟨fun ⟨Ψ, hΨ, h0⟩ => (Brouwer.halfSpace_coord_eq_zero_iff Ψ Φ hΨ hx).mp h0, fun h => ⟨Φ, hx, h⟩⟩

/-- For a manifold with boundary in Mathlib's sense, charted over the closed half-space, the
boundary is Mathlib's. -/
theorem boundary_eq_modelBoundary [ChartedSpace (EuclideanHalfSpace n) X] :
    boundary n X = (𝓡∂ n).boundary X := by
  ext x
  rw [mem_boundary_iff_of_mem_source (chartAt (EuclideanHalfSpace n) x) (mem_chart_source _ x)]
  exact (Brouwer.isBoundaryPoint_halfSpace_iff _ (mem_chart_source _ x)).symm

/-- The boundary of the unit interval consists of its two end points. -/
theorem boundary_unitInterval : boundary 1 unitInterval = {0, 1} := by
  rw [boundary_eq_modelBoundary, boundary_Icc]
  rfl

end TopManifold.Charts
