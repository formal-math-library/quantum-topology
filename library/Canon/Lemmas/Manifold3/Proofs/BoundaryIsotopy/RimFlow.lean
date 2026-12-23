/-
Flows across a surface in a 3-manifold and across the boundary of the 3-manifold.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts

/-!
# Flows across a surface and across the boundary

A 3-manifold with boundary is pushed into its interior, so that a flow can cross its boundary. Near
a surface that bounds a region, such a flow gives the smooth lines that lead from the surface into
the region, and near the boundary those that lead from the boundary into the region.

## Main definitions

* `Manifold3.IsRimFlow`
-/

open Function Set
open scoped Manifold ContDiff

namespace Manifold3

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The boundary of a 3-manifold is a surface, with the restricted charts. -/
noncomputable local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.boundaryChartedSpace 3 M

/-- A flow across a surface and across the boundary. The 3-manifold `M` is pushed into its interior
by `e`; the lines of the flow `φ` enter `e (M)` through its boundary, and leave the region `R`
through the surface `i`. -/
structure IsRimFlow (i : S → M) (R : Set M) (e : M → M) (φ : ℝ → M → M) (ε : ℝ) : Prop where
  pos : 0 < ε
  contMDiff_push : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e
  injective_push : Injective e
  injective_mfderiv_push : ∀ p, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) e p)
  isInteriorPoint_push : ∀ p, (𝓡∂ 3).IsInteriorPoint (e p)
  contMDiff_flow : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun q : ℝ × M => φ q.1 q.2
  flow_zero : ∀ p, φ 0 p = p
  flow_add : ∀ s t p, φ (s + t) p = φ s (φ t p)
  /-- The lines through the boundary enter. -/
  flow_boundary : ∀ p ∈ (𝓡∂ 3).boundary M, ∀ s ∈ Ioo 0 ε,
    ∃ q, (𝓡∂ 3).IsInteriorPoint q ∧ e q = φ s (e p)
  flow_neg_boundary : ∀ p ∈ (𝓡∂ 3).boundary M, ∀ s ∈ Ioo 0 ε, φ (-s) (e p) ∉ range e
  /-- The lines through the surface leave the region. -/
  flow_surface : ∀ x, ∀ s ∈ Ioo 0 ε, φ s (e (i x)) ∉ e '' R
  flow_neg_surface : ∀ x, ∀ s ∈ Ioo 0 ε, φ (-s) (e (i x)) ∈ range e →
    φ (-s) (e (i x)) ∈ e '' (R \ range i)
  injective_mfderiv_surface : ∀ q : ℝ × S, Injective
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) (fun q : ℝ × S => φ q.1 (e (i q.2))) q)
  injective_mfderiv_boundary : ∀ q : ℝ × (𝓡∂ 3).boundary M, Injective
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (fun q : ℝ × (𝓡∂ 3).boundary M => φ q.1 (e q.2)) q)

end Manifold3
