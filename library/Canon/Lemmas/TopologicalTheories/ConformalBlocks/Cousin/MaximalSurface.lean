/-
A Riemann surface with all its holomorphic charts.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The maximal atlas of a Riemann surface

The coefficients of forms are indexed by the charts of the atlas.  To use moving coordinates as
indices a Riemann surface is given all its holomorphic charts as atlas; this changes neither the
preferred charts nor the holomorphic functions.

## Main definitions

* `FarTopology.ConformalBlocks.MaximalSurface`: the surface with the maximal atlas.
* `FarTopology.ConformalBlocks.formIn`: the coefficient of a family in a chart.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The surface `X`, to carry all its holomorphic charts as atlas. -/
def MaximalSurface (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Type _ :=
  X

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

instance : TopologicalSpace (MaximalSurface X) :=
  inferInstanceAs (TopologicalSpace X)

instance [CompactSpace X] : CompactSpace (MaximalSurface X) :=
  inferInstanceAs (CompactSpace X)

variable [RiemannSurface X]

variable (X) in
/-- The charted space whose atlas consists of all holomorphic charts. -/
@[reducible] def maximalChartedSpace : ChartedSpace ℂ X where
  atlas := IsManifold.maximalAtlas 𝓘(ℂ) ω X
  chartAt y := chartAt ℂ y
  mem_chart_source y := mem_chart_source ℂ y
  chart_mem_atlas y := IsManifold.chart_mem_maximalAtlas y

instance : ChartedSpace ℂ (MaximalSurface X) :=
  maximalChartedSpace X

instance : RiemannSurface (MaximalSurface X) where
  compatible {e e'} he he' := StructureGroupoid.compatible_of_mem_maximalAtlas (M := X)
    (show e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X from he)
    (show e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X from he')
  toT2Space := inferInstanceAs (T2Space X)

/-- The maximal atlas does not change which functions are holomorphic at a point. -/
theorem mdifferentiableAt_maximalSurface_iff {g : X → ℂ} {y : X} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := MaximalSurface X) g y ↔
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y :=
  (mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (M := MaximalSurface X) g y).trans (mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (M := X) g y).symm

omit [RiemannSurface X] in
/-- The coefficient in the chart `e` of a family of coefficients indexed by an atlas, zero when
`e` is not in the atlas. -/
def formIn (θ : atlas ℂ X → ℂ → ℂ) (e : OpenPartialHomeomorph X ℂ) : ℂ → ℂ :=
  open Classical in if h : e ∈ atlas ℂ X then θ ⟨e, h⟩ else 0

omit [RiemannSurface X] in
/-- In a chart of the atlas the coefficient is that of the family. -/
theorem formIn_of_mem (θ : atlas ℂ X → ℂ → ℂ) {e : OpenPartialHomeomorph X ℂ}
    (h : e ∈ atlas ℂ X) : formIn θ e = θ ⟨e, h⟩ := by
  classical
  exact dif_pos h

end FarTopology.ConformalBlocks

end
