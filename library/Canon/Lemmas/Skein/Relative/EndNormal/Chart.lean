/-
Reading boundary points and immersions in an extended chart.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Reading boundary points and immersions in an extended chart

Let `W` be a smooth manifold with model `I` and `x₀` a point of `W`.

* `Skein.mem_boundary_iff_extChartAt`, `Skein.extChartAt_symm_mem_boundary_iff`: a point of the
  domain of the chart at `x₀` is a boundary point of `W` exactly when the chart sends it outside
  the interior of the range of the model.
* `Skein.injective_mfderivWithin_extChartAt_symm_comp`: a map of a normed space into the image
  of the chart with injective derivative gives a map into the manifold with injective
  differential.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {x₀ : W}

/-- A point of the domain of the chart at `x₀` is a boundary point exactly when the extended
chart sends it outside the interior of the range of the model. -/
theorem mem_boundary_iff_extChartAt {y : W} (hy : y ∈ (chartAt H x₀).source) :
    y ∈ I.boundary W ↔ extChartAt I x₀ y ∉ interior (range I) := by
  have h1 : I.IsInteriorPoint y ↔
      extChartAt I x₀ y ∈ interior ((chartAt H x₀).extend I).target :=
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hy
  have h2 : extChartAt I x₀ y ∈ interior ((chartAt H x₀).extend I).target ↔
      extChartAt I x₀ y ∈ interior (range I) := by
    constructor
    · exact fun h => interior_mono (extChartAt_target_subset_range (I := I) x₀) h
    · intro h
      exact (chartAt H x₀).mem_interior_extend_target ((chartAt H x₀).map_source hy) h
  change I.IsBoundaryPoint y ↔ _
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, h1, h2]

/-- A point of the image of the extended chart at `x₀` comes from a boundary point exactly when
it is not an interior point of the range of the model. -/
theorem extChartAt_symm_mem_boundary_iff {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm z ∈ I.boundary W ↔ z ∉ interior (range I) := by
  have hs : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  rw [mem_boundary_iff_extChartAt hs, (extChartAt I x₀).right_inv hz]

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- A map into the image of the extended chart at `x₀` with injective derivative gives, composed
with the inverse of the chart, a map into the manifold with injective differential. -/
theorem injective_mfderivWithin_extChartAt_symm_comp {D : Set E₁} (hD : UniqueDiffOn ℝ D)
    {f : E₁ → E} {p : E₁} (hp : p ∈ D) (hf : DifferentiableWithinAt ℝ f D p)
    (hmaps : MapsTo f D (extChartAt I x₀).target)
    (hinj : Function.Injective (fderivWithin ℝ f D p)) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, E₁) I (fun q => (extChartAt I x₀).symm (f q)) D p) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E₁) D p := (hD p hp).uniqueMDiffWithinAt
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (f p) :=
    mdifferentiableWithinAt_extChartAt_symm (hmaps hp)
  have hf' : MDifferentiableWithinAt 𝓘(ℝ, E₁) 𝓘(ℝ, E) f D p := hf.mdifferentiableWithinAt
  have hmaps' : MapsTo f D (range I) :=
    fun q hq => extChartAt_target_subset_range (I := I) x₀ (hmaps hq)
  have hcomp := mfderivWithin_comp p hg hf' hmaps' hu
  have hfd : mfderivWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E) f D p = fderivWithin ℝ f D p :=
    mfderivWithin_eq_fderivWithin
  change Function.Injective (mfderivWithin 𝓘(ℝ, E₁) I ((extChartAt I x₀).symm ∘ f) D p)
  rw [hcomp, hfd]
  exact (isInvertible_mfderivWithin_extChartAt_symm (hmaps hp)).injective.comp hinj

end Skein
