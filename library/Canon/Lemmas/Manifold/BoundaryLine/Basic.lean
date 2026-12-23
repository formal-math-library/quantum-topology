/-
Maps read in preferred charts.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Maps read in preferred charts

* `Manifold.mdifferentiableAt_of_eventuallyEq`, `Manifold.mfderiv_eq_fderiv_of_eventuallyEq`: if
  `f`, read in the preferred chart at `x`, agrees near the image of `x` with a differentiable
  function `g` on the model vector space, then `f` is differentiable at `x` and its differential is
  the derivative of `g`.
* `Manifold.writtenInExtChartAt_real`: a real function on a manifold, read in the preferred chart at
  `x`, is the composite with the inverse of the chart.
* `Manifold.continuousAt_of_eventuallyEq`: if `f`, read in the preferred chart at `x`, agrees near
  the image of `x` with a function `g` that is continuous there, then `f` is continuous at `x`.
* `Manifold.eventuallyEq_of_eventually_eq_comp`: if `f = g ∘ extChartAt I x` near `x`, then `f`,
  read in the preferred chart at `x`, agrees with `g` near the image of `x`, within the range of the
  model.
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A real function on a manifold, read in the preferred chart at `x`, is the composite with
the inverse of the chart. -/
theorem writtenInExtChartAt_real (f : M → ℝ) (x : M) :
    writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = f ∘ (extChartAt I x).symm := by
  ext y
  simp [writtenInExtChartAt, chartAt_self_eq]

/-- If `f`, read in the preferred chart at `x`, agrees near the image of `x` with a function
`g` that is continuous there, then `f` is continuous at `x`. -/
theorem continuousAt_of_eventuallyEq {f : M → ℝ} {x : M} {g : E → ℝ}
    (hg : ContinuousAt g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    ContinuousAt f x := by
  have h3 : f =ᶠ[𝓝 x] g ∘ extChartAt I x := by
    have h5 : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] (extChartAt I x x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_extChartAt (I := I) x).tendsto
        (Eventually.of_forall fun y => mem_range_self _)
    filter_upwards [h5.eventually h, extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    have hy2 : (f ∘ (extChartAt I x).symm) (extChartAt I x y) = g (extChartAt I x y) := hy
    rw [Function.comp_apply, (extChartAt I x).left_inv hy'] at hy2
    exact hy2
  exact (hg.comp (continuousAt_extChartAt (I := I) x)).congr h3.symm

/-- If `f`, read in the preferred chart at `x`, agrees near the image `p` of `x` (within the
range of the model) with a function `g` on the model vector space that is differentiable at `p`,
then `f` is differentiable at `x`. -/
theorem mdifferentiableAt_of_eventuallyEq {f : M → ℝ} {x : M} {g : E → ℝ}
    (hg : DifferentiableAt ℝ g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  rw [mdifferentiableAt_iff, writtenInExtChartAt_real]
  exact ⟨continuousAt_of_eventuallyEq hg.continuousAt h,
    hg.differentiableWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin (mem_range_self _))⟩

/-- If `f`, read in the preferred chart at `x`, agrees near the image `p` of `x` (within the
range of the model) with a function `g` on the model vector space that is differentiable at `p`,
then the differential of `f` at `x` is the derivative of `g` at `p`. -/
theorem mfderiv_eq_fderiv_of_eventuallyEq {f : M → ℝ} {x : M} {g : E → ℝ}
    (hg : DifferentiableAt ℝ g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    mfderiv I 𝓘(ℝ, ℝ) f x = fderiv ℝ g (extChartAt I x x) := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  rw [(mdifferentiableAt_of_eventuallyEq hg h).mfderiv, writtenInExtChartAt_real,
    h.fderivWithin_eq (h.self_of_nhdsWithin hp)]
  exact hg.fderivWithin (I.uniqueDiffOn _ hp)

/-- If `f = g ∘ extChartAt I x` near `x`, then `f`, read in the preferred chart at `x`, agrees
with `g` near the image of `x`, within the range of the model. -/
theorem eventuallyEq_of_eventually_eq_comp {f : M → ℝ} {x : M} {g : E → ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y = g (extChartAt I x y)) :
    f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g := by
  have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  filter_upwards [h1.eventually h, extChartAt_target_mem_nhdsWithin (I := I) x] with z hz hz'
  rw [Function.comp_apply, hz, (extChartAt I x).right_inv hz']

end Chart

end Manifold
