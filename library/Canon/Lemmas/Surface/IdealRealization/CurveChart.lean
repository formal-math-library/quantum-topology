/-
Curves of the glued space of ideal triangles, read in a chart.
-/
import Canon.Lemmas.Surface.IdealRealization.Smooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Curves read in a chart

A curve of the glued space `Surface.IdealRealization side` that is continuous at a time and
whose reading in one of the charts of the atlas is, near that time, a smooth curve of the plane,
is smooth at that time; if the velocity of the reading does not vanish, neither does the
velocity of the curve.  The charts around the sides make this a criterion for curves that cross
an edge.

## Main statements

* `Surface.IdealRealization.continuousAt_of_chart_eq`
* `Surface.IdealRealization.contMDiffAt_of_chart_eq`
* `Surface.IdealRealization.mfderiv_ne_zero_of_chart_eq`
-/

open Topology Set
open scoped Manifold ContDiff

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A curve of the glued space that stays, near the time `t₀`, in the source of a chart and
whose reading in that chart agrees near `t₀` with a curve of the plane that is continuous at
`t₀`, is continuous at `t₀`. -/
theorem continuousAt_of_chart_eq
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    {γ : ℝ → IdealRealization side} {t₀ : ℝ} {h : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hh : ContinuousAt h t₀) (hmem : ∀ᶠ t in 𝓝 t₀, γ t ∈ c.source)
    (heq : ∀ᶠ t in 𝓝 t₀, (c (γ t)).1 = h t) : ContinuousAt γ t₀ := by
  have h1 : ContinuousAt (fun t => c (γ t)) t₀ := by
    have h3 : ContinuousAt (fun t => (𝓡∂ 2).symm (h t)) t₀ :=
      ContinuousAt.comp (g := (𝓡∂ 2).symm) (𝓡∂ 2).continuous_symm.continuousAt hh
    refine h3.congr (heq.mono fun t ht => ?_)
    change (𝓡∂ 2).symm (h t) = c (γ t)
    rw [← ht, modelSymm_coe]
  have h2 : ContinuousAt (fun t => c.symm (c (γ t))) t₀ :=
    ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (c.map_source hmem.self_of_nhds)) h1
  exact h2.congr (hmem.mono fun t ht => c.left_inv ht)

variable [hs : Fact (SideLeTwo side)]

/-- A curve of the glued space that is continuous at the time `t₀` and whose reading in a chart
of the atlas agrees near `t₀` with a curve `h` of the plane that is smooth at `t₀`, is smooth at
`t₀`. -/
theorem contMDiffAt_of_chart_eq
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs.out) {γ : ℝ → IdealRealization side} {t₀ : ℝ} (hγ : ContinuousAt γ t₀)
    (hmem : γ t₀ ∈ c.source) {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContDiffAt ℝ ∞ h t₀)
    (heq : ∀ᶠ t in 𝓝 t₀, (c (γ t)).1 = h t) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ t₀ := by
  have hc' : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (IdealRealization side) :=
    IsManifold.subset_maximalAtlas hc
  rw [ContMDiffAt, contMDiffWithinAt_iff_target_of_mem_maximalAtlas hc' hmem]
  refine ⟨hγ.continuousWithinAt, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_univ]
  change ContDiffAt ℝ ∞ (fun t => (c (γ t)).1) t₀
  exact hh.congr_of_eventuallyEq heq

/-- A curve of the glued space that is continuous at the time `t₀` and whose reading in a chart
of the atlas agrees near `t₀` with a curve `h` of the plane that is smooth at `t₀` with non-zero
velocity, has a non-zero velocity at `t₀`. -/
theorem mfderiv_ne_zero_of_chart_eq
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs.out) {γ : ℝ → IdealRealization side} {t₀ : ℝ} (hγ : ContinuousAt γ t₀)
    (hmem : γ t₀ ∈ c.source) {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContDiffAt ℝ ∞ h t₀)
    (heq : ∀ᶠ t in 𝓝 t₀, (c (γ t)).1 = h t) (hd : deriv h t₀ ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t₀ ≠ 0 := by
  intro h0
  have hc' : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (IdealRealization side) :=
    IsManifold.subset_maximalAtlas hc
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t₀ :=
    (contMDiffAt_of_chart_eq hc hγ hmem hh heq).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (c.extend (𝓡∂ 2)) (γ t₀) :=
    (c.contMDiffAt_extend hc' hmem).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => (c (γ t)).1) t₀ = 0 := by
    have := mfderiv_comp t₀ hcd hγd
    rw [h0, ContinuousLinearMap.comp_zero] at this
    exact this
  have hev : (fun t => (c (γ t)).1) =ᶠ[𝓝 t₀] h := heq
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
  apply hd
  have hf : fderiv ℝ h t₀ = 0 := hcomp
  simp [deriv, hf]

end IdealRealization

end Surface
