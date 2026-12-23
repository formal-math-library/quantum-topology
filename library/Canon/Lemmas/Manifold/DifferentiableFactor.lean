/-
Lemmas only: differentiability of maps that factor through an immersion.
-/
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Differentiable maps that factor through an immersion

## Main result

* `Manifold.mdifferentiableAt_of_comp`: a continuous map is differentiable at a point when its
  composite with a map is, whose derivative at the value is injective.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace Manifold

/-- A continuous map is differentiable when its composite with an immersion is. -/
theorem mdifferentiableAt_of_comp {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
    {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] [TopologicalSpace M''] [ChartedSpace H'' M''] {e : M → M'} {g : M' → M''}
    {k : M → M''} {p : M} (he : ContinuousAt e p) (hg : MDifferentiableAt I' I'' g (e p))
    (hgi : Injective (mfderiv I' I'' g (e p))) (hk : MDifferentiableAt I I'' k p)
    (h : g ∘ e =ᶠ[𝓝 p] k) : MDifferentiableAt I I' e p := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (show E' →L[ℝ] E'' from mfderiv I' I'' g (e p)).toLinearMap (LinearMap.ker_eq_bot.2 hgi)
  have h1 : Tendsto (extChartAt I p).symm (𝓝[range I] extChartAt I p p) (𝓝 p) := by
    have := (continuousAt_extChartAt_symm (I := I) p).tendsto.mono_left
      (nhdsWithin_le_nhds (s := range I))
    rwa [extChartAt_to_inv p] at this
  have h2 : writtenInExtChartAt I I' p e (extChartAt I p p) = extChartAt I' (e p) (e p) := by
    simp [writtenInExtChartAt]
  refine HasMFDerivAt.mdifferentiableAt (f' := (LinearMap.toContinuousLinearMap L).comp
    (show E →L[ℝ] E'' from mfderiv I I'' k p)) ⟨he, ?_⟩
  refine HasFDerivWithinAt.of_comp_of_leftInverse (f := writtenInExtChartAt I' I'' (e p) g)
    (t := range I') ?_ (h2 ▸ hg.hasMFDerivAt.2) hk.hasMFDerivAt.2 ?_
    (LinearMap.congr_fun hL) (mem_range_self _)
  · rw [h2]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => mem_range_self _⟩
    exact (continuousAt_extChartAt (I := I') (e p)).tendsto.comp (he.tendsto.comp h1)
  · have h3 := h.self_of_nhds
    filter_upwards [h1.eventually h, h1.eventually (he.eventually
      (extChartAt_source_mem_nhds (I := I') (e p)))] with x hx hx'
    simp only [comp_apply, writtenInExtChartAt] at hx h3 ⊢
    rw [(extChartAt I' (e p)).left_inv hx', hx, h3]

end Manifold
