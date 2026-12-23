/-
Regular values of smooth real functions on manifolds.
-/
import Canon.Lemmas.Analysis.Sard
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Regular values of a smooth function on a manifold

A value `c` of a smooth real function `f` on a manifold is regular when the differential of `f`
does not vanish at the points of the level `f = c`.  By Sard's theorem the critical values form a
null set of the real line, so every interval contains a regular value.

The manifold is σ-compact, so that countably many charts cover it, and all its points are
interior points; in each chart the function is a smooth function on an open subset of the model
vector space, to which `Sard.volume_image_setOf_fderiv_eq_zero` applies.

## Main results

* `Manifold.volume_image_setOf_mfderiv_eq_zero`: the critical values of a smooth real function
  form a null set.
* `Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero`: every open interval contains a regular
  value.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- In a chart, the critical points of a smooth function which are interior points of the
manifold are critical points of the function read in the chart. -/
theorem fderiv_comp_extChartAt_symm_eq_zero {f : F → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x₀ : F) {x : F} (hx : x ∈ (chartAt H x₀).source) (hxi : I.IsInteriorPoint x)
    (hd : mfderiv I 𝓘(ℝ, ℝ) f x = 0) :
    extChartAt I x₀ x ∈ interior (extChartAt I x₀).target ∧
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) = 0 := by
  have hint : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hx).1 hxi
  have hnhds : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x) :=
    mem_interior_iff_mem_nhds.1 hint
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx'
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv hx'
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f ((extChartAt I x₀).symm (extChartAt I x₀ x)) :=
    (hf.mdifferentiableAt (by simp))
  refine ⟨hint, ?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp (extChartAt I x₀ x) hfd hsymm, hleft, hd]
  exact ContinuousLinearMap.zero_comp _

variable [SigmaCompactSpace F]

/-- **Sard's theorem at interior points.**  The values of a smooth real function at its critical
interior points form a null set, on a σ-compact manifold. -/
theorem volume_image_setOf_isInteriorPoint_mfderiv_eq_zero {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    volume (f '' {x | I.IsInteriorPoint x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0}) = 0 := by
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : F => (chartAt H x).source) fun x => chart_source_mem_nhds H x
  have hsub : f '' {x | I.IsInteriorPoint x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0} ⊆
      ⋃ x₀ ∈ s, (f ∘ (extChartAt I x₀).symm) ''
        {z | z ∈ interior (extChartAt I x₀).target ∧
          fderiv ℝ (f ∘ (extChartAt I x₀).symm) z = 0} := by
    rintro _ ⟨x, ⟨hxi, hx⟩, rfl⟩
    have hmem : x ∈ ⋃ x₀ ∈ s, (chartAt H x₀).source := hcov ▸ mem_univ x
    obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 hmem
    obtain ⟨hint, hd⟩ := fderiv_comp_extChartAt_symm_eq_zero hf x₀ hxs hxi hx
    refine mem_iUnion₂.2 ⟨x₀, hx₀, extChartAt I x₀ x, ⟨hint, hd⟩, ?_⟩
    have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    exact congrArg f ((extChartAt I x₀).left_inv hx')
  refine measure_mono_null hsub ((measure_biUnion_null_iff hs).2 fun x₀ _ => ?_)
  refine Sard.volume_image_setOf_fderiv_eq_zero isOpen_interior ?_
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  exact (contMDiffOn_iff_contDiffOn.1 h1).mono interior_subset

/-- **Sard's theorem for real functions on a manifold.**  The values of a smooth real function
at its critical points form a null set, on a σ-compact manifold all of whose points are interior
points. -/
theorem volume_image_setOf_mfderiv_eq_zero (hF : ∀ x : F, I.IsInteriorPoint x) {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    volume (f '' {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0}) = 0 :=
  measure_mono_null (image_mono (fun x (hx : mfderiv I 𝓘(ℝ, ℝ) f x = 0) =>
      (⟨hF x, hx⟩ : x ∈ {x | I.IsInteriorPoint x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0})))
    (volume_image_setOf_isInteriorPoint_mfderiv_eq_zero hf)

/-- **Regular values exist in every interval.**  Let `f` be a smooth real function on a
σ-compact manifold all of whose points are interior points.  Every open interval `(a, b)`
contains a value `c` such that the differential of `f` vanishes nowhere on the level `f = c`. -/
theorem exists_mem_Ioo_forall_mfderiv_ne_zero (hF : ∀ x : F, I.IsInteriorPoint x) {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ x, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  have hnull := volume_image_setOf_mfderiv_eq_zero hF hf
  have hnot : ¬ Ioo a b ⊆ f '' {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0} := fun hsub => by
    have h1 : volume (Ioo a b) = 0 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    exact hab.not_ge (sub_nonpos.1 h1)
  obtain ⟨c, hc, hcn⟩ := not_subset.1 hnot
  exact ⟨c, hc, fun x hx hd => hcn ⟨x, hd, hx⟩⟩

end Manifold
