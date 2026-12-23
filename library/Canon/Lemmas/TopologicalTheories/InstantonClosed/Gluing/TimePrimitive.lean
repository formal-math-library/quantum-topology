/-
The primitive in time of a smooth family.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives in time of smooth families

The integral in time of a smooth family is a smooth family, as it is the integral over `[0, 1]`
of the rescaled family.

* `FarTopology.InstantonClosed.exists_timePrimitive`: the primitive with a given value at zero.
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **A smooth family has a smooth primitive in time** with any smooth value at the time zero. -/
theorem exists_timePrimitive {f : ℝ → M → V} (hf : IsSmoothFamily f) {g : M → V}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) :
    ∃ Ψ : ℝ → M → V, IsSmoothFamily Ψ ∧ (∀ x, Ψ 0 x = g x) ∧
      ∀ t x, HasDerivAt (fun s => Ψ s x) (f t x) t := by
  refine ⟨fun t x => g x + ∫ s in (0 : ℝ)..t, f s x, ?_, fun x => by simp, fun t x => ?_⟩
  swap
  · have hc : Continuous fun s => f s x :=
      hf.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (g x)
  refine (hg.comp contMDiff_snd).add (?_ : ContMDiff _ _ _ fun p : ℝ × M =>
    ∫ s in (0 : ℝ)..p.1, f s p.2)
  rintro ⟨t₀, x₀⟩
  set φ := extChartAt (𝓡 3) x₀
  have hmap : ContMDiffOn 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => (q.1.1 * q.2, φ.symm q.1.2))
      ((univ ×ˢ φ.target) ×ˢ univ) :=
    ((contDiff_fst.fst.mul contDiff_snd).contMDiff.contMDiffOn).prodMk
      ((contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.snd.contMDiff.contMDiffOn
        fun q hq => hq.1.2)
  have hint : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ∫ s in (0 : ℝ)..1, p.1 • f (p.1 * s) (φ.symm p.2)) (univ ×ˢ φ.target) :=
    ParametricInterval.contDiffOn_integral (isOpen_univ.prod (isOpen_extChartAt_target x₀))
      (f := fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => q.1.1 • f (q.1.1 * q.2) (φ.symm q.1.2))
      (contDiff_fst.fst.contDiffOn.smul (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hmap)))
  have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × M => (p.1, φ p.2)) (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source) :=
    contMDiff_fst.contMDiffOn.prodMk_space ((contMDiffOn_extChartAt (x := x₀)).comp
      contMDiff_snd.contMDiffOn fun p hp => hp.2)
  have hsrc : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source, x ∈ φ.source := fun x hx => by
    rwa [extChartAt_source]
  refine ((hint.contMDiffOn.comp hchart fun p hp =>
    ⟨trivial, φ.map_source (hsrc _ hp.2)⟩).congr fun p hp => ?_).contMDiffAt
      ((isOpen_univ.prod (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_source).mem_nhds
        ⟨trivial, mem_chart_source _ x₀⟩)
  simp only [Function.comp_apply, φ.left_inv (hsrc _ hp.2)]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (f := fun s => f s p.2)]
  simp

end FarTopology.InstantonClosed

end
