/-
Smooth normalised solutions of the Beltrami equation and their limits.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Limit
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Canon.Lemmas.MeasurableRiemannMapping.ParameterSolution
import Canon.Lemmas.MeasurableRiemannMapping.Sphere
import Canon.Lemmas.MeasurableRiemannMapping.Uniqueness

/-!
# Smooth normalised solutions and their limits

A smooth Beltrami coefficient of compact support, bounded by `k < 1`, has a smooth normalised
solution with smooth inverse, and these inverses depend continuously on the coefficient.

## Main results

* `MeasurableRiemann.exists_normalised_smooth`: existence.
* `MeasurableRiemann.tendstoUniformlyOn_symm`: coefficients converging at each point give inverse
  solutions converging uniformly on discs.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k R : ℝ}

/-- A continuously differentiable function has its Wirtinger derivatives as weak ones. -/
theorem hasWeakWirtinger_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    HasWeakWirtinger f (wirtinger f) (wirtingerBar f) := by
  have hw := continuousOn_wirtinger isOpen_univ hf.contDiffOn
  simp only [continuousOn_univ] at hw
  have hL2 : ∀ {g : ℂ → ℂ}, Continuous g → ∀ K : Set ℂ, IsCompact K →
      MemLp g 2 (volume.restrict K) := fun {g} hg K hK => by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable.restrict C
      ((ae_restrict_mem hK.measurableSet).mono hC)
  exact
    { memLp_left := hL2 hw.1
      memLp_right := hL2 hw.2
      integral_left := fun φ hφ hc => (integral_mul_wirtinger hf (hφ.of_le (by simp)) hc).1
      integral_right := fun φ hφ hc => (integral_mul_wirtinger hf (hφ.of_le (by simp)) hc).2 }

/-- The normalised solution of a smooth coefficient of compact support, smooth with its
inverse. -/
theorem exists_normalised_smooth {μ : ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    ∃ e : ℂ ≃ₜ ℂ, IsNormalised k e ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ z, wirtingerBar e z = μ z * wirtinger e z := by
  obtain ⟨F, hF, hbij, hbel, -, -⟩ := exists_smooth_principal_solution hμ hb hk hs
  obtain ⟨e, he, hn, hbe⟩ := exists_isNormalised (hF.of_le (by simp)) hbij (fun z => (hbel z).2)
    (fun z => (hbel z).1) hb
  have hes : ContDiff ℝ ∞ e := by
    rw [show (⇑e : ℂ → ℂ) = fun z => (F z - F 0) / (F 1 - F 0) from funext he]
    exact (hF.sub contDiff_const).div_const _
  refine ⟨e, hn, hes, ?_, hbe⟩
  have hbij' : ∀ z, Bijective (fderiv ℝ e z) := fun z =>
    (LinearMap.equivOfDetNeZero (fderiv ℝ e z : ℂ →ₗ[ℝ] ℂ) (hn.det_pos hk z).ne').bijective
  exact e.contDiff_symm (f₀' := fun z => ContinuousLinearEquiv.ofBijective (fderiv ℝ e z)
    (LinearMap.ker_eq_bot.2 (hbij' z).1) (LinearMap.range_eq_top.2 (hbij' z).2))
    (fun z => (hes.differentiable (by simp) z).hasFDerivAt) hes

/-- If coefficients converge at each point, the inverses of their normalised smooth solutions
converge uniformly on discs. -/
theorem tendstoUniformlyOn_symm (hk₀ : 0 ≤ k) (hk : k < 1) {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hμn : ∀ n, Continuous (μn n)) (hμ : Continuous μ) (hbn : ∀ n z, ‖μn n z‖ ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hlim : ∀ z, Tendsto (μn · z) atTop (𝓝 (μ z))) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hs : ∀ n, ContDiff ℝ ∞ (e n))
    (hbel : ∀ n z, wirtingerBar (e n) z = μn n z * wirtinger (e n) z) {F : ℂ ≃ₜ ℂ}
    (hF : IsNormalised k F) (hFb : ∀ z, wirtingerBar F z = μ z * wirtinger F z) (r : ℝ) :
    TendstoUniformlyOn (fun n => ⇑(e n).symm) F.symm atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  obtain ⟨ns, hns, hns'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨G, φ, hφ, -, -, hG⟩ := exists_subseq_tendsto_homeomorph hk₀ hk fun n => he (ns n)
  have hFG : F = G := eq_of_tendsto_symm hk₀ hk hμ.aestronglyMeasurable
    (μn := fun n => μn (ns (φ n))) (fun n => hμn _) (fun n => hbn _) (ae_of_all _ hb)
    (ae_of_all _ fun z => (hlim z).comp (hns.comp hφ).tendsto_atTop)
    (e := fun n => e (ns (φ n))) (fun n => he _) (fun n => hs _) (fun n => hbel _)
    (fun w => (hG ‖w‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)) hF.map_zero hF.map_one
    (hasWeakWirtinger_of_contDiff hF.contDiff) (ae_of_all _ hFb)
  subst hFG
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (hG r).2 ε hε).exists
  exact hns' (φ n) hn

end MeasurableRiemann
