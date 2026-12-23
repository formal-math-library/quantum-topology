/-
Continuous dependence of normalised solutions on measurable coefficients.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure

/-!
# Solutions converge with their coefficients

If measurable coefficients of length at most `k < 1` converge almost everywhere, their normalised
solutions converge pointwise, with the inverses.  Each solution is replaced by a smooth one whose
coefficient is close in the mean on a disc; the smoothed coefficients still converge almost
everywhere, the means being summable.

## Main results

* `MeasurableRiemann.exists_smooth_near`: the smooth companion of one solution.
* `MeasurableRiemann.tendsto_of_coefficients_ae`: the convergence.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F : ℂ ≃ₜ ℂ} {μ p : ℂ → ℂ}

/-- A normalised solution has a smooth companion near it on a disc, with the inverse, whose
coefficient is near to the given one in the mean on the disc. -/
theorem exists_smooth_near (h₀ : 0 ≤ k) (h₁ : k < 1) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z, ‖μ z‖ ≤ k) (F0 : F 0 = 0) (F1 : F 1 = 1)
    (hF : HasWeakWirtinger F p fun z => μ z * p z) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (e : ℂ ≃ₜ ℂ), IsNormalised k e ∧ ContDiff ℝ ∞ e ∧
      (∀ z, wirtingerBar e z = mollifyCutoff m μ z * wirtinger e z) ∧
      (∀ z, ‖z‖ ≤ R → ‖e z - F z‖ ≤ ε ∧ ‖e.symm z - F.symm z‖ ≤ ε) ∧
      ∫⁻ z in ball (0 : ℂ) R, ‖mollifyCutoff m μ z - μ z‖ₑ ≤ ENNReal.ofReal ε := by
  have hloc := locallyIntegrable_of_ae_bound hμm hμb
  choose e he hs hbel using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hloc n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hμb n)
  obtain ⟨σ, hσ, hu⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hloc n).continuous) (norm_mollifyCutoff_le hμb) hμm hμb
    (ae_tendsto_mollifyCutoff hloc) he hs hbel F0 F1 hF (ae_of_all _ fun z => rfl)
  have hmean : Tendsto (fun n => ∫⁻ z in ball (0 : ℂ) R, ‖mollifyCutoff n μ z - μ z‖ₑ) atTop
      (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (μ := volume.restrict (ball (0 : ℂ) R)) (f := fun _ => (0 : ℝ≥0∞))
      (F := fun n z => ‖mollifyCutoff n μ z - μ z‖ₑ) (fun _ => ENNReal.ofReal (k + k))
      (fun n => (((contDiff_mollifyCutoff hloc n).continuous.aestronglyMeasurable).sub
        hμm).restrict.enorm)
      (fun n => ae_restrict_of_ae (hμb.mono fun z hz => by
        show ‖_‖ₑ ≤ _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          ((norm_sub_le _ _).trans (add_le_add (norm_mollifyCutoff_le hμb n z) hz))))
      (by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (ae_restrict_of_ae ((ae_tendsto_mollifyCutoff hloc).mono fun z hz => by
        simpa using (tendsto_sub_nhds_zero_iff.2 hz).enorm))
    simpa using h
  obtain ⟨n, ⟨hn, hn'⟩, hn''⟩ := (((Metric.tendstoUniformlyOn_iff.1 (hu R).1 ε hε).and
    (Metric.tendstoUniformlyOn_iff.1 (hu R).2 ε hε)).and
      ((hmean.comp hσ.tendsto_atTop).eventually (eventually_le_nhds
        (ENNReal.ofReal_pos.2 hε)))).exists
  refine ⟨σ n, e (σ n), he _, hs _, hbel _, fun z hz => ⟨?_, ?_⟩, hn''⟩
  · simpa [dist_eq_norm, norm_sub_rev] using (hn z (mem_closedBall_zero_iff.2 hz)).le
  · simpa [dist_eq_norm, norm_sub_rev] using (hn' z (mem_closedBall_zero_iff.2 hz)).le

/-- **Solutions converge with their coefficients**, which need only be measurable. -/
theorem tendsto_of_coefficients_ae (h₀ : 0 ≤ k) (h₁ : k < 1) {μn pn : ℕ → ℂ → ℂ}
    {Fn : ℕ → ℂ ≃ₜ ℂ} (hm : ∀ n, AEStronglyMeasurable (μn n) volume)
    (hb : ∀ n, ∀ᵐ z, ‖μn n z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (fun n => μn n z) atTop (𝓝 (μ z)))
    (hn0 : ∀ n, Fn n 0 = 0) (hn1 : ∀ n, Fn n 1 = 1)
    (hFn : ∀ n, HasWeakWirtinger (Fn n) (pn n) fun z => μn n z * pn n z)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z) (z : ℂ) :
    Tendsto (fun n => Fn n z) atTop (𝓝 (F z)) ∧
      Tendsto (fun n => (Fn n).symm z) atTop (𝓝 (F.symm z)) := by
  have hμm : AEStronglyMeasurable μ volume := aestronglyMeasurable_of_tendsto_ae atTop hm hlim
  have hμb : ∀ᵐ z, ‖μ z‖ ≤ k := by
    filter_upwards [hlim, ae_all_iff.2 hb] with z hz hzk
    exact le_of_tendsto hz.norm (Eventually.of_forall hzk)
  choose m e he hs hbel hnear hmean using fun n : ℕ =>
    exists_smooth_near h₀ h₁ (hm n) (hb n) (hn0 n) (hn1 n) (hFn n) n
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  have hloc := fun n => locallyIntegrable_of_ae_bound (hm n) (hb n)
  set d : ℕ → ℂ → ℝ≥0∞ := fun n => (ball (0 : ℂ) n).indicator fun z =>
    ‖mollifyCutoff (m n) (μn n) z - μn n z‖ₑ
  have hd : ∀ n, AEMeasurable (d n) volume := fun n =>
    (((contDiff_mollifyCutoff (hloc n) (m n)).continuous.aestronglyMeasurable).sub
      (hm n)).enorm.indicator measurableSet_ball
  have hsum : ∫⁻ z, ∑' n, d n z ≠ ⊤ := by
    rw [lintegral_tsum hd]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => ?_ :
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ n))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    · rw [lintegral_indicator measurableSet_ball]
      exact hmean n
  have hlim' : ∀ᵐ z, Tendsto (fun n => mollifyCutoff (m n) (μn n) z) atTop (𝓝 (μ z)) := by
    filter_upwards [hlim, ae_lt_top' (AEMeasurable.tsum hd) hsum] with z hz hz'
    have h0 : Tendsto (fun n => mollifyCutoff (m n) (μn n) z - μn n z) atTop (𝓝 0) := by
      rw [tendsto_iff_edist_tendsto_0]
      simp only [edist_zero_right]
      refine (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz'.ne).congr' ?_
      filter_upwards [eventually_gt_atTop ⌈‖z‖⌉₊] with n hn
      exact indicator_of_mem (mem_ball_zero_iff.2
        ((Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hn))) _
    simpa using h0.add hz
  obtain ⟨hl, hl'⟩ := tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff (hloc n) (m n)).continuous)
    (fun n => norm_mollifyCutoff_le (hb n) (m n)) hμm hμb hlim' he hs hbel F0 F1 hF
    (ae_of_all _ fun _ => rfl) z
  have hev : ∀ᶠ n : ℕ in atTop, ‖z‖ ≤ n :=
    (eventually_ge_atTop ⌈‖z‖⌉₊).mono fun n hn => (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  constructor
  · have h : Tendsto (fun n => e n z - Fn n z) atTop (𝓝 0) :=
      squeeze_zero_norm' (hev.mono fun n hn => (hnear n z hn).1) hp
    simpa using hl.sub h
  · have h : Tendsto (fun n => (e n).symm z - (Fn n).symm z) atTop (𝓝 0) :=
      squeeze_zero_norm' (hev.mono fun n hn => (hnear n z hn).2) hp
    simpa using hl'.sub h

end MeasurableRiemann
