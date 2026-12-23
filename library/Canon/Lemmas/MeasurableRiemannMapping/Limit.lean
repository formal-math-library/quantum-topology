/-
Limits of normalised solutions of Beltrami equations.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Subsequence
import Canon.Lemmas.MeasurableRiemannMapping.Weak
import Canon.Lemmas.MeasurableRiemannMapping.WeakLimit

/-!
# Limits of normalised solutions

If normalised maps `e n` solve Beltrami equations whose coefficients `μ n` are bounded by one
`k < 1` and converge almost everywhere to `μ`, a subsequence converges with its inverses to a
homeomorphism fixing `0` and `1`, whose weak derivatives are locally square integrable and solve
the equation with coefficient `μ`.  The derivatives converge weakly, as their energies are bounded
on discs, and the equation passes to the limit as `μ n → μ` in `L²` of every compact set.

## Main results

* `MeasurableRiemann.integral_mul_wirtinger`: integration by parts for `C¹` functions.
* `MeasurableRiemann.exists_hasWeakWirtinger_limit`: the statement above.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ}

/-- Integration by parts of a `C¹` function against a test function. -/
theorem integral_mul_wirtinger {f φ : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∫ z, f z * wirtinger φ z = -∫ z, wirtinger f z * φ z ∧
      ∫ z, f z * wirtingerBar φ z = -∫ z, wirtingerBar f z * φ z := by
  have hwf := continuousOn_wirtinger isOpen_univ hf.contDiffOn
  have hwφ := continuousOn_wirtinger isOpen_univ hφ.contDiffOn
  simp only [continuousOn_univ] at hwf hwφ
  have hd : ∀ z, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ φ z := fun z =>
    ⟨hf.differentiable one_ne_zero z, hφ.differentiable one_ne_zero z⟩
  have h := integral_wirtinger_eq_zero (f := fun z => f z * φ z) (hf.mul hφ) hc.mul_left
  simp only [fun z => (wirtinger_mul (hd z).1 (hd z).2).1,
    fun z => (wirtinger_mul (hd z).1 (hd z).2).2] at h
  have hc' := hasCompactSupport_wirtinger hc
  have hi : ∀ a b : ℂ → ℂ, Continuous a → Continuous b → HasCompactSupport b →
      Integrable fun z => a z * b z := fun a b ha hb hbc =>
    (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left
  rw [integral_add (hi _ _ hwf.1 hφ.continuous hc) (hi _ _ hf.continuous hwφ.1 hc'.1),
    integral_add (hi _ _ hwf.2 hφ.continuous hc) (hi _ _ hf.continuous hwφ.2 hc'.2)] at h
  exact ⟨eq_neg_of_add_eq_zero_right h.1, eq_neg_of_add_eq_zero_right h.2⟩

/-- Integrals against an integrable function vanishing off a bounded set pass to a pointwise,
locally bounded limit. -/
theorem tendsto_integral_mul_of_bounded {a : ℕ → ℂ → ℂ} {F u : ℂ → ℂ} {K : Set ℂ}
    (ha : ∀ n, Continuous (a n)) (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖a n z‖ ≤ M)
    (hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (F z))) (hu : Integrable u)
    (hK : IsCompact K) (h0 : ∀ z ∉ K, u z = 0) :
    Tendsto (fun n => ∫ z, a n z * u z) atTop (𝓝 (∫ z, F z * u z)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hbd R
  refine tendsto_integral_of_dominated_convergence (fun z => M * ‖u z‖)
    (fun n => (ha n).aestronglyMeasurable.mul hu.1) (hu.norm.const_mul M)
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hlim z).mul_const _)
  by_cases hz : z ∈ K
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM n z (hR z hz)) (norm_nonneg _)
  · simp [h0 z hz]

/-- The energies of normalised maps on compact sets are uniformly bounded. -/
theorem exists_forall_setLIntegral_enorm_sq_le (h₀ : 0 ≤ k) (h₁ : k < 1) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e →
      ∫⁻ z in K, ‖wirtinger e z‖ₑ ^ 2 ≤ C := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨E, -, hE⟩ := exists_forall_setLIntegral_sq_le h₀ h₁ R
  refine ⟨ENNReal.ofReal E, ENNReal.ofReal_ne_top, fun e he => ?_⟩
  refine (lintegral_mono fun z => ?_).trans <|
    (lintegral_mono_set fun z hz => mem_closedBall_zero_iff.2 (hR z hz)).trans (hE e he)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- Pairings with coefficients that tend to zero almost everywhere, of functions bounded in `L²`
on the support of a test function, tend to zero. -/
theorem tendsto_integral_coeff_mul {ν g : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {b : ℝ} (hν : ∀ n, AEStronglyMeasurable (ν n) volume)
    (hb : ∀ n, ∀ᵐ z, ‖ν n z‖ ≤ b) (hlim : ∀ᵐ z, Tendsto (fun n => ν n z) atTop (𝓝 0))
    (hg : ∀ n, AEStronglyMeasurable (g n) volume) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hgC : ∀ n, ∫⁻ z in tsupport φ, ‖g n z‖ₑ ^ 2 ≤ C) :
    Tendsto (fun n => ∫ z, φ z * ν n z * g n z) atTop (𝓝 0) := by
  set A : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in tsupport φ, ‖φ z * ν n z‖ₑ ^ (2 : ℝ)
  have hA : Tendsto A atTop (𝓝 0) := by
    have h0 : Tendsto A atTop (𝓝 (∫⁻ _ in tsupport φ, (0 : ℝ≥0∞))) := by
      refine tendsto_lintegral_of_dominated_convergence'
        (fun z => ENNReal.ofReal (‖φ z‖ * b) ^ (2 : ℝ))
        (fun n => ((hφ.aestronglyMeasurable.mul (hν n)).restrict).enorm.pow_const _)
        (fun n => ae_restrict_of_ae ((hb n).mono fun z hz => ?_)) ?_
        (ae_restrict_of_ae (hlim.mono fun z hz => ?_))
      · refine ENNReal.rpow_le_rpow ?_ zero_le_two
        rw [← ofReal_norm, norm_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      · obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
        refine ((setLIntegral_mono' hc.measurableSet fun z _ => ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (le_abs_self _)) zero_le_two).trans_lt ?_).ne
        refine (setLIntegral_mono' hc.measurableSet (g := fun _ =>
          ENNReal.ofReal (M * |b|) ^ (2 : ℝ)) fun z _ => ?_).trans_lt ?_
        · gcongr
          rw [abs_mul, abs_norm]
          gcongr
          exact hM z
        · rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
            hc.measure_lt_top
      · have := (((tendsto_const_nhds (x := φ z)).mul hz).enorm)
        rw [mul_zero, enorm_zero] at this
        simpa [ENNReal.zero_rpow_of_pos, comp_def] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp this
    simpa using h0
  have hbound : ∀ n, ‖∫ z, φ z * ν n z * g n z‖ₑ ≤ A n ^ (1 / (2 : ℝ)) * C ^ (1 / (2 : ℝ)) := by
    intro n
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← setLIntegral_eq_of_support_subset (s := tsupport φ) fun z hz => ?_]
    swap
    · exact subset_tsupport φ fun h => hz (by simp [h])
    simp only [enorm_mul _ (g n _)]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ (Real.HolderConjugate.two_two)
      ((hφ.aestronglyMeasurable.mul (hν n)).restrict.enorm) (hg n).restrict.enorm).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))
    simpa [ENNReal.rpow_ofNat] using hgC n
  have h2 : Tendsto (fun n => A n ^ (1 / (2 : ℝ)) * C ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const
      (((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hA)
      (b := C ^ (1 / (2 : ℝ))) (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC))
    simpa using this
  rw [tendsto_iff_edist_tendsto_0]
  simpa [edist_zero_right] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => bot_le) hbound

/-- **Limits of normalised solutions.**  If the coefficients of normalised maps are bounded by
`k < 1` and converge almost everywhere to `μ`, a subsequence of the maps converges with the
inverses, uniformly on discs, to a homeomorphism fixing `0` and `1` with locally square integrable
weak derivatives `p` and `μ * p`. -/
theorem exists_hasWeakWirtinger_limit (h₀ : 0 ≤ k) (h₁ : k < 1) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) {ν : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hν : ∀ n, AEStronglyMeasurable (ν n) volume) (hνk : ∀ n, ∀ᵐ z, ‖ν n z‖ ≤ k)
    (heq : ∀ n, ∀ᵐ z, wirtingerBar (e n) z = ν n z * wirtinger (e n) z)
    (hlim : ∀ᵐ z, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) :
    ∃ (F : ℂ ≃ₜ ℂ) (p : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ F 0 = 0 ∧ F 1 = 1 ∧
      (∀ R, TendstoUniformlyOn (fun n => ⇑(e (σ n))) F atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n => ⇑(e (σ n)).symm) F.symm atTop (closedBall 0 R)) ∧
      HasWeakWirtinger F p fun z => μ z * p z := by
  obtain ⟨F, φ, hφ, hF0, hF1, hFu⟩ := exists_subseq_tendsto_homeomorph h₀ h₁ he
  obtain ⟨p, ψ, hψ, hp, hplim⟩ := exists_subseq_tendsto_integral_mul
    (g := fun n => wirtinger (e (φ n)))
    (fun n => (he _).continuous_wirtinger.1.aestronglyMeasurable) fun K hK => by
      obtain ⟨C, hC, hCe⟩ := exists_forall_setLIntegral_enorm_sq_le h₀ h₁ hK
      exact ⟨C, hC, fun n => hCe _ (he _)⟩
  set σ := φ ∘ ψ with hσ
  have hσm : StrictMono σ := hφ.comp hψ
  have hu : ∀ R, TendstoUniformlyOn (fun n => ⇑(e (σ n))) F atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n => ⇑(e (σ n)).symm) F.symm atTop (closedBall 0 R) := fun R =>
    ⟨fun u hu => hψ.tendsto_atTop.eventually ((hFu R).1 u hu),
      fun u hu => hψ.tendsto_atTop.eventually ((hFu R).2 u hu)⟩
  have hμm : AEStronglyMeasurable μ volume := aestronglyMeasurable_of_tendsto_ae atTop hν hlim
  have hμk : ∀ᵐ z, ‖μ z‖ ≤ k := by
    filter_upwards [hlim, ae_all_iff.2 hνk] with z hz hzk
    exact le_of_tendsto hz.norm (Eventually.of_forall hzk)
  have hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖e (σ n) z‖ ≤ M := fun R => by
    obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
    exact ⟨M, fun n => hM _ (he _)⟩
  have hleft : ∀ w : ℂ → ℂ, Continuous w → HasCompactSupport w →
      Tendsto (fun n => ∫ z, e (σ n) z * w z) atTop (𝓝 (∫ z, F z * w z)) := fun w hw hwc =>
    tendsto_integral_mul_of_bounded (fun n => (e (σ n)).continuous) hbd
      (fun z => (hu ‖z‖).1.tendsto_at (mem_closedBall_zero_iff.2 le_rfl))
      (hw.integrable_of_hasCompactSupport hwc) hwc fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine ⟨F, p, σ, hσm, hF0, hF1, hu, hp, fun K hK => ?_, fun w hw hwc => ?_, fun w hw hwc => ?_⟩
  · refine (hp K hK).of_le_mul (c := k) (hμm.restrict.mul (hp K hK).1) ?_
    filter_upwards [ae_restrict_of_ae hμk] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · have h1 : ContDiff ℝ 1 w := hw.of_le (by simp)
    refine tendsto_nhds_unique (hleft _ (contDiff_wirtinger hw).1.continuous
      (hasCompactSupport_wirtinger hwc).1) ?_
    simp only [(integral_mul_wirtinger (he (σ _)).contDiff h1 hwc).1]
    refine Tendsto.neg ?_
    simp only [fun z => mul_comm (p z) (w z), fun n z => mul_comm (wirtinger (e (σ n)) z) (w z)]
    exact hplim w (hw.continuous.memLp_of_hasCompactSupport hwc) hwc
  · have h1 : ContDiff ℝ 1 w := hw.of_le (by simp)
    refine tendsto_nhds_unique (hleft _ (contDiff_wirtinger hw).2.continuous
      (hasCompactSupport_wirtinger hwc).2) ?_
    simp only [(integral_mul_wirtinger (he (σ _)).contDiff h1 hwc).2]
    refine Tendsto.neg ?_
    obtain ⟨C, hC, hCe⟩ := exists_forall_setLIntegral_enorm_sq_le h₀ h₁ hwc
    have h0 := tendsto_integral_coeff_mul (ν := fun n z => ν (σ n) z - μ z)
      (g := fun n => wirtinger (e (σ n))) (b := k + k) hw.continuous hwc
      (fun n => (hν _).sub hμm) (fun n => by
        filter_upwards [hνk (σ n), hμk] with z h1 h2
        exact (norm_sub_le _ _).trans (add_le_add h1 h2))
      (hlim.mono fun z hz => tendsto_sub_nhds_zero_iff.2 (hz.comp hσm.tendsto_atTop))
      (fun n => (he _).continuous_wirtinger.1.aestronglyMeasurable) hC fun n => hCe _ (he _)
    have hwμ : MemLp (fun z => w z * μ z) 2 volume := by
      refine (hw.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hwc).of_le_mul
        (c := k) (hw.continuous.aestronglyMeasurable.mul hμm) (hμk.mono fun z hz => ?_)
      rw [norm_mul, mul_comm k]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have hint : ∀ (v : ℂ → ℂ) n, MemLp v 2 volume → HasCompactSupport v →
        Integrable fun z => v z * wirtinger (e (σ n)) z := fun v n hv hvc => by
      have hi : LocallyIntegrable v volume := hv.locallyIntegrable one_le_two
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport v) fun z hz =>
        subset_tsupport v fun h => hz (by simp [h])).1 ?_
      exact (hi.integrableOn_isCompact hvc).mul_continuousOn
        (he _).continuous_wirtinger.1.continuousOn hvc
    have hwν : ∀ n, MemLp (fun z => w z * (ν (σ n) z - μ z)) 2 volume := fun n => by
      refine (hw.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hwc).of_le_mul
        (c := k + k) (hw.continuous.aestronglyMeasurable.mul ((hν _).sub hμm)) ?_
      filter_upwards [hνk (σ n), hμk] with z h1 h2
      rw [norm_mul, mul_comm (k + k)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
    have h2 := h0.add (hplim _ hwμ hwc.mul_right)
    rw [zero_add, show ∫ z, w z * μ z * p z = ∫ z, μ z * p z * w z from
      integral_congr_ae (ae_of_all _ fun z => by ring)] at h2
    refine h2.congr fun n => ?_
    simp only [hσ, Function.comp_apply] at hint hwν ⊢
    rw [← integral_add (hint _ n (hwν n) hwc.mul_right) (hint _ n hwμ hwc.mul_right)]
    refine integral_congr_ae ((heq (σ n)).mono fun z hz => ?_)
    simp only [hσ, Function.comp_apply] at hz
    show _ + _ = _ * w z
    rw [hz]
    ring

end MeasurableRiemann
