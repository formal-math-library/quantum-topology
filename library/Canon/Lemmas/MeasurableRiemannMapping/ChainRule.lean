/-
The chain rule for weak derivatives of limits of smooth maps.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.MeasurableRiemannMapping.AreaFormula

/-!
# The chain rule along smooth approximations

Normalised quasiconformal maps, and their differences, are locally uniform limits of smooth maps
whose derivatives converge weakly in `L²` of compact sets.  Composed with a fixed outer function
`Ψ` of bounded derivative the coefficients `∂Ψ` and `∂̄Ψ` along the smooth maps converge uniformly
on compact sets, so their products with the weakly converging derivatives converge: the chain rule
holds.  If `Ψ` vanishes near the values taken on the frontier of an open set `U`, the composite
may be cut off outside `U`.

## Main definitions

* `MeasurableRiemann.IsSmoothApproximation`: such an approximation.

## Main results

* `MeasurableRiemann.IsNormalisedQC.exists_isSmoothApproximation`: approximations exist.
* `MeasurableRiemann.IsSmoothApproximation.sub`: differences.
* `MeasurableRiemann.IsSmoothApproximation.hasWeakWirtinger_comp`: the chain rule.
* `MeasurableRiemann.IsSmoothApproximation.hasWeakWirtinger`: the limit has the weak derivatives.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {v p q : ℂ → ℂ} {a : ℕ → ℂ → ℂ} {k : ℝ}

/-- The `C¹` maps `a n` converge to `v` uniformly on discs, with bounded energy on compact sets,
and their Wirtinger derivatives converge weakly to `p` and `q`. -/
structure IsSmoothApproximation (a : ℕ → ℂ → ℂ) (v p q : ℂ → ℂ) : Prop where
  contDiff : ∀ n, ContDiff ℝ 1 (a n)
  tendstoUniformlyOn : ∀ R, TendstoUniformlyOn a v atTop (closedBall 0 R)
  exists_bound : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖a n z‖ ≤ M
  energy : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n,
    ∫⁻ z in K, ‖wirtinger (a n) z‖ₑ ^ 2 ≤ C ∧ ∫⁻ z in K, ‖wirtingerBar (a n) z‖ₑ ^ 2 ≤ C
  memLp_left : ∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K)
  memLp_right : ∀ K : Set ℂ, IsCompact K → MemLp q 2 (volume.restrict K)
  tendsto_left : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
    Tendsto (fun n => ∫ z, h z * wirtinger (a n) z) atTop (𝓝 (∫ z, h z * p z))
  tendsto_right : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
    Tendsto (fun n => ∫ z, h z * wirtingerBar (a n) z) atTop (𝓝 (∫ z, h z * q z))

/-- A normalised quasiconformal map has a smooth approximation, with its own derivatives. -/
theorem IsNormalisedQC.exists_isSmoothApproximation {F : ℂ ≃ₜ ℂ} (h : IsNormalisedQC k F)
    (h₀ : 0 ≤ k) (h₁ : k < 1) (hF : HasWeakWirtinger F p q) :
    ∃ a, IsSmoothApproximation a F p q := by
  choose e he hne using fun n : ℕ =>
    h.exists_isNormalised_near h₀ h₁ n (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hu : ∀ R, TendstoUniformlyOn (fun n => ⇑(e n)) F atTop (closedBall 0 R) := fun R =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
      filter_upwards [eventually_ge_atTop ⌈R⌉₊,
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
        with n hn hn' z hz
      rw [mem_closedBall_zero_iff] at hz
      rw [dist_comm, dist_eq_norm]
      exact (hne n z (hz.trans ((Nat.le_ceil R).trans (Nat.cast_le.2 hn)))).1.trans_lt hn'
  obtain ⟨p', q', σ, hσ, hw, hp', hq'⟩ := exists_weak_derivatives_of_tendsto h₀ h₁ he
    fun z => (hu ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  obtain ⟨hpe, hqe⟩ := hw.ae_eq hF
  refine ⟨fun n => e (σ n), fun n => (he _).contDiff, fun R u hu' => hσ.tendsto_atTop.eventually
    (hu R u hu'), fun R => ?_, fun K hK => ?_, hF.memLp_left, hF.memLp_right,
    fun g hg hgc => ?_, fun g hg hgc => ?_⟩
  · obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
    exact ⟨M, fun n => hM _ (he _)⟩
  · exact (exists_forall_setLIntegral_both_le h₀ h₁ hK).imp
      fun C hC => ⟨hC.1, fun n => hC.2 _ (he _)⟩
  · rw [show ∫ z, g z * p z = ∫ z, g z * p' z from
      integral_congr_ae (hpe.mono fun z hz => by simp only [hz])]
    exact hp' g hg hgc
  · rw [show ∫ z, g z * q z = ∫ z, g z * q' z from
      integral_congr_ae (hqe.mono fun z hz => by simp only [hz])]
    exact hq' g hg hgc

namespace IsSmoothApproximation

variable (H : IsSmoothApproximation a v p q)
include H

/-- The limit is continuous. -/
theorem continuous : Continuous v := continuous_iff_continuousAt.2 fun z => by
  refine (((H.tendstoUniformlyOn (‖z‖ + 1)).continuousOn (Eventually.of_forall fun n =>
    (H.contDiff n).continuous.continuousOn).frequently) z ?_).continuousAt ?_
  · simp
  · exact closedBall_mem_nhds_of_mem (by simp)

/-- The difference of two approximations approximates the difference. -/
protected theorem sub {b : ℕ → ℂ → ℂ} {w r s : ℂ → ℂ} (H' : IsSmoothApproximation b w r s) :
    IsSmoothApproximation (fun n z => a n z - b n z) (fun z => v z - w z) (fun z => p z - r z)
      fun z => q z - s z := by
  have hd : ∀ n z, wirtinger (fun z => a n z - b n z) z = wirtinger (a n) z - wirtinger (b n) z ∧
      wirtingerBar (fun z => a n z - b n z) z = wirtingerBar (a n) z - wirtingerBar (b n) z :=
    fun n z => eq_wirtinger_of_fderiv_apply fun x => by
      rw [fderiv_fun_sub ((H.contDiff n).differentiable one_ne_zero z)
        ((H'.contDiff n).differentiable one_ne_zero z), sub_apply, fderiv_apply_eq (a n),
        fderiv_apply_eq (b n)]
      ring
  refine ⟨fun n => (H.contDiff n).sub (H'.contDiff n),
    fun R => (H.tendstoUniformlyOn R).sub (H'.tendstoUniformlyOn R), fun R => ?_, fun K hK => ?_,
    fun K hK => (H.memLp_left K hK).sub (H'.memLp_left K hK),
    fun K hK => (H.memLp_right K hK).sub (H'.memLp_right K hK), fun h hh hc => ?_,
    fun h hh hc => ?_⟩
  · obtain ⟨M, hM⟩ := H.exists_bound R
    obtain ⟨N, hN⟩ := H'.exists_bound R
    exact ⟨M + N, fun n z hz => (norm_sub_le _ _).trans (add_le_add (hM n z hz) (hN n z hz))⟩
  · obtain ⟨C, hC, hCa⟩ := H.energy K hK
    obtain ⟨D, hD, hDb⟩ := H'.energy K hK
    refine ⟨2 * (C + D), ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hC, hD⟩),
      fun n => ?_⟩
    have key : ∀ f g : ℂ → ℂ, Continuous f → ∫⁻ z in K, ‖f z‖ₑ ^ 2 ≤ C →
        ∫⁻ z in K, ‖g z‖ₑ ^ 2 ≤ D → ∫⁻ z in K, ‖f z - g z‖ₑ ^ 2 ≤ 2 * (C + D) :=
      fun f g hf hfC hgD => by
        refine (lintegral_mono fun z => ?_).trans ((lintegral_const_mul' 2 _
          ENNReal.ofNat_ne_top).trans_le (mul_le_mul' le_rfl ((lintegral_add_left
            (hf.measurable.enorm.pow_const 2) _).trans_le (add_le_add hfC hgD))))
        refine (pow_le_pow_left' (enorm_sub_le) 2).trans ?_
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f z‖ₑ ‖g z‖ₑ (one_le_two : (1 : ℝ) ≤ 2)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
        simpa [ENNReal.rpow_ofNat] using this
    obtain ⟨ha1, ha2⟩ := continuous_wirtinger_of_contDiff (H.contDiff n)
    exact ⟨by simpa only [(hd n _).1] using key _ _ ha1 (hCa n).1 (hDb n).1,
      by simpa only [(hd n _).2] using key _ _ ha2 (hCa n).2 (hDb n).2⟩
  all_goals
    have hint : ∀ {g : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp g 2 (volume.restrict K)) →
        Integrable fun z => h z * g z := fun {g} hg => by
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport h) fun z hz =>
        subset_tsupport h fun e => hz (by simp [e])).1 ?_
      exact (hh.restrict _).integrable_mul (hg _ hc)
    have hcont : ∀ {g : ℂ → ℂ}, Continuous g → ∀ K : Set ℂ, IsCompact K →
        MemLp g 2 (volume.restrict K) := fun {g} hg K hK => by
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
      exact MemLp.of_bound hg.aestronglyMeasurable M
        ((ae_restrict_mem hK.measurableSet).mono hM)
  · simp only [(hd _ _).1, mul_sub]
    have e : ∀ n, ∫ z, (h z * wirtinger (a n) z - h z * wirtinger (b n) z) =
        (∫ z, h z * wirtinger (a n) z) - ∫ z, h z * wirtinger (b n) z := fun n => integral_sub
      (hint (hcont (continuous_wirtinger_of_contDiff (H.contDiff n)).1))
      (hint (hcont (continuous_wirtinger_of_contDiff (H'.contDiff n)).1))
    simp only [e]
    rw [integral_sub (hint H.memLp_left) (hint H'.memLp_left)]
    exact (H.tendsto_left h hh hc).sub (H'.tendsto_left h hh hc)
  · simp only [(hd _ _).2, mul_sub]
    have e : ∀ n, ∫ z, (h z * wirtingerBar (a n) z - h z * wirtingerBar (b n) z) =
        (∫ z, h z * wirtingerBar (a n) z) - ∫ z, h z * wirtingerBar (b n) z := fun n => integral_sub
      (hint (hcont (continuous_wirtinger_of_contDiff (H.contDiff n)).2))
      (hint (hcont (continuous_wirtinger_of_contDiff (H'.contDiff n)).2))
    simp only [e]
    rw [integral_sub (hint H.memLp_right) (hint H'.memLp_right)]
    exact (H.tendsto_right h hh hc).sub (H'.tendsto_right h hh hc)

omit H in
/-- Uniform convergence of a bounded coefficient times weak convergence. -/
private theorem tendsto_integral_mul_aux {A : ℂ → ℂ} {φ r : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (ha : ∀ n, Continuous (a n)) (hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (v z)))
    (hv : Continuous v) (hA : Continuous A) {M : ℝ} (hM : ∀ w, ‖A w‖ ≤ M) {S : Set ℂ}
    (hS : MeasurableSet S) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hg : ∀ n, Continuous (g n))
    (hE : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ∫⁻ z in tsupport φ, ‖g n z‖ₑ ^ 2 ≤ C)
    (hweak : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * g n z) atTop (𝓝 (∫ z, h z * r z))) :
    Tendsto (fun n => ∫ z, S.indicator (fun z => φ z * A (a n z)) z * g n z) atTop
      (𝓝 (∫ z, S.indicator (fun z => φ z * A (v z)) z * r z)) := by
  obtain ⟨C, hC, hgC⟩ := hE
  have hlimf : Tendsto (fun n => ∫ z, φ z * S.indicator (fun z => A (a n z) - A (v z)) z * g n z)
      atTop (𝓝 0) := by
    refine tendsto_integral_coeff_mul hφ hc (b := M + M)
      (fun n => (((hA.comp (ha n)).sub (hA.comp hv)).aestronglyMeasurable).indicator hS)
      (fun n => Eventually.of_forall fun z => (norm_indicator_le_norm_self _ _).trans
        ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))))
      (Eventually.of_forall fun z => ?_) (fun n => (hg n).aestronglyMeasurable) hC hgC
    by_cases hz : z ∈ S
    · simpa [hz] using tendsto_sub_nhds_zero_iff.2 ((hA.tendsto _).comp (hlim z))
    · simp [hz]
  have hh : MemLp (S.indicator fun z => φ z * A (v z)) 2 volume :=
    ((hφ.mul (hA.comp hv)).memLp_of_hasCompactSupport hc.mul_right).indicator hS
  have hhc : HasCompactSupport (S.indicator fun z => φ z * A (v z)) :=
    hc.mono' fun z hz => subset_tsupport φ fun e => hz (by simp [indicator, e])
  have h := hlimf.add (hweak _ hh hhc)
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have hi : ∀ u : ℂ → ℂ, Continuous u →
      Integrable fun z => S.indicator (fun z => φ z * u z) z * g n z := fun u hu => by
    have e : (fun z => S.indicator (fun z => φ z * u z) z * g n z) =
        S.indicator fun z => φ z * u z * g n z := funext fun z => (indicator_mul_left _ _ _).symm
    rw [e]
    exact (((hφ.mul hu).mul (hg n)).integrable_of_hasCompactSupport
      hc.mul_right.mul_right).indicator hS
  have hi' : Integrable fun z =>
      φ z * S.indicator (fun z => A (a n z) - A (v z)) z * g n z := by
    refine (hi _ ((hA.comp (ha n)).sub (hA.comp hv))).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S <;> simp [hz]
  rw [← integral_add hi' (hi (fun z => A (v z)) (hA.comp hv))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ S
  · simp [hz]; ring
  · simp [hz]

/-- **The chain rule, cut off outside an open set.**  The outer function `Ψ` has bounded
derivative and vanishes near the values taken on the frontier of `U`. -/
theorem integral_indicator_comp {Ψ : ℂ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) {M : ℝ}
    (hM : ∀ w, ‖wirtinger Ψ w‖ ≤ M ∧ ‖wirtingerBar Ψ w‖ ≤ M) {U : Set ℂ} (hU : IsOpen U)
    (hΨ0 : ∀ z ∈ frontier U, Ψ =ᶠ[𝓝 (v z)] 0) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ z, U.indicator (fun z => Ψ (v z)) z * wirtinger φ z = -∫ z, U.indicator (fun z =>
        wirtinger Ψ (v z) * p z + wirtingerBar Ψ (v z) * conj (q z)) z * φ z ∧
      ∫ z, U.indicator (fun z => Ψ (v z)) z * wirtingerBar φ z = -∫ z, U.indicator (fun z =>
        wirtinger Ψ (v z) * q z + wirtingerBar Ψ (v z) * conj (p z)) z * φ z := by
  obtain ⟨hΨ1, hΨ2⟩ := continuous_wirtinger_of_contDiff hΨ
  have hv : Continuous v := H.continuous
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (v z)) := fun z =>
    (H.tendstoUniformlyOn ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  -- for large `n` the cut off composite with the test function is `C¹`
  have hZ : IsOpen (interior {w | Ψ w = 0}) := isOpen_interior
  have hev : ∀ᶠ n in atTop, ∀ z ∉ U,
      (fun z => U.indicator (fun z => Ψ (a n z) * φ z) z) =ᶠ[𝓝 z] 0 := by
    have hT : IsCompact (v '' (tsupport φ ∩ frontier U)) :=
      (hc.inter_right isClosed_frontier).image hv
    obtain ⟨δ, hδ, hδZ⟩ := hT.exists_thickening_subset_open hZ (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hΨ0 z hz.2))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (H.tendstoUniformlyOn R) δ hδ] with n hn z hz
    by_cases hzφ : z ∈ tsupport φ
    · by_cases hzf : z ∈ frontier U
      · have : a n z ∈ interior {w | Ψ w = 0} := hδZ (mem_thickening_iff.2
          ⟨v z, ⟨z, ⟨hzφ, hzf⟩, rfl⟩, by rw [dist_comm]; exact hn z (hR hzφ)⟩)
        filter_upwards [(H.contDiff n).continuous.continuousAt.preimage_mem_nhds
          (hZ.mem_nhds this)] with x hx
        have hx0 : Ψ (a n x) = 0 :=
          interior_subset (s := {w | Ψ w = 0}) (show a n x ∈ interior {w | Ψ w = 0} from hx)
        simp [indicator, hx0]
      · have : z ∉ closure U := fun h => hzf ⟨h, by rwa [hU.interior_eq]⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with x hx
        rw [indicator_of_notMem fun h => hx (subset_closure h)]
        rfl
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzφ] with x hx
      simp [indicator, hx]
  have hstep : ∀ᶠ n in atTop,
      ((∫ z, U.indicator (fun z => Ψ (a n z)) z * wirtinger φ z) +
        ((∫ z, U.indicator (fun z => φ z * wirtinger Ψ (a n z)) z * wirtinger (a n) z) +
          ∫ z, U.indicator (fun z => φ z * wirtingerBar Ψ (a n z)) z *
            conj (wirtingerBar (a n) z)) = 0) ∧
      ((∫ z, U.indicator (fun z => Ψ (a n z)) z * wirtingerBar φ z) +
        ((∫ z, U.indicator (fun z => φ z * wirtinger Ψ (a n z)) z * wirtingerBar (a n) z) +
          ∫ z, U.indicator (fun z => φ z * wirtingerBar Ψ (a n z)) z *
            conj (wirtinger (a n) z)) = 0) := by
    filter_upwards [hev] with n hn
    have hac := H.contDiff n
    obtain ⟨hd1, hd2⟩ := continuous_wirtinger_of_contDiff hac
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    set h : ℂ → ℂ := fun z => U.indicator (fun z => Ψ (a n z) * φ z) z with hh
    have hin : ∀ z ∈ U, h =ᶠ[𝓝 z] fun z => Ψ (a n z) * φ z := fun z hz => by
      filter_upwards [hU.mem_nhds hz] with x hx
      simp [hh, hx]
    have hC1 : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ U
      · exact (((hΨ.comp hac).mul hφ1).contDiffAt).congr_of_eventuallyEq (hin z hz)
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hn z hz)
    have hcs : HasCompactSupport h := hc.mono' fun z hz => subset_tsupport φ fun e => hz (by
      simp [hh, indicator, e])
    obtain ⟨i1, i2⟩ := integral_wirtinger_eq_zero hC1 hcs
    have hd : ∀ z,
        wirtinger h z = U.indicator (fun z => Ψ (a n z)) z * wirtinger φ z +
          (U.indicator (fun z => φ z * wirtinger Ψ (a n z)) z * wirtinger (a n) z +
            U.indicator (fun z => φ z * wirtingerBar Ψ (a n z)) z *
              conj (wirtingerBar (a n) z)) ∧
        wirtingerBar h z = U.indicator (fun z => Ψ (a n z)) z * wirtingerBar φ z +
          (U.indicator (fun z => φ z * wirtinger Ψ (a n z)) z * wirtingerBar (a n) z +
            U.indicator (fun z => φ z * wirtingerBar Ψ (a n z)) z *
              conj (wirtinger (a n) z)) := fun z => by
      by_cases hz : z ∈ U
      · obtain ⟨e1, e2⟩ := wirtinger_congr (hin z hz)
        have hda := hac.differentiable one_ne_zero z
        have hdΨ := hΨ.differentiable one_ne_zero (a n z)
        obtain ⟨m1, m2⟩ := wirtinger_mul (f := Ψ ∘ a n) (g := φ) (hdΨ.comp z hda)
          (hφ1.differentiable one_ne_zero z)
        obtain ⟨c1, c2⟩ := wirtinger_comp hdΨ hda
        simp only [comp_apply] at m1 m2
        rw [e1, e2, m1, m2, c1, c2]
        simp only [indicator_of_mem hz]
        constructor <;> ring
      · obtain ⟨e1, e2⟩ := wirtinger_congr (hn z hz)
        rw [e1, e2]
        simp [indicator_of_notMem hz, wirtinger, wirtingerBar]
    have hi : ∀ f g : ℂ → ℂ, Continuous f → Continuous g →
        (HasCompactSupport f ∨ HasCompactSupport g) →
        Integrable fun z => U.indicator f z * g z := fun f g hf hg hfg => by
      have e : (fun z => U.indicator f z * g z) = U.indicator fun z => f z * g z :=
        funext fun z => (indicator_mul_left _ _ _).symm
      rw [e]
      refine ((hf.mul hg).integrable_of_hasCompactSupport ?_).indicator hU.measurableSet
      exact hfg.elim (fun h => h.mul_right) fun h => h.mul_left
    have hcΨ : ∀ {w : ℂ → ℂ}, Continuous w → Continuous fun z => φ z * w (a n z) :=
      fun hw => hφ.continuous.mul (hw.comp hac.continuous)
    have hsφ : ∀ w : ℂ → ℂ, HasCompactSupport fun z => φ z * w (a n z) := fun w => hc.mul_right
    refine ⟨?_, ?_⟩
    · rw [← i1, funext fun z => (hd z).1,
        integral_add (hi (fun z => Ψ (a n z)) _ (hΨ.continuous.comp hac.continuous) (contDiff_wirtinger hφ).1.continuous
          (Or.inr (hasCompactSupport_wirtinger hc).1)),
        integral_add (hi _ _ (hcΨ hΨ1) hd1 (Or.inl (hsφ _)))
          (hi _ (fun z => conj (wirtingerBar (a n) z)) (hcΨ hΨ2) (continuous_conj.comp hd2)
          (Or.inl (hsφ _)))]
      exact (hi _ _ (hcΨ hΨ1) hd1 (Or.inl (hsφ _))).add
        (hi _ (fun z => conj (wirtingerBar (a n) z)) (hcΨ hΨ2) (continuous_conj.comp hd2)
          (Or.inl (hsφ _)))
    · rw [← i2, funext fun z => (hd z).2,
        integral_add (hi (fun z => Ψ (a n z)) _ (hΨ.continuous.comp hac.continuous) (contDiff_wirtinger hφ).2.continuous
          (Or.inr (hasCompactSupport_wirtinger hc).2)),
        integral_add (hi _ _ (hcΨ hΨ1) hd2 (Or.inl (hsφ _)))
          (hi _ (fun z => conj (wirtinger (a n) z)) (hcΨ hΨ2) (continuous_conj.comp hd1)
          (Or.inl (hsφ _)))]
      exact (hi _ _ (hcΨ hΨ1) hd2 (Or.inl (hsφ _))).add
        (hi _ (fun z => conj (wirtinger (a n) z)) (hcΨ hΨ2) (continuous_conj.comp hd1)
          (Or.inl (hsφ _)))
  -- pass to the limit
  obtain ⟨C, hC, hCe⟩ := H.energy _ hc
  have hconj : ∀ {g : ℕ → ℂ → ℂ} {r : ℂ → ℂ}, (∀ h : ℂ → ℂ, MemLp h 2 volume →
      HasCompactSupport h → Tendsto (fun n => ∫ z, h z * g n z) atTop (𝓝 (∫ z, h z * r z))) →
      ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
        Tendsto (fun n => ∫ z, h z * conj (g n z)) atTop (𝓝 (∫ z, h z * conj (r z))) :=
    fun {g r} hg h hh hhc => by
      have := (continuous_conj.tendsto _).comp (hg (fun z => conj (h z))
        ((conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hh) (hhc.comp_left (map_zero _)))
      simpa only [comp_def, ← integral_conj, map_mul, conj_conj] using this
  obtain ⟨B, hB⟩ := H.exists_bound R
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    hΨ.continuous.continuousOn
  have hfirst : ∀ w : ℂ → ℂ, Continuous w → tsupport w ⊆ tsupport φ →
      Tendsto (fun n => ∫ z, U.indicator (fun z => Ψ (a n z)) z * w z) atTop
        (𝓝 (∫ z, U.indicator (fun z => Ψ (v z)) z * w z)) := fun w hw hwφ => by
    have hwc : HasCompactSupport w := hc.mono' fun z hz => hwφ (subset_tsupport w hz)
    refine tendsto_integral_of_dominated_convergence (fun z => N * ‖w z‖)
      (fun n => ((hΨ.continuous.comp (H.contDiff n).continuous).aestronglyMeasurable.indicator
        hU.measurableSet).mul hw.aestronglyMeasurable)
      ((hw.integrable_of_hasCompactSupport hwc).norm.const_mul N)
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ tsupport w
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_indicator_le_norm_self _ _).trans ?_)
          (norm_nonneg _)
        exact hN _ (mem_closedBall_zero_iff.2 (hB n z (mem_closedBall_zero_iff.1 (hR (hwφ hz)))))
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · refine Tendsto.mul_const _ ?_
      by_cases hz : z ∈ U
      · simpa [hz, comp_def] using (hΨ.continuous.tendsto _).comp (hlim z)
      · simp [hz]
  have hsub : tsupport (wirtinger φ) ⊆ tsupport φ ∧ tsupport (wirtingerBar φ) ⊆ tsupport φ :=
    ⟨closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).1)
      (isClosed_tsupport φ),
    closure_minimal (fun z hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).2)
      (isClosed_tsupport φ)⟩
  have hac := fun n => (H.contDiff n).continuous
  have hd := fun n => continuous_wirtinger_of_contDiff (H.contDiff n)
  have hEc : ∀ n, ∫⁻ z in tsupport φ, ‖conj (wirtinger (a n) z)‖ₑ ^ 2 ≤ C ∧
      ∫⁻ z in tsupport φ, ‖conj (wirtingerBar (a n) z)‖ₑ ^ 2 ≤ C := fun n => by
    simpa only [RCLike.enorm_conj] using hCe n
  have L1 := (hfirst _ (contDiff_wirtinger hφ).1.continuous hsub.1).add
    ((tendsto_integral_mul_aux hac hlim hv hΨ1 (fun w => (hM w).1) hU.measurableSet hφ.continuous
      hc (fun n => (hd n).1) ⟨C, hC, fun n => (hCe n).1⟩ H.tendsto_left).add
    (tendsto_integral_mul_aux hac hlim hv hΨ2 (fun w => (hM w).2) hU.measurableSet hφ.continuous
      hc (fun n => continuous_conj.comp (hd n).2) ⟨C, hC, fun n => (hEc n).2⟩
      (hconj H.tendsto_right)))
  have L2 := (hfirst _ (contDiff_wirtinger hφ).2.continuous hsub.2).add
    ((tendsto_integral_mul_aux hac hlim hv hΨ1 (fun w => (hM w).1) hU.measurableSet hφ.continuous
      hc (fun n => (hd n).2) ⟨C, hC, fun n => (hCe n).2⟩ H.tendsto_right).add
    (tendsto_integral_mul_aux hac hlim hv hΨ2 (fun w => (hM w).2) hU.measurableSet hφ.continuous
      hc (fun n => continuous_conj.comp (hd n).1) ⟨C, hC, fun n => (hEc n).1⟩
      (hconj H.tendsto_left)))
  have hint : ∀ {A r : ℂ → ℂ}, Continuous A →
      (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      Integrable fun z => U.indicator (fun z => φ z * A (v z)) z * r z := fun {A r} hA hr => by
    have e : (fun z => U.indicator (fun z => φ z * A (v z)) z * r z) =
        U.indicator fun z => φ z * A (v z) * r z := funext fun z => (indicator_mul_left _ _ _).symm
    rw [e]
    exact (memLp_continuous_mul (hφ.continuous.mul (hA.comp hv)) hc.mul_right hr).2.indicator
      hU.measurableSet
  have hrc : ∀ {r : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      ∀ K : Set ℂ, IsCompact K → MemLp (fun z => conj (r z)) 2 (volume.restrict K) :=
    fun hr K hK => (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hr K hK)
  refine ⟨?_, ?_⟩
  · have e := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hstep.mono fun n hn => hn.1.symm)) L1
    rw [← integral_add (hint hΨ1 H.memLp_left) (hint hΨ2 (hrc H.memLp_right))] at e
    refine (eq_neg_of_add_eq_zero_left e.symm).trans (congrArg Neg.neg
      (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    by_cases hz : z ∈ U
    · simp [hz]; ring
    · simp [hz]
  · have e := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hstep.mono fun n hn => hn.2.symm)) L2
    rw [← integral_add (hint hΨ1 H.memLp_right) (hint hΨ2 (hrc H.memLp_left))] at e
    refine (eq_neg_of_add_eq_zero_left e.symm).trans (congrArg Neg.neg
      (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    by_cases hz : z ∈ U
    · simp [hz]; ring
    · simp [hz]

/-- **The chain rule.**  An outer function with bounded derivative may be composed. -/
theorem hasWeakWirtinger_comp {Ψ : ℂ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) {M : ℝ}
    (hM : ∀ w, ‖wirtinger Ψ w‖ ≤ M ∧ ‖wirtingerBar Ψ w‖ ≤ M) :
    HasWeakWirtinger (fun z => Ψ (v z))
      (fun z => wirtinger Ψ (v z) * p z + wirtingerBar Ψ (v z) * conj (q z))
      fun z => wirtinger Ψ (v z) * q z + wirtingerBar Ψ (v z) * conj (p z) := by
  obtain ⟨hΨ1, hΨ2⟩ := continuous_wirtinger_of_contDiff hΨ
  have hv := H.continuous
  have hmul : ∀ {A r : ℂ → ℂ}, Continuous A → (∀ w, ‖A w‖ ≤ M) → ∀ {K : Set ℂ},
      MemLp r 2 (volume.restrict K) → MemLp (fun z => A (v z) * r z) 2 (volume.restrict K) :=
    fun {A r} hA hAM K hr => hr.of_le_mul (c := M)
      ((hA.comp hv).aestronglyMeasurable.restrict.mul hr.1)
      (Eventually.of_forall fun z => by rw [norm_mul]; gcongr; exact hAM _)
  refine ⟨fun K hK => (hmul hΨ1 (fun w => (hM w).1) (H.memLp_left K hK)).add
      (hmul hΨ2 (fun w => (hM w).2) ((conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (H.memLp_right K hK))),
    fun K hK => (hmul hΨ1 (fun w => (hM w).1) (H.memLp_right K hK)).add
      (hmul hΨ2 (fun w => (hM w).2) ((conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (H.memLp_left K hK))),
    fun φ hφ hc => ?_, fun φ hφ hc => ?_⟩
  · simpa using (H.integral_indicator_comp hΨ hM isOpen_univ (by simp) hφ hc).1
  · simpa using (H.integral_indicator_comp hΨ hM isOpen_univ (by simp) hφ hc).2

/-- The limit has the weak derivatives. -/
theorem hasWeakWirtinger : HasWeakWirtinger v p q := by
  have hd : ∀ w : ℂ, wirtinger id w = 1 ∧ wirtingerBar id w = 0 := fun w => by
    simpa using wirtinger_of_differentiableAt (differentiableAt_id (x := w))
  simpa [hd] using H.hasWeakWirtinger_comp (Ψ := id) contDiff_id (M := 1)
    fun w => by simp [hd w]

end IsSmoothApproximation

end MeasurableRiemann
