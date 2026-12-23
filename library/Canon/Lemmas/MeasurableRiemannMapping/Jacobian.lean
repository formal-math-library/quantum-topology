/-
Weak continuity of the Jacobian and closure of quasiconformal normalised maps under limits.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Limit
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Weak continuity of the Jacobian

Let `C¹` maps `a n` converge pointwise and locally boundedly to `F`, with derivatives bounded in
`L²` on compact sets and weakly convergent to `p` and `q`.  Against a test function the Jacobian
`|∂a n|² - |∂̄a n|²` is linear in the derivatives after an integration by parts, so it converges
to `|p|² - |q|²`.  As the `L²` norm can only drop in a weak limit, `‖∂̄a n‖ ≤ κ ‖∂a n‖` gives
`‖q‖ ≤ κ ‖p‖`: locally uniform limits of maps of dilatation at most `κ` solve Beltrami equations
with coefficients of length at most `κ`.

## Main results

* `MeasurableRiemann.integral_mul_jacobian_pairing`: the integration by parts.
* `MeasurableRiemann.tendsto_integral_mul_jacobian`: weak continuity of the Jacobian.
* `MeasurableRiemann.ae_norm_le_mul_of_tendsto`: the dilatation of a limit.
* `MeasurableRiemann.exists_coefficient_of_tendsto`: limits of normalised maps are solutions.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {a : ℕ → ℂ → ℂ} {F p q : ℂ → ℂ}

/-- The derivatives of a `C¹` function are continuous. -/
theorem continuous_wirtinger_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (wirtinger f) ∧ Continuous (wirtingerBar f) := by
  simpa using continuousOn_wirtinger isOpen_univ hf.contDiffOn

/-- A continuous function with compact support times a function square integrable on compact
sets is square integrable and integrable. -/
theorem memLp_continuous_mul {w g : ℂ → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hg : ∀ K : Set ℂ, IsCompact K → MemLp g 2 (volume.restrict K)) :
    MemLp (fun z => w z * g z) 2 volume ∧ Integrable (fun z => w z * g z) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hw
  have h0 : ∀ z ∉ tsupport w, w z * g z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hres : MemLp (fun z => w z * g z) 2 (volume.restrict (tsupport w)) :=
    (hg _ hc).of_le_mul (c := M) (hw.aestronglyMeasurable.mul (hg _ hc).1)
      (ae_of_all _ fun z => by rw [norm_mul]; gcongr; exact hM z)
  have he : (tsupport w).indicator (fun z => w z * g z) = fun z => w z * g z :=
    indicator_eq_self.2 fun z hz => by_contra fun h => hz (h0 z h)
  refine ⟨he ▸ (memLp_indicator_iff_restrict hc.measurableSet).2 hres, ?_⟩
  have : IsFiniteMeasure (volume.restrict (tsupport w)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  exact he ▸ (integrable_indicator_iff hc.measurableSet).2 (hres.integrable one_le_two)

/-- The Jacobian pairing of two `C¹` maps, integrated by parts against a test function. -/
theorem integral_mul_jacobian_pairing {f g w : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    (∫ z, w z * (wirtinger f z * conj (wirtinger g z) -
        wirtingerBar f z * conj (wirtingerBar g z))) =
      -∫ z, conj (g z) * (wirtingerBar w z * wirtinger f z - wirtinger w z * wirtingerBar f z) := by
  have hgc : ContDiff ℝ 1 fun z => conj (g z) := conjCLE.contDiff.comp hg
  have hb : ContDiff ℝ 1 fun z => conj (g z) * w z := hgc.mul hw
  have h := integral_wirtinger_mul_sub_eq_zero isOpen_univ hf.contDiffOn hb hc.mul_left
    (subset_univ _)
  obtain ⟨hf1, hf2⟩ := continuous_wirtinger_of_contDiff hf
  obtain ⟨hg1, hg2⟩ := continuous_wirtinger_of_contDiff hg
  obtain ⟨hw1, hw2⟩ := continuous_wirtinger_of_contDiff hw
  have hd : ∀ z, wirtinger (fun z => conj (g z) * w z) z =
        conj (wirtingerBar g z) * w z + conj (g z) * wirtinger w z ∧
      wirtingerBar (fun z => conj (g z) * w z) z =
        conj (wirtinger g z) * w z + conj (g z) * wirtingerBar w z := fun z => by
    obtain ⟨c1, c2⟩ := wirtinger_conj (hg.differentiable one_ne_zero z)
    obtain ⟨m1, m2⟩ := wirtinger_mul (hgc.differentiable one_ne_zero z)
      (hw.differentiable one_ne_zero z)
    exact ⟨by rw [m1, c1], by rw [m2, c2]⟩
  have h1 : Integrable fun z => w z * (wirtinger f z * conj (wirtinger g z) -
      wirtingerBar f z * conj (wirtingerBar g z)) :=
    (hw.continuous.mul ((hf1.mul (continuous_conj.comp hg1)).sub
      (hf2.mul (continuous_conj.comp hg2)))).integrable_of_hasCompactSupport hc.mul_right
  have h2 : Integrable fun z => conj (g z) *
      (wirtingerBar w z * wirtinger f z - wirtinger w z * wirtingerBar f z) := by
    refine (hgc.continuous.mul ((hw2.mul hf1).sub (hw1.mul hf2))).integrable_of_hasCompactSupport
      (hc.mono' fun z hz => by_contra fun hzs => hz ?_)
    simp [(wirtinger_of_notMem_tsupport hzs).1, (wirtinger_of_notMem_tsupport hzs).2]
  rw [eq_neg_iff_add_eq_zero, ← integral_add h1 h2]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) h
  simp only [(hd z).1, (hd z).2]
  ring

/-- The weak convergence of one derivative, against a conjugated one, tends to a square. -/
theorem tendsto_integral_mul_conj {g : ℕ → ℂ → ℂ} {r : ℂ → ℂ} {w : ℂ → ℂ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hr : ∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K))
    (hlim : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * g n z) atTop (𝓝 (∫ z, h z * r z))) :
    Tendsto (fun n => ∫ z, w z * r z * conj (g n z)) atTop (𝓝 (∫ z, w z * r z * conj (r z))) := by
  have hw' : Continuous fun z => conj (w z) := continuous_conj.comp hw
  have hc' : HasCompactSupport fun z => conj (w z) := hc.comp_left (map_zero _)
  have hrc : ∀ K : Set ℂ, IsCompact K → MemLp (fun z => conj (r z)) 2 (volume.restrict K) :=
    fun K hK => (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hr K hK)
  have h := (continuous_conj.tendsto _).comp
    (hlim _ (memLp_continuous_mul hw' hc' hrc).1 hc'.mul_right)
  simp only [comp_def, ← integral_conj, map_mul, conj_conj] at h
  exact h

/-- **Weak continuity of the Jacobian.** -/
theorem tendsto_integral_mul_jacobian (ha : ∀ n, ContDiff ℝ 1 (a n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖a n z‖ ≤ M)
    (hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (F z))) (hF : Continuous F)
    (hE : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n,
      ∫⁻ z in K, ‖wirtinger (a n) z‖ₑ ^ 2 ≤ C ∧ ∫⁻ z in K, ‖wirtingerBar (a n) z‖ₑ ^ 2 ≤ C)
    (hp : ∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K))
    (hq : ∀ K : Set ℂ, IsCompact K → MemLp q 2 (volume.restrict K))
    (hplim : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * wirtinger (a n) z) atTop (𝓝 (∫ z, h z * p z)))
    (hqlim : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * wirtingerBar (a n) z) atTop (𝓝 (∫ z, h z * q z)))
    {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Tendsto (fun n => ∫ z, w z * (wirtinger (a n) z * conj (wirtinger (a n) z) -
        wirtingerBar (a n) z * conj (wirtingerBar (a n) z))) atTop
      (𝓝 (∫ z, w z * (p z * conj (p z) - q z * conj (q z)))) := by
  have hw0 : Continuous w := hw.continuous
  have hd := fun n => continuous_wirtinger_of_contDiff (ha n)
  obtain ⟨hw1, hw2⟩ := continuous_wirtinger_of_contDiff (hw.of_le (by simp))
  obtain ⟨hc1, hc2⟩ := hasCompactSupport_wirtinger hc
  set T : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ := fun b u v =>
    (∫ z, conj (b z) * (wirtingerBar w z * u z)) - ∫ z, conj (b z) * (wirtinger w z * v z) with hT
  have hint : ∀ b u v : ℂ → ℂ, Continuous b →
      (∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) →
      (∀ K : Set ℂ, IsCompact K → MemLp v 2 (volume.restrict K)) →
      ∫ z, conj (b z) * (wirtingerBar w z * u z - wirtinger w z * v z) = T b u v :=
    fun b u v hb hu hv => by
      have i1 := (memLp_continuous_mul ((continuous_conj.comp hb).mul hw2) hc2.mul_left hu).2
      have i2 := (memLp_continuous_mul ((continuous_conj.comp hb).mul hw1) hc1.mul_left hv).2
      simp only [Pi.mul_apply, comp_def, mul_assoc] at i1 i2
      simp only [hT]
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hcont : ∀ {g : ℂ → ℂ}, Continuous g → ∀ K : Set ℂ, IsCompact K →
      MemLp g 2 (volume.restrict K) := fun hg K hK => by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable M
      ((ae_restrict_mem hK.measurableSet).mono hM)
  -- the first index to infinity
  have hpair : ∀ m, (∫ z, w z * p z * conj (wirtinger (a m) z)) -
      ∫ z, w z * q z * conj (wirtingerBar (a m) z) = -T (a m) p q := by
    intro m
    have ht : ∀ {g : ℂ → ℂ}, Continuous g → MemLp (fun z => w z * conj (g z)) 2 volume := fun hg =>
      (hw0.mul (continuous_conj.comp hg)).memLp_of_hasCompactSupport hc.mul_right
    have hL := (hplim _ (ht (hd m).1) hc.mul_right).sub (hqlim _ (ht (hd m).2) hc.mul_right)
    have hb := continuous_conj.comp (ha m).continuous
    have hR := ((hplim _ ((hb.mul hw2).memLp_of_hasCompactSupport hc2.mul_left) hc2.mul_left).sub
      (hqlim _ ((hb.mul hw1).memLp_of_hasCompactSupport hc1.mul_left) hc1.mul_left)).neg
    simp only [Pi.mul_apply, comp_def] at hR
    have := tendsto_nhds_unique (hL.congr fun n => ?_) hR
    · simpa only [hT, mul_assoc, mul_left_comm (p _), mul_comm (p _), mul_comm (q _),
        mul_left_comm (q _)] using this
    · have hi : ∀ v g : ℂ → ℂ, Continuous v → HasCompactSupport v → Continuous g →
          Integrable fun z => v z * g z := fun v g hv hvc hg =>
        (hv.mul hg).integrable_of_hasCompactSupport hvc.mul_right
      rw [← integral_sub
          (hi (fun z => w z * conj (wirtinger (a m) z)) (wirtinger (a n))
            (hw0.mul (continuous_conj.comp (hd m).1)) hc.mul_right (hd n).1)
          (hi (fun z => w z * conj (wirtingerBar (a m) z)) (wirtingerBar (a n))
            (hw0.mul (continuous_conj.comp (hd m).2)) hc.mul_right (hd n).2),
        ← integral_sub
          (hi (fun z => conj (a m z) * wirtingerBar w z) (wirtinger (a n))
            (hb.mul hw2) hc2.mul_left (hd n).1)
          (hi (fun z => conj (a m z) * wirtinger w z) (wirtingerBar (a n))
            (hb.mul hw1) hc1.mul_left (hd n).2)]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => by ring))
        ((integral_mul_jacobian_pairing (ha n) (ha m) (hw.of_le (by simp)) hc).trans
          (congrArg _ ?_))
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
  -- the second index to infinity
  have hb : ∀ v u : ℂ → ℂ, Continuous v → HasCompactSupport v →
      (∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) →
      Tendsto (fun n => ∫ z, conj (a n z) * (v z * u z)) atTop
        (𝓝 (∫ z, conj (F z) * (v z * u z))) := fun v u hv hvc hu =>
    tendsto_integral_mul_of_bounded (fun n => continuous_conj.comp (ha n).continuous)
      (fun R => (hbd R).imp fun M hM n z hz => (RCLike.norm_conj (a n z)).trans_le (hM n z hz))
      (fun z => (continuous_conj.tendsto _).comp (hlim z)) (memLp_continuous_mul hv hvc hu).2 hvc
      fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have i1 : Integrable fun z => w z * p z * conj (p z) := by
    have h := MemLp.integrable_mul (p := 2) (q := 2)
      ((memLp_continuous_mul hw0 hc hp).1.restrict (tsupport w))
      (((conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hp _ hc)))
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport w) fun z hz =>
      subset_tsupport w fun h => hz (by simp [h])).1 ?_
    exact h
  have i2 : Integrable fun z => w z * q z * conj (q z) := by
    have h := MemLp.integrable_mul (p := 2) (q := 2)
      ((memLp_continuous_mul hw0 hc hq).1.restrict (tsupport w))
      (((conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hq _ hc)))
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport w) fun z hz =>
      subset_tsupport w fun h => hz (by simp [h])).1 ?_
    exact h
  have hS : (∫ z, w z * (p z * conj (p z) - q z * conj (q z))) = -T F p q := by
    simp only [mul_sub, ← mul_assoc]
    rw [integral_sub i1 i2]
    refine tendsto_nhds_unique
      ((tendsto_integral_mul_conj hw0 hc hp hplim).sub (tendsto_integral_mul_conj hw0 hc hq hqlim))
      ((((hb _ p hw2 hc2 hp).sub (hb _ q hw1 hc1 hq)).neg).congr fun m => (hpair m).symm)
  -- the diagonal
  rw [hS]
  have hdiag : ∀ n, ∫ z, w z * (wirtinger (a n) z * conj (wirtinger (a n) z) -
      wirtingerBar (a n) z * conj (wirtingerBar (a n) z)) =
      -T (a n) (wirtinger (a n)) (wirtingerBar (a n)) := fun n => by
    rw [integral_mul_jacobian_pairing (ha n) (ha n) (hw.of_le (by simp)) hc,
      hint _ _ _ (ha n).continuous (hcont (hd n).1) (hcont (hd n).2)]
  simp only [hdiag]
  refine Tendsto.neg ?_
  have hmain : ∀ (v : ℂ → ℂ) (g : ℕ → ℂ → ℂ) (r : ℂ → ℂ), Continuous v → HasCompactSupport v →
      (∀ n, Continuous (g n)) →
      (∀ K : Set ℂ, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ∫⁻ z in K, ‖g n z‖ₑ ^ 2 ≤ C) →
      (∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
        Tendsto (fun n => ∫ z, h z * g n z) atTop (𝓝 (∫ z, h z * r z))) →
      Tendsto (fun n => ∫ z, conj (a n z) * (v z * g n z)) atTop
        (𝓝 (∫ z, conj (F z) * (v z * r z))) := fun v g r hv hvc hg hgE hglim => by
    obtain ⟨R, hR⟩ := hvc.isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := hbd R
    obtain ⟨M', hM'⟩ := hvc.exists_bound_of_continuousOn hF.continuousOn
    obtain ⟨C, hC, hCn⟩ := hgE _ hvc
    set ν : ℕ → ℂ → ℂ := fun n => (tsupport v).indicator fun z => conj (a n z) - conj (F z)
    have hν : ∀ n, AEStronglyMeasurable (ν n) volume := fun n =>
      (((continuous_conj.comp (ha n).continuous).sub
        (continuous_conj.comp hF)).aestronglyMeasurable).indicator hvc.measurableSet
    have hz : ∀ z ∈ tsupport v, ∀ n, ν n z = conj (a n z) - conj (F z) := fun z hz n =>
      indicator_of_mem hz _
    have h1 := tendsto_integral_coeff_mul (ν := ν) (g := g) (b := |M| + |M'|) hv hvc hν
      (fun n => ae_of_all _ fun z => by
        by_cases h : z ∈ tsupport v
        · rw [hz z h, ← map_sub, RCLike.norm_conj]
          exact (norm_sub_le _ _).trans (add_le_add ((hM n z (hR z h)).trans (le_abs_self _))
            ((hM' z h).trans (le_abs_self _)))
        · rw [show ν n z = 0 from indicator_of_notMem h _, norm_zero]; positivity)
      (ae_of_all _ fun z => by
        by_cases h : z ∈ tsupport v
        · simp only [hz z h]
          exact tendsto_sub_nhds_zero_iff.2 ((continuous_conj.tendsto _).comp (hlim z))
        · simp [ν, indicator_of_notMem h])
      (fun n => (hg n).aestronglyMeasurable) hC hCn
    have h2 := hglim _ (((continuous_conj.comp hF).mul hv).memLp_of_hasCompactSupport
      hvc.mul_left) hvc.mul_left
    have h3 := h1.add h2
    rw [zero_add] at h3
    simp only [Pi.mul_apply, comp_def, mul_assoc] at h3
    refine h3.congr fun n => ?_
    have j1 : Integrable fun z => v z * (ν n z * g n z) := by
      refine ((hv.mul (((continuous_conj.comp (ha n).continuous).sub
        (continuous_conj.comp hF)).mul (hg n))).integrable_of_hasCompactSupport
          hvc.mul_right).congr (ae_of_all _ fun z => ?_)
      by_cases h : z ∈ tsupport v
      · simp [hz z h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    have j2 : Integrable fun z => conj (F z) * (v z * g n z) :=
      ((continuous_conj.comp hF).mul (hv.mul (hg n))).integrable_of_hasCompactSupport
        hvc.mul_right.mul_left
    rw [← integral_add j1 j2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h : z ∈ tsupport v
    · simp only [hz z h]; ring
    · simp [image_eq_zero_of_notMem_tsupport h]
  exact (hmain _ _ p hw2 hc2 (fun n => (hd n).1)
      (fun K hK => (hE K hK).imp fun C hC => ⟨hC.1, fun n => (hC.2 n).1⟩) hplim).sub
    (hmain _ _ q hw1 hc1 (fun n => (hd n).2)
      (fun K hK => (hE K hK).imp fun C hC => ⟨hC.1, fun n => (hC.2 n).2⟩) hqlim)

/-- A locally integrable function with nonnegative integrals against nonnegative test functions
is nonnegative almost everywhere. -/
theorem ae_nonneg_of_integral_smul_nonneg {g : ℂ → ℝ} (hg : LocallyIntegrable g volume)
    (h : ∀ w : ℂ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → (∀ z, 0 ≤ w z) →
      0 ≤ ∫ z, w z * g z) : ∀ᵐ z, 0 ≤ g z := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨((n : ℝ) + 1)⁻¹, 2 * ((n : ℝ) + 1)⁻¹, by positivity,
      lt_two_mul_self (by positivity)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ
    (Eventually.of_forall fun n => le_rfl : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn) hg]
    with x hx
  refine ge_of_tendsto' hx fun n => ?_
  rw [MeasureTheory.convolution_def, ← integral_sub_left_eq_self (μ := volume) _ x]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel]
  exact h _ ((φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
    ((φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))
    fun z => (φ n).nonneg_normed _

/-- **The dilatation of a limit** is at most that of the maps. -/
theorem ae_norm_le_mul_of_tendsto (ha : ∀ n, ContDiff ℝ 1 (a n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖a n z‖ ≤ M)
    (hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (F z))) (hF : Continuous F)
    (hE : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n,
      ∫⁻ z in K, ‖wirtinger (a n) z‖ₑ ^ 2 ≤ C ∧ ∫⁻ z in K, ‖wirtingerBar (a n) z‖ₑ ^ 2 ≤ C)
    (hp : ∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K))
    (hq : ∀ K : Set ℂ, IsCompact K → MemLp q 2 (volume.restrict K))
    (hplim : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * wirtinger (a n) z) atTop (𝓝 (∫ z, h z * p z)))
    (hqlim : ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
      Tendsto (fun n => ∫ z, h z * wirtingerBar (a n) z) atTop (𝓝 (∫ z, h z * q z)))
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hκ : ∀ n z, ‖wirtingerBar (a n) z‖ ≤ κ * ‖wirtinger (a n) z‖) :
    ∀ᵐ z, ‖q z‖ ≤ κ * ‖p z‖ := by
  have hsq : ∀ {r : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      LocallyIntegrable (fun z => ‖r z‖ ^ 2) volume := fun hr =>
    locallyIntegrable_iff.2 fun K hK => (hr K hK).integrable_norm_pow two_ne_zero
  have hloc : LocallyIntegrable (fun z => κ ^ 2 * ‖p z‖ ^ 2 - ‖q z‖ ^ 2) volume :=
    ((hsq hp).smul (κ ^ 2)).sub (hsq hq)
  refine (ae_nonneg_of_integral_smul_nonneg hloc fun w hw hc hw0 => ?_).mono fun z hz => ?_
  swap
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]; linarith
  set W : ℂ → ℂ := fun z => (w z : ℂ) with hW
  have hWs : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp hw
  have hWc : HasCompactSupport W := hc.comp_left ofReal_zero
  set b : ℝ := 1 - κ ^ 2 with hb
  have hb0 : 0 ≤ b := by rw [hb]; nlinarith
  have hJ := (continuous_re.tendsto _).comp
    (tendsto_integral_mul_jacobian ha hbd hlim hF hE hp hq hplim hqlim hWs hWc)
  have hP := (continuous_re.tendsto _).comp
    (tendsto_integral_mul_conj hWs.continuous hWc hp hplim)
  have hwi : ∀ {r : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      Integrable fun z => w z * ‖r z‖ ^ 2 := fun hr =>
    (hsq hr).integrable_smul_left_of_hasCompactSupport hw.continuous hc
  have hkey : ∀ n, 2 * b * (∫ z, W z * p z * conj (wirtinger (a n) z)).re -
      b * ∫ z, w z * ‖p z‖ ^ 2 ≤ (∫ z, W z * (wirtinger (a n) z * conj (wirtinger (a n) z) -
        wirtingerBar (a n) z * conj (wirtingerBar (a n) z))).re := by
    intro n
    obtain ⟨h1, h2⟩ := continuous_wirtinger_of_contDiff (ha n)
    have i1 : Integrable fun z => W z * p z * conj (wirtinger (a n) z) :=
      ((memLp_continuous_mul (hWs.continuous.mul (continuous_conj.comp h1)) hWc.mul_right
        hp).2).congr (ae_of_all _ fun z => by simp [comp_def]; ring)
    have i2 : Integrable fun z => W z * (wirtinger (a n) z * conj (wirtinger (a n) z) -
        wirtingerBar (a n) z * conj (wirtingerBar (a n) z)) :=
      (hWs.continuous.mul ((h1.mul (continuous_conj.comp h1)).sub
        (h2.mul (continuous_conj.comp h2)))).integrable_of_hasCompactSupport hWc.mul_right
    simp only [← RCLike.re_to_complex, ← integral_re i1, ← integral_re i2]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.re.const_mul _)
      ((hwi hp).const_mul _)]
    refine integral_mono ((i1.re.const_mul _).sub ((hwi hp).const_mul _)) i2.re fun z => ?_
    simp only [RCLike.re_to_complex, hW, mul_assoc, re_ofReal_mul, Complex.mul_conj', sub_re,
      ← ofReal_pow, ofReal_re]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hκ n z) 2
    rw [mul_pow] at h3
    have h4 : 2 * (p z * conj (wirtinger (a n) z)).re ≤
        ‖p z‖ ^ 2 + ‖wirtinger (a n) z‖ ^ 2 := by
      have := normSq_nonneg (p z - wirtinger (a n) z)
      rw [normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq] at this
      linarith
    calc 2 * (b * (w z * (p z * conj (wirtinger (a n) z)).re)) - b * (w z * ‖p z‖ ^ 2)
        = w z * b * (2 * (p z * conj (wirtinger (a n) z)).re - ‖p z‖ ^ 2) := by ring
      _ ≤ w z * b * ‖wirtinger (a n) z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hw0 z) hb0)
      _ ≤ w z * (‖wirtinger (a n) z‖ ^ 2 - ‖wirtingerBar (a n) z‖ ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by rw [hb]; linarith) (hw0 z)
  have hfin := le_of_tendsto_of_tendsto' ((hP.const_mul (2 * b)).sub_const _) hJ hkey
  have e1 : (∫ z, W z * p z * conj (p z)).re = ∫ z, w z * ‖p z‖ ^ 2 := by
    rw [← ofReal_re (∫ z, w z * ‖p z‖ ^ 2), ← integral_complex_ofReal]
    refine congrArg Complex.re (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp [hW, mul_assoc, Complex.mul_conj']
  have e2 : (∫ z, W z * (p z * conj (p z) - q z * conj (q z))).re =
      (∫ z, w z * ‖p z‖ ^ 2) - ∫ z, w z * ‖q z‖ ^ 2 := by
    rw [← integral_sub (hwi hp) (hwi hq), ← ofReal_re (∫ z, (_ : ℝ)), ← integral_complex_ofReal]
    refine congrArg Complex.re (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp [hW, Complex.mul_conj', mul_sub]
  rw [e1, e2] at hfin
  simp only [mul_sub, mul_left_comm (w _) (κ ^ 2)]
  rw [integral_sub ((hwi hp).const_mul _) (hwi hq), integral_const_mul]
  rw [hb] at hfin
  linarith

/-- The energies of both derivatives of normalised maps on compact sets are uniformly bounded. -/
theorem exists_forall_setLIntegral_both_le {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ < 1) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised κ e →
      ∫⁻ z in K, ‖wirtinger e z‖ₑ ^ 2 ≤ C ∧ ∫⁻ z in K, ‖wirtingerBar e z‖ₑ ^ 2 ≤ C := by
  obtain ⟨C, hC, hCe⟩ := exists_forall_setLIntegral_enorm_sq_le h₀ h₁ hK
  refine ⟨C, hC, fun e he => ⟨hCe _ he, (lintegral_mono fun z => ?_).trans (hCe _ he)⟩⟩
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((he.norm_wirtingerBar_le z).trans
    (mul_le_of_le_one_left (norm_nonneg _) h₁.le))

/-- A pointwise limit of normalised maps has square integrable weak derivatives, to which those
of a subsequence of the maps converge weakly. -/
theorem exists_weak_derivatives_of_tendsto {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ < 1) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised κ (e n)) (hlim : ∀ z, Tendsto (fun n => e n z) atTop (𝓝 (F z))) :
    ∃ (p q : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ HasWeakWirtinger F p q ∧
      (∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
        Tendsto (fun n => ∫ z, h z * wirtinger (e (σ n)) z) atTop (𝓝 (∫ z, h z * p z))) ∧
      ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
        Tendsto (fun n => ∫ z, h z * wirtingerBar (e (σ n)) z) atTop (𝓝 (∫ z, h z * q z)) := by
  have hcd := fun n => continuous_wirtinger_of_contDiff (he n).contDiff
  obtain ⟨p, φ, hφ, hp, hplim⟩ := exists_subseq_tendsto_integral_mul
    (g := fun n => wirtinger (e n)) (fun n => (hcd n).1.aestronglyMeasurable)
    fun K hK => (exists_forall_setLIntegral_both_le h₀ h₁ hK).imp
      fun C hC => ⟨hC.1, fun n => (hC.2 _ (he n)).1⟩
  obtain ⟨q, ψ, hψ, hq, hqlim⟩ := exists_subseq_tendsto_integral_mul
    (g := fun n => wirtingerBar (e (φ n))) (fun n => (hcd _).2.aestronglyMeasurable)
    fun K hK => (exists_forall_setLIntegral_both_le h₀ h₁ hK).imp
      fun C hC => ⟨hC.1, fun n => (hC.2 _ (he (φ n))).2⟩
  have hplim' := fun h h1 h2 => (hplim h h1 h2).comp hψ.tendsto_atTop
  have hlim' := fun z => (hlim z).comp (hφ.comp hψ).tendsto_atTop
  have hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖e (φ (ψ n)) z‖ ≤ M := fun R => by
    obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
    exact ⟨M, fun n => hM _ (he _)⟩
  have hleft : ∀ u : ℂ → ℂ, Continuous u → HasCompactSupport u →
      Tendsto (fun n => ∫ z, e (φ (ψ n)) z * u z) atTop (𝓝 (∫ z, F z * u z)) := fun u hu huc =>
    tendsto_integral_mul_of_bounded (fun n => (e (φ (ψ n))).continuous) hbd hlim'
      (hu.integrable_of_hasCompactSupport huc) huc fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine ⟨p, q, φ ∘ ψ, hφ.comp hψ, ⟨hp, hq, fun w hw hc => ?_, fun w hw hc => ?_⟩, hplim', hqlim⟩
  · refine tendsto_nhds_unique (hleft _ (contDiff_wirtinger hw).1.continuous
      (hasCompactSupport_wirtinger hc).1) ?_
    simp only [(integral_mul_wirtinger (he _).contDiff (hw.of_le (by simp)) hc).1]
    refine Tendsto.neg ?_
    simp only [fun n z => mul_comm (wirtinger (e (φ (ψ n))) z) (w z),
      fun z => mul_comm (p z) (w z)]
    exact hplim' w (hw.continuous.memLp_of_hasCompactSupport hc) hc
  · refine tendsto_nhds_unique (hleft _ (contDiff_wirtinger hw).2.continuous
      (hasCompactSupport_wirtinger hc).2) ?_
    simp only [(integral_mul_wirtinger (he _).contDiff (hw.of_le (by simp)) hc).2]
    refine Tendsto.neg ?_
    simp only [fun n z => mul_comm (wirtingerBar (e (φ (ψ n))) z) (w z),
      fun z => mul_comm (q z) (w z)]
    exact hqlim w (hw.continuous.memLp_of_hasCompactSupport hc) hc

/-- **Limits of normalised maps are solutions**: a pointwise limit `F` of normalised maps of
dilatation at most `κ` is a weak solution for a coefficient of length at most `κ`. -/
theorem exists_coefficient_of_tendsto {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ < 1) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised κ (e n)) (hF : Continuous F)
    (hlim : ∀ z, Tendsto (fun n => e n z) atTop (𝓝 (F z))) :
    ∃ ν p : ℂ → ℂ, AEStronglyMeasurable ν volume ∧ (∀ z, ‖ν z‖ ≤ κ) ∧
      HasWeakWirtinger F p fun z => ν z * p z := by
  obtain ⟨p, q, σ, hσ, hw, hplim, hqlim⟩ := exists_weak_derivatives_of_tendsto h₀ h₁ he hlim
  obtain ⟨hp, hq⟩ := And.intro hw.memLp_left hw.memLp_right
  have hle := ae_norm_le_mul_of_tendsto (a := fun n => ⇑(e (σ n))) (fun n => (he _).contDiff)
    (fun R => (exists_forall_norm_le h₀ h₁ R).imp fun M hM n => hM.2 _ (he _))
    (fun z => (hlim z).comp hσ.tendsto_atTop) hF
    (fun K hK => (exists_forall_setLIntegral_both_le h₀ h₁ hK).imp
      fun C hC => ⟨hC.1, fun n => hC.2 _ (he _)⟩) hp hq hplim hqlim h₀ h₁.le
    fun n => (he _).norm_wirtingerBar_le
  have hsm : ∀ {r : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      AEStronglyMeasurable r volume := fun hr =>
    (locallyIntegrable_iff.2 fun K hK => by
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact (hr K hK).integrable one_le_two).aestronglyMeasurable
  set p' := (hsm hp).mk p
  set q' := (hsm hq).mk q
  set ν : ℂ → ℂ := {z | ‖q' z‖ ≤ κ * ‖p' z‖}.indicator fun z => q' z / p' z with hν
  have hpm := (hsm hp).stronglyMeasurable_mk.measurable
  have hqm := (hsm hq).stronglyMeasurable_mk.measurable
  refine ⟨ν, p, (((hqm.div hpm).indicator (measurableSet_le hqm.norm
    (hpm.norm.const_mul κ))).aestronglyMeasurable), fun z => ?_, ?_⟩
  · by_cases hz : ‖q' z‖ ≤ κ * ‖p' z‖
    · rw [hν, indicator_of_mem (show z ∈ {z | ‖q' z‖ ≤ κ * ‖p' z‖} from hz), norm_div]
      rcases eq_or_ne (p' z) 0 with h | h
      · simpa [h] using h₀
      · rwa [div_le_iff₀ (norm_pos_iff.2 h)]
    · rw [hν, indicator_of_notMem (show z ∉ {z | ‖q' z‖ ≤ κ * ‖p' z‖} from hz), norm_zero]
      exact h₀
  refine hw.congr (EventuallyEq.refl _ _) ?_
  filter_upwards [hle, (hsm hp).ae_eq_mk, (hsm hq).ae_eq_mk] with z hz hpz hqz
  rw [hpz, hqz] at hz
  rw [hν, indicator_of_mem (show z ∈ {z | ‖q' z‖ ≤ κ * ‖p' z‖} from hz), hpz, hqz]
  rcases eq_or_ne (p' z) 0 with h | h
  · simp only [p', q'] at h ⊢
    rw [h, norm_zero, mul_zero, norm_le_zero_iff] at hz
    simp [h, hz]
  · exact (div_mul_cancel₀ _ h).symm

end MeasurableRiemann
