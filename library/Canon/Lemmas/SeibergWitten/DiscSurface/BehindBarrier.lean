/-
Functions are small behind a barrier.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Barrier
import Canon.Lemmas.SeibergWitten.DiscSurface.LayerEnergy
import Canon.Lemmas.SeibergWitten.DiscSurface.LevelCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator

/-!
# Behind a barrier in the plane

Behind a high barrier in a wall the functions are as small as one likes, except for the right side
of the equation nearby.

## Main result

* `SeibergWitten.DiscSurface.exists_integral_le_of_barrier`
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- On the steps of a cut-off at the beginning of a barrier the functions are small. -/
theorem exists_integral_step_le_of_barrier {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ a : ℝ, ∀ κ ℓ b : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r τ x₀ x₁ : ℝ}
      {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ} {N w : ℂ → ℂ} {ψ : ℂ → ℝ},
      0 < r → r ≤ r₀ → IsOpen U → (∀ z ∈ U, ∀ x : ℝ, (x + z.im * I : ℂ) ∈ U) →
      IsWalled K κ ℓ r p q U B m c S → θ ≤ ‖p - q‖ → |τ| = 1 → ContinuousOn N U →
      (∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8) → IsPlaneTest U w → IsBarrier (a + b) r U B m x₀ x₁ →
      ContDiffOn ℝ 1 ψ U → (∀ z ∈ U, ψ z ∈ Icc 0 1 ∧ fderiv ℝ ψ z 1 ≤ 0 ∧ (fderiv ℝ ψ z 1 ≠ 0 →
        z.re ∈ Ico x₁ x₀ ∧ ∫ x in x₁..z.re, m (x + z.im * I) ≤ b)) →
        ∫ z, |fderiv ℝ ψ z 1| * ‖w z‖ ^ 2 ≤ 32 * r *
          ∫ z, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2 := by
  obtain ⟨c₀, hc₀, D, hD, hC⟩ := exists_slice_le_of_walls hK hθ
  obtain ⟨a, ha⟩ := exists_le_of_barrier hK
  refine ⟨c₀, hc₀, a, fun κ ℓ b hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, hC⟩ := hC κ ℓ hκ hℓ hκℓ
  refine ⟨min r₀ (1 / (Real.exp b ^ 2 * D * ℓ)), by positivity, ?_⟩
  intro r τ x₀ x₁ p q U B m c S N w ψ hr hr0 hU hUx h hpq hτ hN hNτ hw hb hψ hψ'
  have hrD : r * (Real.exp b ^ 2 * D * ℓ) ≤ 1 := by
    have := hr0.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hψc : ContinuousOn (fun z => |fderiv ℝ ψ z 1|) U :=
    ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).abs
  refine (h.integral_weight_le hU hℓ (ρ := fun z => |fderiv ℝ ψ z 1|) (k := 8 * r) hτ
    (by positivity) hN hNτ hψc (fun y u hu huc hus => ?_) hw).trans_eq (by ring)
  obtain ⟨h1, -, -, h2⟩ := hC hr (hr0.trans (min_le_left _ _)) hU h (.inl hpq) y u hu huc hus
  refine ⟨?_, h2⟩
  set E := ∫ x : ℝ, ‖I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun x => by positivity
  have hre (x : ℝ) : (x + y * I : ℂ).re = x := by simp
  have him (x : ℝ) : (x + y * I : ℂ).im = y := by simp
  by_cases h0 : ∀ x, u x = 0
  · simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      integral_zero]
    positivity
  push Not at h0
  obtain ⟨x', hx'⟩ := h0
  have hy (x : ℝ) : (x + y * I : ℂ) ∈ U := by
    simpa only [him] using hUx _ (hus x' (subset_tsupport u hx')) x
  have hyc : Continuous fun x : ℝ => (x + y * I : ℂ) := by fun_prop
  have hS := (h.contDiffOn_wallsTerm hU hℓ).continuousOn.comp_continuous hyc hy
  have hm := h.contDiffOn_mass.continuousOn.comp_continuous hyc hy
  have hmi (a b : ℝ) : IntervalIntegrable (fun x : ℝ => m (x + y * I)) volume a b :=
    hm.intervalIntegrable a b
  have hi : Integrable fun x : ℝ =>
      ‖I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (huc.of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun hx' => hx ?_)
        (isClosed_tsupport u)))
    · exact ((continuous_const.mul (hu.continuous_deriv (by simp))).add
        (hS.clm_apply hu.continuous)).norm.pow 2
    · have h3 : deriv u x = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hx' (tsupport_deriv_subset h')
      simp [h3, image_eq_zero_of_notMem_tsupport hx']
  have h3 (x : ℝ) (hx : fderiv ℝ ψ (x + y * I) 1 ≠ 0) : ‖u x‖ ^ 2 ≤ 8 * r * E := by
    obtain ⟨hx1, hx2⟩ := (hψ' _ (hy x)).2.2 hx
    rw [hre] at hx1 hx2
    simp only [him] at hx2
    have hx3 := intervalIntegral.integral_add_adjacent_intervals (hmi x₁ x) (hmi x x₀)
    have hx4 := intervalIntegral.integral_add_adjacent_intervals (hmi x₁ x) (hmi x 0)
    have hx5 := hb.le_integral _ (hy 0)
    have hx6 := hb.log_le_integral _ (hy 0)
    simp only [him] at hx5 hx6
    refine (ha (m := fun x => m (x + y * I)) (c := fun x => c (x + y * I)) (p := p) hr hx1.2.le
      hb.nonpos h.measurableSet h.volume_le hb.disjoint h.norm_left hm
      (h.contDiffOn_shear.continuousOn.comp_continuous hyc hy) (fun x hx => ?_) (fun x hx hx0 => ?_)
      ?_ (hu.of_le (by simp)) huc
      (h := fun x => I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)) (fun x hx => ?_) x
      le_rfl).trans ?_
    · obtain ⟨h1, h2, -⟩ := h.layer _ (hy x) (by rwa [hre])
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := h.mass _ (hy x) (by rwa [hre]) (by
        rw [hre]
        exact fun h' => hx0.not_ge h'.1)
      exact ⟨h1, h2⟩
    · linarith
    · rw [h.wallsTerm_left hℓ (hy x) (by rw [hre]; exact hx.trans hℓ), wallTerm_apply]
      ring
    · have h4 : ∫ x in Iio 0, ‖I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)‖ ^ 2 ≤ E :=
        setIntegral_le_integral hi (ae_of_all _ fun x => by positivity)
      have h7 : Real.exp (-∫ x in x..0, m (x + y * I)) ≤ r * Real.exp b := by
        rw [Real.log_inv] at hx6
        refine (Real.exp_le_exp.2 (show _ ≤ Real.log r + b by linarith)).trans_eq ?_
        rw [Real.exp_add, Real.exp_log hr]
      have h5 : Real.exp (-∫ x in x..0, m (x + y * I)) ^ 2 * ‖u 0‖ ^ 2 ≤ r * E := by
        calc _ ≤ (r * Real.exp b) ^ 2 * (D * ℓ * E) := by gcongr; exact h1 0
          _ = r * (Real.exp b ^ 2 * D * ℓ) * (r * E) := by ring
          _ ≤ 1 * (r * E) := by gcongr
          _ = r * E := one_mul _
      have h6 := mul_le_mul_of_nonneg_left h4 hr.le
      linarith
  have hψ1 (x : ℝ) : HasDerivAt (fun x : ℝ => ψ (x + y * I)) (fderiv ℝ ψ (x + y * I) 1) x :=
    ((hψ.contDiffAt (hU.mem_nhds (hy x))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (ofRealCLM.hasDerivAt.add_const _)
  obtain ⟨h4, h5⟩ := integral_abs_deriv_le hb.le hψ1
    (((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hyc hy).clm_apply
      continuous_const) (fun x => (hψ' _ (hy x)).2.1) (fun x hx => by_contra fun h' => hx (by
        simpa only [hre] using Ico_subset_Icc_self ((hψ' _ (hy x)).2.2 h').1))
    fun x => (hψ' _ (hy x)).1
  calc ∫ x : ℝ, |fderiv ℝ ψ (x + y * I) 1| * ‖u x‖ ^ 2
      ≤ ∫ x : ℝ, |fderiv ℝ ψ (x + y * I) 1| * (8 * r * E) := by
        refine integral_mono_of_nonneg (.of_forall fun x => by positivity) (h4.mul_const _)
          (.of_forall fun x => ?_)
        by_cases hx : fderiv ℝ ψ (x + y * I) 1 = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (h3 x hx) (abs_nonneg _)
    _ ≤ 1 * (8 * r * E) := by
        rw [integral_mul_const]
        gcongr
    _ = 8 * r * E := one_mul _

/-- **Behind a barrier** the functions are small. -/
theorem exists_integral_le_of_barrier {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) : ∃ c₀ > 0, ∀ δ > 0,
    ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r τ x₀ x₁ : ℝ}
      {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ} {N w : ℂ → ℂ},
      0 < r → r ≤ r₀ → IsOpen U → (∀ z ∈ U, ∀ x : ℝ, (x + z.im * I : ℂ) ∈ U) →
      IsWalled K κ ℓ r p q U B m c S → θ ≤ ‖p - q‖ → |τ| = 1 → ContDiffOn ℝ ∞ N U →
      (∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K) → IsPlaneTest U w →
      IsBarrier a r U B m x₀ x₁ →
        let D (z : ℂ) : ℂ := N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)
        ∫ z in {z : ℂ | z.re < x₁}, ‖w z‖ ^ 2 ≤
          r ^ 2 * (δ * (∫ z, ‖D z‖ ^ 2) + 3 * ∫ z in {z : ℂ | z.re < x₀}, ‖D z‖ ^ 2) := by
  obtain ⟨C, hC, hcut⟩ := exists_levelCutoff
  obtain ⟨c₀, hc₀, a, ha⟩ := exists_integral_step_le_of_barrier hK hθ
  refine ⟨c₀, hc₀, fun δ hδ => ?_⟩
  set b : ℝ := 128 * C / δ + 4 * C with hb
  have hb0 : 0 < b := by positivity
  have hb1 : C / b ≤ 1 / 4 := by
    rw [div_le_iff₀ hb0]
    have : 0 < 128 * C / δ := by positivity
    linarith
  have hb2 : 128 * (C / b) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hb0, hb, mul_add, mul_div_cancel₀ _ hδ.ne']
    have : 0 < δ * (4 * C) := by positivity
    linarith
  refine ⟨max a 1 + 2 * b, fun κ ℓ hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, ha⟩ := ha κ ℓ (2 * b) hκ hℓ hκℓ
  refine ⟨min r₀ (min (1 / (24 * K)) (1 / (κ * (2 * b) + 1))), by positivity, ?_⟩
  intro r τ x₀ x₁ p q U B m c S N w hr hr0 hU hUx h hpq hτ hN hNτ hw hb D
  have hr1 : 24 * K * r ≤ 1 := by
    have := hr0.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' (by positivity)] at this
  have hr2 : κ * (2 * b) ≤ r⁻¹ := by
    have := hr0.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' (by positivity)] at this
    rw [← mul_inv_cancel_right₀ hr.ne' (κ * (2 * b))]
    have h1 : κ * (2 * b) * r ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right h1 (inv_pos.2 hr).le).trans_eq (one_mul _)
  have hm (z : ℂ) (hz : z ∈ U) (hx : z.re < x₀) : r⁻¹ ≤ m z ∧ |fderiv ℝ m z I| ≤ κ * m z := by
    obtain ⟨h1, -, h2, -⟩ := h.mass z hz (fun h' => hb.disjoint.le_bot ⟨h', hx⟩)
      fun h' => (hx.trans_le hb.nonpos).not_ge h'.1
    exact ⟨h1, h2⟩
  have hr' := inv_pos.2 hr
  obtain ⟨ψ₁, hψ₁, hψ₁'⟩ := hcut hU hUx h.contDiffOn_mass hκ hb0.le hb0 hb.le (fun z hz hx =>
    ⟨hr'.trans_le (hm z hz hx).1, (hm z hz hx).2, by linarith [(hm z hz hx).1]⟩) fun z hz => by
      linarith [hb.le_integral z hz, le_max_right a 1]
  obtain ⟨ψ₂, hψ₂, hψ₂'⟩ := hcut hU hUx h.contDiffOn_mass hκ le_rfl hb0 hb.le (fun z hz hx =>
    ⟨hr'.trans_le (hm z hz hx).1, (hm z hz hx).2, by
      nlinarith [(hm z hz hx).1]⟩) fun z hz => by
      linarith [hb.le_integral z hz, le_max_right a 1]
  have h1 := h.integral_mass_le hU hr hr1 hb.nonpos hb.disjoint hτ hN (fun z hz => (hNτ z hz).1)
    (fun z hz => (hNτ z hz).2) hw hψ₁ (fun z hz => (hψ₁' z hz).1)
    (fun z hz => (hψ₁' z hz).2.2.2.1) fun z hz => (hψ₁' z hz).2.2.1
  have h2 := h.integral_mass_le hU hr hr1 hb.nonpos hb.disjoint hτ hN (fun z hz => (hNτ z hz).1)
    (fun z hz => (hNτ z hz).2) hw hψ₂ (fun z hz => (hψ₂' z hz).1)
    (fun z hz => (hψ₂' z hz).2.2.2.1) fun z hz => (hψ₂' z hz).2.2.1
  have h3 := ha hr (hr0.trans (min_le_left _ _)) hU hUx h hpq hτ hN.continuousOn
    (fun z hz => (hNτ z hz).1) hw (x₀ := x₀) (x₁ := x₁) (ψ := ψ₁) { hb with
      le_integral := fun z hz => by linarith [hb.le_integral z hz, le_max_left a 1] } hψ₁
    fun z hz => ⟨(hψ₁' z hz).1, (hψ₁' z hz).2.1, fun h => by
      obtain ⟨h1, -, h2⟩ := (hψ₁' z hz).2.2.2.2.2 h
      exact ⟨h1, h2.2.trans_eq (by ring)⟩⟩
  have hwc := hw.contDiff.continuous.continuousOn (s := U)
  have hi {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 1 ψ U) : Integrable fun z => ψ z * m z * ‖w z‖ ^ 2 :=
    hw.integrable hU ((hψ.continuousOn.mul h.contDiffOn_mass.continuousOn).mul (hwc.norm.pow 2))
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have h0 {ψ : ℂ → ℝ} (hψ : ∀ z ∈ U, ψ z ∈ Icc 0 1 ∧ (x₀ ≤ z.re → ψ z = 0)) (z : ℂ) :
      0 ≤ ψ z * m z * ‖w z‖ ^ 2 := by
    by_cases hz : z ∈ tsupport w
    · have hzU := hw.tsupport_subset hz
      rcases lt_or_ge z.re x₀ with hx | hx
      · exact mul_nonneg (mul_nonneg (hψ z hzU).1.1 (hr'.le.trans (hm z hzU hx).1)) (sq_nonneg _)
      · simp [(hψ z hzU).2 hx]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h4 : ∫ z, |fderiv ℝ ψ₂ z 1| * ‖w z‖ ^ 2 ≤ C / b * ∫ z, ψ₁ z * m z * ‖w z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => by positivity) ((hi hψ₁).const_mul _)
      (.of_forall fun z => ?_)
    have h5 := mul_nonneg (div_pos hC hb0).le
      (h0 (fun z hz => ⟨(hψ₁' z hz).1, (hψ₁' z hz).2.2.2.1⟩) z)
    by_cases hz : z ∈ tsupport w
    · have hzU := hw.tsupport_subset hz
      by_cases h6 : fderiv ℝ ψ₂ z 1 = 0
      · simpa [h6] using h5
      obtain ⟨h7, h8, h9⟩ := (hψ₂' z hzU).2.2.2.2.2 h6
      have h10 : ψ₁ z = 1 := (hψ₁' z hzU).2.2.2.2.1 h7.2 fun _ => by linarith [h9.2]
      simp only [h10, one_mul]
      nlinarith [sq_nonneg ‖w z‖]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h5 : ∫ z in {z : ℂ | z.re < x₁}, ‖w z‖ ^ 2 ≤ r * ∫ z, ψ₂ z * m z * ‖w z‖ ^ 2 := by
    rw [← integral_indicator (isOpen_lt continuous_re continuous_const).measurableSet,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => indicator_nonneg (fun _ _ => sq_nonneg _) z)
      ((hi hψ₂).const_mul _) (.of_forall fun z => ?_)
    have h6 := mul_nonneg hr.le (h0 (fun z hz => ⟨(hψ₂' z hz).1, (hψ₂' z hz).2.2.2.1⟩) z)
    by_cases hx : z.re < x₁
    · rw [indicator_of_mem (show z ∈ {z : ℂ | z.re < x₁} from hx)]
      by_cases hz : z ∈ tsupport w
      · have hzU := hw.tsupport_subset hz
        have hx₀ := hx.trans_le hb.le
        have h7 := (hm z hzU hx₀).1
        simp only [(hψ₂' z hzU).2.2.2.2.1 hx₀ fun h => absurd hx h.not_gt, one_mul]
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rwa [← mul_inv_cancel₀ hr.ne', mul_le_mul_iff_right₀ hr]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [indicator_of_notMem (show z ∉ {z : ℂ | z.re < x₁} from hx)]
      exact h6
  have h6 : 0 ≤ ∫ z in {z : ℂ | z.re < x₀}, ‖D z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h7 : 0 ≤ ∫ z, ‖D z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set E₀ := ∫ z in {z : ℂ | z.re < x₀}, ‖D z‖ ^ 2
  set E := ∫ z, ‖D z‖ ^ 2
  calc _ ≤ r * (2 * (r * E₀ + C / b * (2 * (r * E₀ + 32 * r * E)))) := by
        refine h5.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hr.le)
        gcongr
        exact h4.trans (by gcongr; exact h1.trans (by gcongr))
    _ = r ^ 2 * (128 * (C / b) * E + (2 + 4 * (C / b)) * E₀) := by ring
    _ ≤ _ := by
        gcongr
        linarith

end SeibergWitten.DiscSurface
