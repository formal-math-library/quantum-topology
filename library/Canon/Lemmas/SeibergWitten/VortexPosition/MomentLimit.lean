/-
The limit of the first moments of the zeros near a holomorphic curve.
-/
import Canon.Lemmas.Analysis.DbarLimit
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding
import Canon.Lemmas.SeibergWitten.VortexPosition.FibreMoment
import Canon.Lemmas.SeibergWitten.VortexPosition.MomentEquation
import Canon.Lemmas.Topology.CircleLog

/-!
# The limit of the positions of vortices

The zeros of a section near a simple holomorphic curve are one sheet. Divided by their distance from
the curve, the first moments of the zeros tend to a solution of the linearised equation.

## Main results

* `SeibergWitten.VortexPosition.exists_subseq_tendsto_zeroMoment`: **the limit of the first
  moments.**
* `SeibergWitten.VortexPosition.exists_exists_eq_zero`: the section has a zero over each point.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set
open StableMappingClass.Moduli (contDiff_wirtinger hasCompactSupport_wirtinger wirtinger_const_mul
  wirtinger_of_notMem_tsupport wirtingerBar)
open scoped ContDiff Topology

noncomputable section

/-- A section whose zeros have a non-zero number on a disc has a zero there. -/
theorem EmbeddedContact.exists_eq_zero_of_integral_windingForm_ne_zero {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D)
    (hDU : MapsTo D (closedBall 0 1) U) (h : ∀ z : ℂ, ‖z‖ = 1 → 3 / 4 ≤ ‖w (D z)‖ ^ 2)
    (h0 : ∫ z in ball 0 1, windingForm w A (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] ≠ 0) :
    ∃ z ∈ closedBall (0 : ℂ) 1, w (D z) = 0 := by
  by_contra! h1
  obtain ⟨l, hl, hlw⟩ := CircleLog.exists_continuousOn_log_closedBall (fun z => w (D z))
    (hw.continuousOn.comp hD.continuous.continuousOn hDU) h1
  have h2 := sub_eq_integral_windingForm hU hw hA hD hDU (ψ := fun θ => l (exp (θ * I)))
    (by fun_prop) fun θ => ⟨h _ (norm_exp_ofReal_mul_I θ),
      (hlw _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I θ).le)).symm⟩
  have h3 : exp ((2 * Real.pi : ℝ) * I) = exp ((0 : ℝ) * I) := by simp
  rw [h3, sub_self, eq_comm, mul_eq_zero] at h2
  exact h0 (ofReal_eq_zero.1 (h2.resolve_left two_pi_I_ne_zero))

namespace SeibergWitten.VortexPosition

/-- Sections with one sheet of zeros near the axis have a zero over each point. -/
theorem exists_exists_eq_zero (K : ℝ) : ∃ C, 0 < C ∧ ∀ J r δ w A, C ≤ r → C * δ ≤ 1 →
    IsAlongAxis J K → IsNearAxis J K r δ w A → ∀ ζ ∈ ball (0 : ℂ) 1, ∃ z ∈ ball (0 : ℂ) 1,
      w (ζ, z) = 0 := by
  obtain ⟨C, hC, h⟩ := exists_setIntegral_windingForm_eq K
  refine ⟨1 + C + 4 * C ^ 2, by positivity, fun J r δ w A hr hδ hJ hw ζ hζ => ?_⟩
  have hCδ : C * δ ≤ 1 := by
    rcases le_or_gt δ 0 with h1 | h1
    · nlinarith
    · nlinarith [mul_nonneg (sq_nonneg C) h1.le]
  obtain ⟨hc, h1, h2⟩ := h J r δ w A (by nlinarith) hCδ hJ hw ζ hζ
  have hCr : C / √r < 1 / 2 := by
    have h3 : 2 * C < √r := Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [div_lt_iff₀ (by linarith)]
    linarith
  set c := zeroMoment w A ζ
  have h3 (z : ℂ) : HasFDerivAt (fun z => (ζ, c + z)) (ContinuousLinearMap.inr ℝ ℂ ℂ) z :=
    (hasFDerivAt_const ζ z).prodMk ((hasFDerivAt_id z).const_add c)
  have h4 (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖c + z‖ < 2 := (norm_add_le c z).trans_lt (by linarith)
  have h5 (z : ℂ) (hz : ‖z‖ ≤ 1) (hwz : ‖w (ζ, c + z)‖ ^ 2 < 3 / 4) : ‖z‖ < 1 / 2 := by
    simpa using (h1 _ (h4 z hz) hwz).trans_lt hCr
  have h6 : ∫ z in ball 0 1, windingForm w A (ζ, c + z) ![(0, 1), (0, I)] = 1 := by
    have h7 := setIntegral_ball_add_mul
      (fun z => (windingForm w A (ζ, z) ![(0, 1), (0, I)] : ℂ)) one_ne_zero c 1
    simp only [norm_one, one_mul, one_pow, one_smul] at h7
    rw [(h2 1 (by linarith) le_rfl).1, integral_complex_ofReal] at h7
    exact_mod_cast h7.symm
  obtain ⟨z, hz, hz0⟩ := exists_eq_zero_of_integral_windingForm_ne_zero isOpen_ball
    hw.isVortexSection.contDiffOn hw.isVortexSection.contDiffOn_form (D := fun z => (ζ, c + z))
    (by fun_prop) (fun z hz => mem_ball_zero_iff.2 (max_lt ((mem_ball_zero_iff.1 hζ).trans
      one_lt_two) (h4 z (mem_closedBall_zero_iff.1 hz))))
    (fun z hz => not_lt.1 fun h7 => by linarith [h5 z hz.le h7]) (by
      simp only [(h3 _).fderiv, ContinuousLinearMap.inr_apply, h6]
      exact one_ne_zero)
  have h7 := h5 z (mem_closedBall_zero_iff.1 hz) (by norm_num [hz0])
  exact ⟨c + z, mem_ball_zero_iff.2 ((norm_add_le c z).trans_lt (by linarith)), hz0⟩

/-- A section near the axis is as near for a larger distance. -/
theorem IsNearAxis.of_le {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r δ δ' : ℝ} {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsNearAxis J K r δ w A) (hδ : δ ≤ δ') :
    IsNearAxis J K r δ' w A :=
  { h with norm_le := fun p hp hw => (h.norm_le p hp hw).trans hδ }

variable {K κ : ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ρ δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ}
  {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hκ : 0 < κ) (hρ : Tendsto ρ atTop atTop)
  (hJ : ∀ n, IsAlongAxis (J n) K)
  (h : ∀ n, IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (δ n) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδρ : ∀ n, 1 ≤ K * δ n * ρ n)

include hκ hρ h hδρ

/-- The hypotheses on the distances, for the distances `c δ n` and large `n`. -/
theorem exists_eventually_isNearAxis : ∃ c, 0 < c ∧ ∀ᶠ n in atTop, 0 < ρ n ∧ 0 < δ n ∧
    1 ≤ K * (c * δ n) * √(2 * κ * ρ n ^ 2) ∧
      IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (c * δ n) (w n) (A n) := by
  have hκ2 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨max 1 (√(2 * κ))⁻¹, by positivity, ?_⟩
  filter_upwards [hρ.eventually_gt_atTop 0] with n hn
  have hK : 0 ≤ K := (h n).isVortexSection.nonneg (by positivity) (mem_ball_self two_pos)
  have h1 : 0 < K * δ n := pos_of_mul_pos_left (one_pos.trans_le (hδρ n)) hn.le
  have hδ0 : 0 < δ n := pos_of_mul_pos_right h1 hK
  refine ⟨hn, hδ0, ?_, (h n).of_le (le_mul_of_one_le_left hδ0.le (le_max_left _ _))⟩
  have h2 : 1 ≤ max 1 (√(2 * κ))⁻¹ * √(2 * κ) := by
    rw [← inv_mul_cancel₀ hκ2.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hκ2.le
  rw [Real.sqrt_mul (show 0 ≤ 2 * κ by positivity), Real.sqrt_sq hn.le]
  calc 1 ≤ K * δ n * ρ n := hδρ n
    _ ≤ K * δ n * ρ n * (max 1 (√(2 * κ))⁻¹ * √(2 * κ)) :=
      le_mul_of_one_le_right (by positivity) h2
    _ = _ := by ring

include hJ hδ

/-- The first moments are as small as the distances, with their derivatives `∂̄`. -/
theorem exists_bound_zeroMoment : ∃ C, 0 < C ∧ ∀ᶠ n in atTop, 0 < δ n ∧
    ContDiffOn ℝ 1 (zeroMoment (w n) (A n)) (ball 0 1) ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖zeroMoment (w n) (A n) ζ‖ ≤ C * δ n ∧
        ‖wirtingerBar (zeroMoment (w n) (A n)) ζ‖ ≤ C * δ n := by
  obtain ⟨C, hC, h1⟩ := exists_norm_zeroMoment_le K
  obtain ⟨c, hc, h2⟩ := exists_eventually_isNearAxis hκ hρ h hδρ
  refine ⟨C * c, by positivity, ?_⟩
  have h3 : Tendsto (fun n => 2 * κ * ρ n ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hρ).const_mul_atTop (by positivity)
  have h4 : Tendsto (fun n => C * (c * δ n)) atTop (𝓝 0) := by
    simpa using (hδ.const_mul c).const_mul C
  filter_upwards [h2, h3.eventually_ge_atTop C, h4.eventually_le_const one_pos]
    with n ⟨_, hδn, hn, hn'⟩ hr hCδ
  have h5 := h1 (J n) _ _ (w n) (A n) hr hCδ hn (hJ n) hn'
  exact ⟨hδn, h5.1, fun ζ hζ => ⟨((h5.2 ζ hζ).1).trans_eq (mul_assoc _ _ _).symm,
    ((h5.2 ζ hζ).2.1).trans_eq (mul_assoc _ _ _).symm⟩⟩

/-- **The scaled positions** solve the limit equation weakly, up to small errors. -/
theorem tendsto_integral_zeroMoment {N : ℂ → ℂ →L[ℝ] ℂ} (hN : ContDiffOn ℝ ∞ N (ball 0 1))
    (hJN : ∀ s < 1, TendstoUniformlyOn
      (fun n (x : ℂ × ℂ) => I / 2 * (fderiv ℝ (J n) (x.1, 0) (0, x.2) (1, 0)).2)
      (fun x => N x.1 x.2) atTop (closedBall 0 s ×ˢ closedBall 0 1)) {k : ℂ → ℂ}
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) :
    Tendsto (fun n => ∫ ζ, (wirtingerBar k ζ * ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) +
      k ζ * N ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := exists_bound_zeroMoment hκ hρ hJ h hδ hδρ
  obtain ⟨c, hc, h2⟩ := exists_eventually_isNearAxis hκ hρ h hδρ
  obtain ⟨s, hs, hks⟩ := exists_lt_subset_ball (isClosed_tsupport k) hk1
  have hkb := (contDiff_wirtinger hk).2
  have hkbc := (hasCompactSupport_wirtinger hkc).2
  have hkb1 : tsupport (wirtingerBar k) ⊆ ball 0 1 := Subset.trans (closure_minimal
    (fun ζ hζ => by_contra fun h3 => hζ (wirtinger_of_notMem_tsupport h3).2)
      (isClosed_tsupport k)) hk1
  -- the term of the linearised equation
  let G (n : ℕ) (ζ x : ℂ) : ℂ := I / 2 * (fderiv ℝ (J n) (ζ, 0) (0, x) (1, 0)).2
  have hG (n : ℕ) (ζ x : ℂ) (c : ℝ) : G n ζ (c • x) = c • G n ζ x := by
    have h3 : ((0, c • x) : ℂ × ℂ) = c • (0, x) := by simp
    simp only [G]
    rw [h3, map_smul, smul_apply, Prod.smul_snd, mul_smul_comm]
  have hi {k' F : ℂ → ℂ} (hk' : Continuous k') (hkc' : HasCompactSupport k')
      (hk1' : tsupport k' ⊆ ball 0 1) (hF : ContinuousOn F (ball 0 1)) :
      Integrable fun ζ => k' ζ * F ζ :=
    ((hk'.continuousOn.mul hF).continuous_of_tsupport_subset isOpen_ball
      ((tsupport_mul_subset_left).trans hk1')).integrable_of_hasCompactSupport hkc'.mul_right
  have h3 : Tendsto (fun n => ∫ ζ, (wirtingerBar k ζ * ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) +
      k ζ * G n ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ₀, hδ₀, h4⟩ := exists_norm_integral_zeroMoment_le (K := K)
      (show 0 < ε / (2 * c) by positivity) hk hkc hk1
    have h5 : Tendsto (fun n => c * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul c
    filter_upwards [h2, h5.eventually_le_const hδ₀] with n ⟨_, hδn, hn, hn'⟩ hn0
    have h6 : ∫ ζ, (wirtingerBar k ζ * ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) +
        k ζ * G n ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ)) = (δ n)⁻¹ •
          ∫ ζ, (wirtingerBar k ζ * zeroMoment (w n) (A n) ζ +
            k ζ * G n ζ (zeroMoment (w n) (A n) ζ)) := by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      beta_reduce
      rw [hG, smul_add, mul_smul_comm, mul_smul_comm]
    rw [dist_zero_right, h6, norm_smul, norm_inv, Real.norm_of_nonneg hδn.le,
      inv_mul_lt_iff₀ hδn]
    refine (h4 (J n) _ _ (w n) (A n) hn0 hn (hJ n) hn').trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hc (mul_pos hδn hε)]
  have h4 : Tendsto (fun n => ∫ ζ, k ζ * (N ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) -
      G n ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set B := ∫ ζ, ‖k ζ‖
    have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    have h5 := Metric.tendstoUniformlyOn_iff.1 (hJN s hs) (ε / (C * (B + 1))) (by positivity)
    filter_upwards [h1, h5] with n hn hn'
    have h6 (ζ : ℂ) : ‖k ζ * (N ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ) -
        G n ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ))‖ ≤ ‖k ζ‖ * (ε / (B + 1)) := by
      rw [norm_mul]
      by_cases hζ : ζ ∈ tsupport k
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        set x := (δ n)⁻¹ • zeroMoment (w n) (A n) ζ
        have h7 : ‖x‖ ≤ C := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.1.le, inv_mul_le_iff₀ hn.1, mul_comm]
          exact (hn.2.2 ζ (hk1 hζ)).1
        have h8 := hn' (ζ, C⁻¹ • x) ⟨ball_subset_closedBall (hks hζ), by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hC.le,
            inv_mul_le_iff₀ hC, mul_one]
          exact h7⟩
        change dist (N ζ (C⁻¹ • x)) (G n ζ (C⁻¹ • x)) < _ at h8
        rw [hG, map_smul, dist_eq_norm, ← smul_sub, norm_smul, norm_inv,
          Real.norm_of_nonneg hC.le, inv_mul_lt_iff₀ hC] at h8
        refine h8.le.trans_eq ?_
        field_simp
      · rw [image_eq_zero_of_notMem_tsupport hζ, norm_zero, zero_mul, zero_mul]
    rw [dist_zero_right]
    refine (norm_integral_le_of_norm_le ((hk.continuous.integrable_of_hasCompactSupport
      hkc).norm.mul_const _) (ae_of_all _ h6)).trans_lt ?_
    rw [integral_mul_const, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [← add_zero 0]
  refine (h3.add h4).congr' ?_
  filter_upwards [h1] with n hn
  have h5 : ContinuousOn (fun ζ => (δ n)⁻¹ • zeroMoment (w n) (A n) ζ) (ball 0 1) :=
    hn.2.1.continuousOn.fun_const_smul _
  have h6 : ContinuousOn (fun ζ => G n ζ ((δ n)⁻¹ • zeroMoment (w n) (A n) ζ)) (ball 0 1) := by
    have h7 := ((hJ n).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp
      (f := fun ζ : ℂ => ((ζ, 0) : ℂ × ℂ)) (s := ball 0 1) (by fun_prop) fun ζ hζ => by
        rw [mem_ball_zero_iff] at hζ ⊢
        simpa [Prod.norm_def] using hζ.trans one_lt_two
    exact continuousOn_const.mul ((h7.clm_apply (continuousOn_const.prodMk h5)).clm_apply
      continuousOn_const).snd
  refine Eq.trans (integral_add ((hi hkb.continuous hkbc hkb1 h5).add
    (hi hk.continuous hkc hk1 h6)) (hi hk.continuous hkc hk1
      ((hN.continuousOn.clm_apply h5).sub h6))).symm ?_
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **The positions of the zeros**, divided by the distances, tend to a solution of the linearised
equation. -/
theorem exists_subseq_tendsto_zeroMoment {N : ℂ → ℂ →L[ℝ] ℂ} (hN : ContDiffOn ℝ ∞ N (ball 0 1))
    (hJN : ∀ s < 1, TendstoUniformlyOn
      (fun n (x : ℂ × ℂ) => I / 2 * (fderiv ℝ (J n) (x.1, 0) (0, x.2) (1, 0)).2)
      (fun x => N x.1 x.2) atTop (closedBall 0 s ×ˢ closedBall 0 1)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ ContDiffOn ℝ ∞ g (ball 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, wirtingerBar g ζ = N ζ (g ζ)) ∧ ∀ s < 1, TendstoUniformlyOn
        (fun n ζ => (δ (φ n))⁻¹ • zeroMoment (w (φ n)) (A (φ n)) ζ) g atTop (closedBall 0 s) := by
  obtain ⟨C, hC, h1⟩ := exists_bound_zeroMoment hκ hρ hJ h hδ hδρ
  obtain ⟨n₀, h2⟩ := eventually_atTop.1 h1
  have h3 (n : ℕ) := h2 (n + n₀) (Nat.le_add_left _ _)
  have h4 (n : ℕ) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      ‖(δ (n + n₀))⁻¹ • zeroMoment (w (n + n₀)) (A (n + n₀)) ζ‖ ≤ C ∧ ‖wirtingerBar
        (fun ζ => (δ (n + n₀))⁻¹ • zeroMoment (w (n + n₀)) (A (n + n₀)) ζ) ζ‖ ≤ C := by
    have h5 := (h3 n).1
    have h6 := ((h3 n).2.1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hζ)
    simp only [real_smul]
    rw [(wirtinger_const_mul _ h6).2, norm_mul, norm_mul, norm_real,
      norm_inv, Real.norm_of_nonneg h5.le, inv_mul_le_iff₀ h5, inv_mul_le_iff₀ h5, mul_comm _ C]
    exact (h3 n).2.2 ζ hζ
  obtain ⟨s, g, hs, hg, hgs, hgN⟩ := exists_subseq_wirtingerBar_eq
    (fun n => (h3 n).2.1.const_smul (δ (n + n₀))⁻¹) h4 hN fun k hk hkc hk1 =>
      (tendsto_integral_zeroMoment hκ hρ hJ h hδ hδρ hN hJN hk hkc hk1).comp
        (tendsto_add_atTop_nat n₀)
  exact ⟨fun n => s n + n₀, g, fun a b hab => Nat.add_lt_add_right (hs hab) n₀, hg, hgN, hgs⟩

end SeibergWitten.VortexPosition
