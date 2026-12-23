/-
The solutions along a line of zeros are near the vortex if the perturbation is nearly constant.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Barrier
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileDecay
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceError

/-!
# The solutions on the planes near the vortex

For the constant `c = 1` along the line and small `m` the solution along a line of zeros is near the
radial vortex of degree one, as long as `m z` is small: their distance is small compared with
`|m| (1 + |z|)`, the size of the part `β` of the spinor. The potential of the vortex is a
subsolution of the equation for the potential, and a supersolution is near it.

## Main results

* `SeibergWitten.ZeroLine.exists_sub_profile_mem`: the potentials.
* `SeibergWitten.ZeroLine.exists_norm_sub_vortex_le`: the solutions.
-/

open Complex Filter InnerProductSpace Laplacian Metric Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m z : ℂ} {g g₀ : ℂ → ℝ}

/-- Bounds for the radial vortex of degree one. -/
private theorem exists_profile_bounds (hκ : 0 < κ) (h : IsProfile κ g₀) : ∃ C : ℝ, 0 < C ∧ ∀ z,
    Δ g₀ z = κ * (‖z‖ ^ 2 * Real.exp (2 * g₀ z) - 1) ∧ ‖z‖ ^ 2 * Real.exp (2 * g₀ z) ≤ 1 ∧
      Real.exp (-(2 * g₀ z)) ≤ C * (1 + ‖z‖ ^ 2) := by
  obtain ⟨c, -, C, hC, hle⟩ := h.exists_decay hκ
  refine ⟨2 * C ^ 2, by positivity, fun z => ?_⟩
  have h1 : ‖profileSection g₀ z‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (2 * g₀ z) := norm_mul_exp_sq z (g₀ z)
  have h2 := h.isVortex.curvature_eq z
  rw [curvature_realConnection h.contDiff, h1] at h2
  refine ⟨by linarith, h1 ▸ pow_le_one₀ (norm_nonneg _) (h.isVortex.norm_le_one z), ?_⟩
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le (hle ‖z‖ (norm_nonneg z)).2.2.2 2
  rw [← Real.exp_nat_mul, ← h.eq_of_norm_eq z ‖z‖ (by simp), Nat.cast_two, mul_neg] at h3
  linarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖z‖))]

private theorem laplacian_add_mul {f h : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (t : ℝ) (z : ℂ) : Δ (fun w => f w + t * h w) z = Δ f z + t * Δ h z := by
  have h1 : Δ (fun w => t * h w) z = t * Δ h z := laplacian_smul t hh.contDiffAt
  rw [← h1]
  exact hf.contDiffAt.laplacian_add (contDiff_const.mul hh).contDiffAt

/-- A supersolution near the potential of the vortex. -/
private theorem exists_supersolution (hκ : 0 < κ) (hm : m ≠ 0) (h₀ : ContDiff ℝ 2 g₀) {C : ℝ}
    (hC : 0 < C) (hle : ∀ z, Δ g₀ z = κ * (‖z‖ ^ 2 * Real.exp (2 * g₀ z) - 1) ∧
      Real.exp (-(2 * g₀ z)) ≤ C * (1 + ‖z‖ ^ 2)) {b : ℂ → ℝ} (hb : ContDiff ℝ 2 b)
    (hb0 : ∀ z, 0 ≤ b z)
    (hbz : ∀ z, 1 ≤ 2 * κ * (‖z‖ ^ 2 * Real.exp (2 * g₀ z)) * b z - Δ b z) :
    ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧ ∀ z, Δ v z ≤ κ * (charge m z (v z) - 1) ∧
      C * ‖m * z‖ ^ 2 - C⁻¹ ≤ charge m z (v z) ∧ v z - g₀ z ≤
        C ^ 2 * (‖m‖ ^ 2 * (1 + ‖z‖ ^ 2)) + (κ * C + 2 * C ^ 2) * ‖m‖ ^ 2 * b z := by
  set M := C ^ 2 * ‖m‖ ^ 2
  set a := 1 + M⁻¹
  have hM : 0 < M := by positivity
  have ha : 0 < a := by positivity
  set K := (κ * C + 2 * C ^ 2) * ‖m‖ ^ 2
  have hK : 0 < K := by positivity
  have hL : ContDiff ℝ 2 fun w : ℂ => Real.log (a + ‖w‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun w => by positivity
  refine ⟨fun w => g₀ w + Real.log M / 2 * 1 + 1 / 2 * Real.log (a + ‖w‖ ^ 2) + K * b w,
    ((h₀.add contDiff_const).add (contDiff_const.mul hL)).add (contDiff_const.mul hb),
    fun z => ?_⟩
  have h1 : Δ (fun w => g₀ w + Real.log M / 2 * 1 + 1 / 2 * Real.log (a + ‖w‖ ^ 2) + K * b w) z =
      Δ g₀ z + 2 * a / (a + ‖z‖ ^ 2) ^ 2 + K * Δ b z := by
    rw [laplacian_add_mul ((h₀.add contDiff_const).add (contDiff_const.mul hL)) hb,
      laplacian_add_mul (h₀.add contDiff_const) hL, laplacian_log_add_norm_sq ha,
      laplacian_add_mul h₀ contDiff_const, laplacian_const, Pi.zero_apply]
    ring
  obtain ⟨h2, h3⟩ := hle z
  set P := ‖z‖ ^ 2 * Real.exp (2 * g₀ z) with hP
  set Q := Real.exp (-(2 * g₀ z)) with hQ
  have hPQ : P * Q = ‖z‖ ^ 2 := by
    rw [hP, hQ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hP0 : 0 ≤ P := by positivity
  have hMa : M * (a + ‖z‖ ^ 2) = 1 + M * (1 + ‖z‖ ^ 2) := by
    simp only [a]
    field_simp
    ring
  set E := M * (a + ‖z‖ ^ 2) * Real.exp (2 * K * b z) with hE
  set v := g₀ z + Real.log M / 2 * 1 + 1 / 2 * Real.log (a + ‖z‖ ^ 2) + K * b z with hv
  have hE0 : 0 < E := by positivity
  have h4 : Real.exp (2 * v) = Real.exp (2 * g₀ z) * E := by
    have h5 : 2 * v = 2 * g₀ z + (Real.log M + Real.log (a + ‖z‖ ^ 2) + 2 * K * b z) := by
      rw [hv]
      ring
    rw [h5, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hM,
      Real.exp_log (by positivity)]
  have h5 : charge m z v = P * E - ‖m‖ ^ 2 * Q / E := by
    rw [charge, Real.exp_neg, h4, mul_inv, ← Real.exp_neg, hP]
    ring
  have h6 : 1 + M * (1 + ‖z‖ ^ 2) + 2 * K * b z ≤ E := by
    have h7 := Real.add_one_le_exp (2 * K * b z)
    have h8 : 0 ≤ M * (1 + ‖z‖ ^ 2) := by positivity
    have h9 : 0 ≤ 2 * K * b z := mul_nonneg (by positivity) (hb0 z)
    rw [hE, hMa]
    linarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ 1 + M * (1 + ‖z‖ ^ 2) by positivity),
      mul_nonneg h8 h9]
  have h7 : C * ‖m‖ ^ 2 * ‖z‖ ^ 2 ≤ P * (M * (1 + ‖z‖ ^ 2)) := by
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hP0)
      (show 0 ≤ C * ‖m‖ ^ 2 by positivity)
    rw [hPQ] at h8
    refine h8.trans_eq ?_
    simp only [M]
    ring
  have h8 : 0 ≤ P * (2 * K * b z) := mul_nonneg hP0 (mul_nonneg (by positivity) (hb0 z))
  have h9 := mul_le_mul_of_nonneg_left h6 hP0
  have h10 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖m‖)
  have hM1 : 0 ≤ M * (1 + ‖z‖ ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, h5]
    have h11 : 2 * a / (a + ‖z‖ ^ 2) ^ 2 ≤ 2 * M := by
      rw [div_le_iff₀ (by positivity)]
      have h12 : 2 * M * (a + ‖z‖ ^ 2) ^ 2 = 2 * (1 + M * (1 + ‖z‖ ^ 2)) * (a + ‖z‖ ^ 2) := by
        rw [← hMa]
        ring
      rw [h12]
      linarith [mul_nonneg hM1 (show 0 ≤ a + ‖z‖ ^ 2 by positivity), sq_nonneg ‖z‖]
    have h12 : ‖m‖ ^ 2 * Q / E ≤ ‖m‖ ^ 2 * (C * (1 + ‖z‖ ^ 2)) := by
      refine (div_le_self (by positivity) ?_).trans h10
      linarith [mul_nonneg hK.le (hb0 z)]
    have h13 := mul_le_mul_of_nonneg_left (hbz z) hK.le
    have h14 := mul_le_mul_of_nonneg_left (add_le_add h9 (add_le_add h7 (neg_le_neg h12))) hκ.le
    linarith
  · rw [h5]
    have h11 : ‖m‖ ^ 2 * Q / E ≤ C⁻¹ := by
      rw [div_le_iff₀ hE0]
      refine h10.trans ?_
      rw [inv_mul_eq_div, le_div_iff₀ hC]
      have h12 : ‖m‖ ^ 2 * (C * (1 + ‖z‖ ^ 2)) * C = M * (1 + ‖z‖ ^ 2) := by
        simp only [M]
        ring
      rw [h12]
      linarith [mul_nonneg hK.le (hb0 z)]
    rw [norm_mul, mul_pow]
    linarith
  · have h11 := Real.log_le_sub_one_of_pos (show 0 < M * (a + ‖z‖ ^ 2) by positivity)
    rw [hMa, ← hMa, Real.log_mul hM.ne' (by positivity), hMa] at h11
    dsimp only
    linarith

/-- **The potentials near that of the vortex.** -/
theorem exists_sub_profile_mem (hκ : 0 < κ) (h₀ : IsProfile κ g₀) : ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ 1 m g → ∀ z,
      g z - g₀ z ∈ Icc 0 (C * (‖m‖ ^ 2 * (1 + ‖z‖ ^ 2))) := by
  obtain ⟨C, hC, hb₀⟩ := exists_profile_bounds hκ h₀
  obtain ⟨B, hB⟩ := exists_barrier hκ 1
  obtain ⟨b, hb, hbz⟩ := hB h₀.isVortex Polynomial.monic_X Polynomial.natDegree_X
    (u := fun z => g₀ z) (ofRealCLM.contDiff.comp h₀.contDiff) fun z => by simp [profileSection]
  have hP (z : ℂ) : ‖profileSection g₀ z‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (2 * g₀ z) :=
    norm_mul_exp_sq z (g₀ z)
  have hg₀ := contDiff_infty.1 h₀.contDiff 2
  have hB0 : 0 < B := (inv_pos.2 hκ).trans_le ((hbz 0).1.1.trans (hbz 0).1.2)
  refine ⟨C ^ 2 + (κ * C + 2 * C ^ 2) * B, by positivity,
    fun {m g} hm h z => ⟨sub_nonneg.2 ?_, sub_le_iff_le_add'.2 ?_⟩⟩
  · refine le_of_laplacian_le (c := 1) hκ hm hg₀ (contDiff_infty.1 h.contDiff 2) (fun z => ?_)
      (fun z => (h.laplacian_eq z).le) ?_ z
    · rw [(hb₀ z).1, charge]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      have : 0 ≤ ‖m‖ ^ 2 * Real.exp (-(2 * g₀ z)) := by positivity
      linarith
    · filter_upwards [h.tendsto.eventually_const_lt zero_lt_one,
        (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop ‖m‖⁻¹] with z h1 h2
      refine le_trans ?_ h1.le
      have h3 : ‖z‖ ^ 2 ≤ Real.exp (-(2 * g₀ z)) := by
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
        exact (hb₀ z).2.1
      have h4 : 1 ≤ ‖m‖ ^ 2 * ‖z‖ ^ 2 := by
        rw [← mul_pow]
        exact one_le_pow₀ ((inv_le_iff_one_le_mul₀' (norm_pos_iff.2 hm)).1 h2)
      rw [charge]
      linarith [(hb₀ z).2.1, mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖m‖)]
  · obtain ⟨v, hv, hvz⟩ := exists_supersolution hκ hm hg₀ hC (fun z => ⟨(hb₀ z).1, (hb₀ z).2.2⟩)
      (contDiff_infty.1 hb 2) (fun z => (inv_pos.2 hκ).le.trans (hbz z).1.1)
      fun z => hP z ▸ (hbz z).2.2
    have h1 : g z ≤ v z := by
      refine le_of_laplacian_le (c := 1) hκ hm (contDiff_infty.1 h.contDiff 2) hv
        (fun z => (h.laplacian_eq z).ge) (fun z => (hvz z).1) ?_ z
      have h2 : Tendsto (fun z => C * ‖m * z‖ ^ 2 - C⁻¹) (cocompact ℂ) atTop := by
        simp only [norm_mul]
        exact tendsto_atTop_add_const_right _ _ (((tendsto_pow_atTop two_ne_zero).comp
          ((tendsto_norm_cocompact_atTop (E := ℂ)).const_mul_atTop
            (norm_pos_iff.2 hm))).const_mul_atTop hC)
      filter_upwards [h.tendsto.eventually_lt_const one_lt_two,
        h2.eventually_ge_atTop 2] with z h3 h4
      exact h3.le.trans (h4.trans (hvz z).2.1)
    have h2 : ‖m‖ ^ 2 * b z ≤ ‖m‖ ^ 2 * (1 + ‖z‖ ^ 2) * B :=
      mul_le_mul (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
        (hbz z).1.2 ((inv_pos.2 hκ).le.trans (hbz z).1.1) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ * C + 2 * C ^ 2 by positivity)
    linarith [(hvz z).2.2]

/-- **The solutions near the vortex.** -/
theorem exists_norm_sub_vortex_le (hκ : 0 < κ) {g₀ : ℂ → ℝ} (hg₀ : IsProfile κ g₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ 1 m g → ‖m‖ ≤ δ →
      ∀ z, ‖m * z‖ ≤ δ →
        ‖profileSection g z - profileSection g₀ z‖ ≤ ε * (‖m‖ * (1 + ‖z‖)) ∧
          ‖betaSection m g z - betaSection m g₀ z‖ ≤ ε * (‖m‖ * (1 + ‖z‖)) ∧
            ‖realConnection g z - realConnection g₀ z‖ ≤ ε * (‖m‖ * (1 + ‖z‖)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_profile_bounds hκ hg₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_sub_profile_mem hκ hg₀
  set K := 16 * C₂ + κ * (16 * C₂ + 4 * C₁) + 8 * C₂ * (1 + C₁) + 1 with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨min ε 1 / (2 * K), by positivity, fun {m g} hm h hmδ z hz => ?_⟩
  set μ := ‖m‖ * (1 + ‖z‖) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hKμ : K * μ ≤ min ε 1 := by
    rw [norm_mul] at hz
    rw [le_div_iff₀ (by positivity)] at hmδ hz
    linarith
  have hμ1 : μ ≤ 1 := (le_mul_of_one_le_left hμ0 hK1).trans (hKμ.trans (min_le_right _ _))
  have hle {t : ℝ} (ht : t ≤ K) : t * μ ^ 2 ≤ ε * μ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ht hμ0).trans
      (hKμ.trans (min_le_left _ _))) hμ0
  set η := 4 * C₂ * μ ^ 2 with hη
  have hk1 : 0 ≤ κ * (16 * C₂ + 4 * C₁) := by positivity
  have hk2 : 0 ≤ 8 * C₂ * (1 + C₁) := by positivity
  have hη1 : η ≤ 1 / 2 := by
    have h3 : 16 * C₂ * μ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) hμ0).trans (hKμ.trans (min_le_right _ _))
    have h4 := mul_le_mul_of_nonneg_right h3 hμ0
    linarith
  have hnear {w : ℂ} (hw : w ∈ closedBall z 1) : ‖m‖ ^ 2 * (1 + ‖w‖ ^ 2) ≤ 4 * μ ^ 2 := by
    have h6 : ‖w‖ ≤ ‖z‖ + 1 :=
      (norm_le_norm_add_norm_sub' w z).trans (by gcongr; exact mem_closedBall_iff_norm.1 hw)
    have h7 : 1 + ‖w‖ ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg w) h6 2, norm_nonneg z]
    refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg ‖m‖)).trans_eq ?_
    rw [hμ]
    ring
  have hg {w : ℂ} (hw : w ∈ closedBall z 1) : 0 ≤ g w - g₀ w ∧ |g w - g₀ w| ≤ η := by
    obtain ⟨h6, h7⟩ := h₂ hm h w
    refine ⟨h6, (abs_of_nonneg h6).trans_le (h7.trans ?_)⟩
    linarith [mul_le_mul_of_nonneg_left (hnear hw) hC₂.le]
  have hz1 : z ∈ closedBall z 1 := mem_closedBall_self zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_exp_sub_exp_le (hg hz1).2 (by linarith) z).trans
      (le_trans ?_ (hle (t := 8 * C₂) ?_))
    · have h6 := mul_le_mul_of_nonneg_left (hg₀.isVortex.norm_le_one z)
        (show 0 ≤ 2 * η by positivity)
      rw [profileSection] at h6
      linarith
    · linarith
  · have h6 : |-g z - -g₀ z| ≤ η := by
      rw [neg_sub_neg, abs_sub_comm]
      exact (hg hz1).2
    have h7 : ‖m * (Real.exp (-g₀ z) : ℂ)‖ ≤ 1 + C₁ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h8 := (norm_sections_sq m g₀ z).2
      rw [betaSection] at h8
      rw [h8, ← Real.exp_neg]
      have h9 := mul_le_mul_of_nonneg_left (h₁ z).2.2 (sq_nonneg ‖m‖)
      have h10 : ‖m‖ ^ 2 * (1 + ‖z‖ ^ 2) ≤ 1 := by
        have h11 := pow_le_one₀ (n := 2) hμ0 hμ1
        have h12 : 0 ≤ ‖m‖ ^ 2 * (2 * ‖z‖) := by positivity
        rw [hμ] at h11
        linarith
      have h11 := mul_le_mul_of_nonneg_left h10 hC₁.le
      linarith [sq_nonneg C₁]
    refine (norm_exp_sub_exp_le h6 (by linarith) m).trans
      ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq_of_le ?_
        (hle (t := 8 * C₂ * (1 + C₁)) (by linarith))))
    rw [hη]
    ring
  · have h6 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (x := z) (f := fun w => g w - g₀ w)
      (M := η) (N := κ * (4 * η + 4 * C₁ * μ ^ 2)) one_pos isOpen_univ (subset_univ _)
      ((contDiff_infty.1 h.contDiff 2).sub (contDiff_infty.1 hg₀.contDiff 2)).contDiffOn
      (fun w hw => (hg hw).2) (fun w hw => ?_)
    · refine (norm_realConnection_sub_le (h.contDiff.differentiable (by simp) z)
        (hg₀.contDiff.differentiable (by simp) z)).trans ((mul_le_mul_of_nonneg_left h6
          zero_le_two).trans (le_of_eq_of_le ?_ (hle
            (t := 16 * C₂ + κ * (16 * C₂ + 4 * C₁)) (by linarith))))
      rw [finrank_real_complex, hη]
      push_cast
      ring
    · have h7 : Δ (fun w => g w - g₀ w) w = Δ g w - Δ g₀ w :=
        (contDiff_infty.1 h.contDiff 2).contDiffAt.laplacian_sub
          (contDiff_infty.1 hg₀.contDiff 2).contDiffAt
      have h8 : |2 * g w - 2 * g₀ w| ≤ 2 * η := by
        rw [← mul_sub, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (hg hw).2 zero_le_two
      have h9 := abs_le.1 (abs_mul_exp_sub_le h8 hη1 (sq_nonneg ‖w‖))
      have h10 := mul_le_mul_of_nonneg_left (h₁ w).2.1 (show 0 ≤ 4 * η by positivity)
      have h11 : ‖m‖ ^ 2 * Real.exp (-(2 * g w)) ≤ C₁ * (4 * μ ^ 2) := by
        have h12 : Real.exp (-(2 * g w)) ≤ C₁ * (1 + ‖w‖ ^ 2) :=
          (Real.exp_le_exp.2 (by linarith [(hg hw).1])).trans (h₁ w).2.2
        linarith [mul_le_mul_of_nonneg_left h12 (sq_nonneg ‖m‖),
          mul_le_mul_of_nonneg_left (hnear hw) hC₁.le]
      have h12 : 0 ≤ ‖m‖ ^ 2 * Real.exp (-(2 * g w)) := by positivity
      rw [h7, h.laplacian_eq, (h₁ w).1, ← mul_sub, norm_mul, Real.norm_of_nonneg hκ.le,
        Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hκ.le <;> linarith

end SeibergWitten.ZeroLine
