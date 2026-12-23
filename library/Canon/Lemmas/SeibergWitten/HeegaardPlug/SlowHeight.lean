/-
The height of the strips behind the pages changes slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight

/-!
# The height of the strips changes slowly

The stretch of a neck is constant near the handle and exponential far from it.  So the derivative of
the height of the strips is bounded by the height, divided by the size of the handle.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_deriv_collarHeight_le`: the derivative of the height.
-/

open Filter Set Topology
open scoped ContDiff

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The stretch of a neck is not small, and it changes slowly. -/
private theorem Handle.exists_stretch_bounds (H : Handle w d) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ x, 1 ≤ K * H.stretch x ∧ |deriv H.stretch x| ≤ K * H.stretch x := by
  have hS := H.contDiff_stretch
  have hS0 (x : ℝ) : H.stretch x ≠ 0 := (H.stretch_pos x).ne'
  have hc : Continuous fun x => ((H.stretch x)⁻¹, deriv H.stretch x / H.stretch x) :=
    (hS.continuous.inv₀ hS0).prodMk ((hS.continuous_deriv (by simp)).div hS.continuous hS0)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := d) (b := d + 1)).exists_bound_of_continuousOn hc.continuousOn
  have hK1 : 1 ≤ max K 1 := le_max_right K 1
  have h1 (x : ℝ) (hx : x ∈ Icc d (d + 1)) : 1 ≤ max K 1 * H.stretch x ∧
      |deriv H.stretch x| ≤ max K 1 * H.stretch x := by
    have h2 := (hK x hx).trans (le_max_left K 1)
    have h3 := H.stretch_pos x
    have h4 := (norm_fst_le _).trans h2
    have h5 := (norm_snd_le _).trans h2
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos h3, inv_le_iff_one_le_mul₀ h3] at h4
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3] at h5
    exact ⟨h4, h5⟩
  refine ⟨max K 1, hK1, fun x => ?_⟩
  rcases lt_or_ge x d with hx | hx
  · have h2 : H.stretch =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact H.stretch_eq_one y hy.le
    rw [h2.deriv_eq, h2.eq_of_nhds, deriv_const, abs_zero, mul_one]
    exact ⟨hK1, zero_le_one.trans hK1⟩
  rcases le_or_gt x (d + 1) with hx1 | hx1
  · exact h1 x ⟨hx, hx1⟩
  have h2 : MonotoneOn H.stretch (Ici (d + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hS.continuous.continuousOn
      (hS.differentiable (by simp)).differentiableOn fun y hy => ?_
    rw [H.deriv_stretch y (interior_subset hy)]
    exact (H.stretch_pos y).le
  have h3 := (h1 (d + 1) ⟨by linarith, le_rfl⟩).1
  have h4 := h2 self_mem_Ici hx1.le hx1.le
  rw [H.deriv_stretch x hx1.le, abs_of_pos (H.stretch_pos x)]
  exact ⟨h3.trans (by gcongr), le_mul_of_one_le_left (H.stretch_pos x).le hK1⟩

/-- Near points have comparable stretches. -/
private theorem Handle.stretch_le_exp_mul (H : Handle w d) {K : ℝ}
    (hK : ∀ x, |deriv H.stretch x| ≤ K * H.stretch x) (x y : ℝ) :
    H.stretch x ≤ Real.exp (K * |x - y|) * H.stretch y := by
  have h1 (x : ℝ) := ((H.contDiff_stretch.differentiable (by simp) x).hasDerivAt).log
    (H.stretch_pos x).ne'
  have h2 := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := K)
    (fun x _ => (h1 x).differentiableAt) (fun x _ => by
      rw [(h1 x).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (H.stretch_pos x),
        div_le_iff₀ (H.stretch_pos x)]
      exact hK x) (mem_univ y) (mem_univ x)
  rw [← Real.log_le_log_iff (H.stretch_pos x) (mul_pos (Real.exp_pos _) (H.stretch_pos y)),
    Real.log_mul (Real.exp_ne_zero _) (H.stretch_pos y).ne', Real.log_exp]
  simp only [Real.norm_eq_abs] at h2
  linarith [le_abs_self (Real.log (H.stretch x) - Real.log (H.stretch y))]

/-- **The height of the strips changes slowly**, compared with the size of the handle. -/
theorem Handle.exists_deriv_collarHeight_le (H : Handle w d) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ μ > 0, ∀ D t, let g := collarHeight μ (neckHeight H.stretch μ D)
      DifferentiableAt ℝ g t ∧ μ ^ 2 ≤ R * g t ∧ μ * |deriv g t| ≤ R * g t ∧
        (t ≤ μ / 32 → deriv g t = 0) := by
  obtain ⟨K, hK1, hK⟩ := H.exists_stretch_bounds
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 {x : ℝ} (hx : x ≤ 0) : deriv σ x = 0 := IsLocalMin.deriv_eq_zero <| .of_forall
    fun y => (Real.smoothTransition.zero_of_nonpos hx).trans_le (Real.smoothTransition.nonneg y)
  have hσ1 {x : ℝ} (hx : 1 ≤ x) : deriv σ x = 0 := IsLocalMax.deriv_eq_zero <| .of_forall
    fun y => (Real.smoothTransition.le_one y).trans_eq (Real.smoothTransition.one_of_one_le hx).symm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hσ.continuous_deriv (by simp)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨K ^ 2 + 2 * K + 32 * (B * Real.exp (K / 8)), by
    nlinarith [mul_nonneg hB0 (Real.exp_pos (K / 8)).le], fun μ hμ D t => ?_⟩
  intro g
  let h := neckHeight H.stretch μ D
  have hS := H.contDiff_stretch
  have hE : 1 ≤ Real.exp (K / 8) := Real.one_le_exp (by positivity)
  have h0 (r : ℝ) : 0 < h r := neckHeight_pos H.stretch_pos hμ.ne' r
  have hh (r : ℝ) : μ ^ 2 ≤ K ^ 2 * h r := by
    have h1 := one_le_pow₀ (hK ((D - r) / μ)).1 (n := 2)
    change _ ≤ K ^ 2 * (μ ^ 2 * _)
    nlinarith [sq_nonneg μ]
  have hhE (r q : ℝ) (hrq : |r - q| ≤ μ / 16) : h r ≤ Real.exp (K / 8) * h q := by
    have h1 := H.stretch_le_exp_mul (fun x => (hK x).2) ((D - r) / μ) ((D - q) / μ)
    have h2 : |(D - r) / μ - (D - q) / μ| ≤ 1 / 16 := by
      rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hμ, div_le_iff₀ hμ, abs_sub_comm]
      linarith
    have h3 : Real.exp (K / 8) = Real.exp (K * (1 / 16)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h3]
    calc h r ≤ μ ^ 2 * (Real.exp (K * (1 / 16)) * H.stretch ((D - q) / μ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H.stretch_pos _).le (h1.trans ?_) 2)
            (sq_nonneg μ)
          have := H.stretch_pos ((D - q) / μ)
          gcongr
      _ = _ := by
          simp only [h, neckHeight]
          ring
  have hh' : ∃ h', HasDerivAt h h' t ∧ μ * |h'| ≤ 2 * K * h t := by
    have h1 := (hS.differentiable (by simp) ((D - t) / μ)).hasDerivAt.comp t
      (((hasDerivAt_id t).const_sub D).div_const μ)
    set y := (D - t) / μ
    refine ⟨-(2 * μ * (H.stretch y * deriv H.stretch y)),
      ((h1.pow 2).const_mul (μ ^ 2)).congr_deriv (by simp [y]; field_simp), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (hK y).2 (H.stretch_pos y).le
    rw [abs_neg, abs_mul, abs_mul (H.stretch y), abs_of_pos (by positivity : 0 < 2 * μ),
      abs_of_pos (H.stretch_pos y)]
    calc μ * (2 * μ * (H.stretch y * |deriv H.stretch y|))
        ≤ μ * (2 * μ * (H.stretch y * (K * H.stretch y))) := by gcongr
      _ = 2 * K * h t := by
          simp only [h, neckHeight, y]
          ring
  obtain ⟨h', hh', hhK⟩ := hh'
  let x := 32 * t / μ - 1
  have hx0 : 0 ≤ σ x := Real.smoothTransition.nonneg x
  have hx1 : σ x ≤ 1 := Real.smoothTransition.le_one x
  have hgt : g t = (1 - σ x) * h 0 + σ x * h t := by
    simp only [g, collarHeight, σ, x, h]
    ring
  have hg : HasDerivAt g (deriv σ x * (32 / μ) * (h t - h 0) + σ x * h') t := by
    have h1 := (hσ.differentiable (by simp) x).hasDerivAt.comp t
      ((((hasDerivAt_id t).const_mul 32).div_const μ).sub_const 1)
    rw [mul_one] at h1
    exact (h1.mul (hh'.sub_const (h 0))).const_add (h 0)
  have hg0 : 0 ≤ g t := by
    rw [hgt]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hx1) (h0 0).le) (mul_nonneg hx0 (h0 t).le)
  have hBE : 0 ≤ B * Real.exp (K / 8) := mul_nonneg hB0 (Real.exp_pos _).le
  refine ⟨hg.differentiableAt, ?_, ?_, fun ht => ?_⟩
  · have h1 : μ ^ 2 ≤ K ^ 2 * g t := by
      rw [hgt]
      nlinarith [hh 0, hh t]
    nlinarith
  · rw [hg.deriv]
    have h1 : μ * |deriv σ x * (32 / μ) * (h t - h 0)| ≤ 32 * (B * Real.exp (K / 8)) * g t := by
      by_cases hx : x ≤ 0 ∨ 1 ≤ x
      · rw [hx.elim hσ0 hσ1]
        simp only [zero_mul, abs_zero, mul_zero]
        positivity
      push Not at hx
      have ht : |t - 0| ≤ μ / 16 := by
        have h1 : 0 < 32 * t / μ := by linarith [hx.1]
        have h2 : 32 * t / μ < 2 := by linarith [hx.2]
        rw [div_pos_iff_of_pos_right hμ] at h1
        rw [div_lt_iff₀ hμ] at h2
        rw [sub_zero, abs_of_pos (by linarith)]
        linarith
      have h1 : |h t - h 0| ≤ Real.exp (K / 8) * g t := by
        have h2 := hhE t 0 ht
        have h3 := hhE 0 t (abs_sub_comm t 0 ▸ ht)
        have h4 (r : ℝ) (h4 : h r ≤ Real.exp (K / 8) * h 0) (h5 : h r ≤ Real.exp (K / 8) * h t) :
            h r ≤ Real.exp (K / 8) * g t := by
          rw [hgt]
          linarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hx1),
            mul_le_mul_of_nonneg_left h5 hx0]
        have h5 := h4 t h2 (le_mul_of_one_le_left (h0 t).le hE)
        have h6 := h4 0 (le_mul_of_one_le_left (h0 0).le hE) h3
        exact abs_sub_le_iff.2 ⟨by linarith [h0 0], by linarith [h0 t]⟩
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 32 / μ)]
      calc μ * (|deriv σ x| * (32 / μ) * |h t - h 0|) = 32 * (|deriv σ x| * |h t - h 0|) := by
            field_simp
        _ ≤ 32 * (B * (Real.exp (K / 8) * g t)) := by
            gcongr
            exact hB x ⟨hx.1.le, hx.2.le⟩
        _ = _ := by ring
    have h2 : μ * |σ x * h'| ≤ 2 * K * g t := by
      have h3 : σ x * h t ≤ g t := by
        rw [hgt]
        exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hx1) (h0 0).le)
      rw [abs_mul, abs_of_nonneg hx0]
      calc μ * (σ x * |h'|) = σ x * (μ * |h'|) := by ring
        _ ≤ σ x * (2 * K * h t) := by gcongr
        _ = 2 * K * (σ x * h t) := by ring
        _ ≤ _ := by gcongr
    have h3 := mul_le_mul_of_nonneg_left
      (abs_add_le (deriv σ x * (32 / μ) * (h t - h 0)) (σ x * h')) hμ.le
    nlinarith [mul_nonneg (sq_nonneg K) hg0]
  · have h1 : x ≤ 0 := by
      rw [sub_nonpos, div_le_one hμ]
      linarith
    have h2 : σ x = 0 := Real.smoothTransition.zero_of_nonpos h1
    rw [hg.deriv, hσ0 h1, h2]
    ring

end SeibergWitten.HeegaardPlug
