/-
Hills whose bottom is not much deeper than the place where they are measured.
-/
import Canon.Lemmas.MonopoleFloer.Push.Hill
import Canon.Lemmas.MonopoleFloer.Push.HillPoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hills with a flat bottom

The profiles of hills have a given height and a given value at the end of the inner slope.  The
bottom, at zero, can be as close below this value as one likes.

## Main result

* `Supplements.Monopole.exists_isHillProfile_lt`
-/

open scoped ContDiff
open Set intervalIntegral MonopoleFloer

noncomputable section

namespace Supplements.Monopole

/-- There are increasing functions which are the identity above a number and fall by little below
it. -/
private theorem exists_flat (b : ℝ) {M η : ℝ} (hM : 0 < M) (hη : 0 < η) : ∃ Θ : ℝ → ℝ,
    ContDiff ℝ ∞ Θ ∧ (∀ y, 0 < deriv Θ y) ∧ (∀ y, b ≤ y → Θ y = y) ∧ b - η < Θ (b - M) := by
  set δ := min (η / (4 * M)) 1 with hδ
  set ε := min (η / 4) M with hε
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hε0 : 0 < ε := lt_min (by positivity) hM
  have hδM : δ * M ≤ η / 4 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le).trans_eq (by
    field_simp)
  let w (t : ℝ) : ℝ := δ + (1 - δ) * Real.smoothTransition ((t - b) / ε + 1)
  have hw : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const _).add
      contDiff_const)))
  have hw1 (t : ℝ) : δ ≤ w t ∧ w t ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((t - b) / ε + 1)
    have h1 := Real.smoothTransition.le_one ((t - b) / ε + 1)
    have h2 : 0 ≤ 1 - δ := sub_nonneg.2 (min_le_right _ _)
    exact ⟨le_add_of_nonneg_right (mul_nonneg h2 h0),
      (add_le_add_right (mul_le_of_le_one_right h2 h1) δ).trans_eq (add_sub_cancel _ _)⟩
  have hi (x y : ℝ) : IntervalIntegrable w MeasureTheory.volume x y :=
    hw.continuous.intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun y => b + ∫ t in b..y, w t) (w x) x :=
    (integral_hasDerivAt_right (hi _ _) (hw.continuous.stronglyMeasurableAtFilter _ _)
      hw.continuous.continuousAt).const_add b
  refine ⟨fun y => b + ∫ t in b..y, w t, contDiff_infty_iff_deriv.2
    ⟨fun x => (hd x).differentiableAt, by
      rwa [show deriv (fun y => b + ∫ t in b..y, w t) = w from funext fun x => (hd x).deriv]⟩,
    fun y => (hd y).deriv ▸ hδ0.trans_le (hw1 y).1, fun y hy => ?_, ?_⟩
  · have h1 : ∫ t in b..y, w t = ∫ t in b..y, (1 : ℝ) := integral_congr fun t ht => by
      rw [uIcc_of_le hy] at ht
      have h2 : 1 ≤ (t - b) / ε + 1 := le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 ht.1) hε0.le)
      simp [w, Real.smoothTransition.one_of_one_le h2]
    simp [h1]
  · have h1 : ‖∫ t in b - M..b - ε, w t‖ ≤ δ * |b - ε - (b - M)| :=
      norm_integral_le_of_norm_le_const fun t ht => by
        rw [uIoc_of_le (by linarith [min_le_right (η / 4) M])] at ht
        have h2 : (t - b) / ε + 1 ≤ 0 := by
          rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hε0]
          linarith [ht.2]
        simp [w, Real.smoothTransition.zero_of_nonpos h2, abs_of_pos hδ0]
    have h2 : ‖∫ t in b - ε..b, w t‖ ≤ 1 * |b - (b - ε)| :=
      norm_integral_le_of_norm_le_const fun t _ => by
        rw [Real.norm_of_nonneg (hδ0.le.trans (hw1 t).1)]
        exact (hw1 t).2
    rw [abs_of_nonneg (by linarith [min_le_right (η / 4) M])] at h1
    rw [sub_sub_cancel, one_mul, abs_of_pos hε0] at h2
    have h3 := integral_add_adjacent_intervals (hi (b - M) (b - ε)) (hi (b - ε) b)
    have h4 := (le_abs_self _).trans h1
    have h5 := (le_abs_self _).trans h2
    have h6 := mul_pos hδ0 hε0
    beta_reduce
    rw [integral_symm, ← h3]
    linarith [min_le_left (η / 4) M]

/-- **Hills** whose bottom is not much deeper than the place where they are measured. -/
theorem exists_isHillProfile_lt {C K η : ℝ} (hC : 0 < C) (hK : 0 < K) (hη : 0 < η) :
    ∃ k, IsHillProfile k C K ∧ -(C + η) < k 0 := by
  obtain ⟨k, hk⟩ := exists_isHillProfile hC hK
  have h0 := hk.strictMonoOn (by norm_num : (0 : ℝ) ∈ Iic (1 / 2))
    (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) (by norm_num)
  rw [hk.apply_quarter] at h0
  obtain ⟨Θ, h1, h2, h3, h4⟩ := exists_flat (-C) (sub_pos.2 h0) hη
  have hd (x : ℝ) : deriv (Θ ∘ k) x = deriv Θ (k x) * deriv k x :=
    deriv_comp x (h1.differentiable (by simp) _) (hk.contDiff.differentiable (by simp) _)
  refine ⟨Θ ∘ k, ⟨h1.comp hk.contDiff, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.comp_apply, hk.eq_zero x hx, h3 _ (by linarith)]
  · rw [hd]
    exact mul_neg_of_pos_of_neg (h2 _) (hk.deriv_neg x hx)
  · rw [hd]
    exact mul_pos (h2 _) (hk.deriv_pos x hx)
  · rw [Function.comp_apply, hk.apply_half, h3 _ (by linarith)]
  · rw [Function.comp_apply, hk.apply_quarter, h3 _ le_rfl]
  · rw [sub_sub_cancel] at h4
    rw [Function.comp_apply]
    linarith

end Supplements.Monopole
