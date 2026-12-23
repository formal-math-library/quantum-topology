/-
Stirling's formula for the complex Gamma function.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Stirling's formula for the complex Gamma function

For `w` off the negative real axis, `Γ(w) = √(2π) exp ((w - 1/2) log w - w + μ(w))`, where
`μ(w) = ∑ₙ ((w + n + 1/2)(log (w + n + 1) - log (w + n)) - 1)`.  It follows that, up to a power
of `2 + |z|`, `|Γ(1 + z)|` is `exp (Re (z log z) - Re z)` for `Re z ≥ 0`, and that `|1/Γ(1 + z)|`
is at most the inverse of this for all `z` in the closed upper half plane.
-/

noncomputable section

open Complex Filter Topology
open scoped Real

namespace SixJ

/-- One step of the remainder in Stirling's formula. -/
def stirlingStep (w : ℂ) : ℂ :=
  (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- The remainder in Stirling's formula. -/
def stirlingRem (w : ℂ) : ℂ :=
  ∑' n : ℕ, stirlingStep (w + n)

/-- The elementary factor `exp ((w - 1/2) log w - w)` of Stirling's formula. -/
def stirlingMain (w : ℂ) : ℂ :=
  exp ((w - 1 / 2) * log w - w)

/-- Off the closed negative real axis the logarithm of `w + 1` is that of `w` plus that of
`1 + 1/w`. -/
theorem log_add_one_sub_log {w : ℂ} (hw : w ∈ slitPlane) :
    log (w + 1) - log w = log (1 + w⁻¹) := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  have h1 : w + 1 ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_left h] at hw
    norm_num [mem_slitPlane_iff] at hw
  have h2 : 1 + w⁻¹ ≠ 0 := fun h => h1 (by field_simp at h; linear_combination h)
  have he : exp (log (w + 1) - log w) = exp (log (1 + w⁻¹)) := by
    rw [exp_sub, exp_log h1, exp_log h0, exp_log h2]
    field_simp
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
  suffices k = 0 by simpa [this] using hk
  have hkim := congrArg im hk
  simp [log_im] at hkim
  have hd : |arg (w + 1) - arg w| < π := by
    rcases lt_trichotomy w.im 0 with hi | hi | hi
    · have a1 : arg (w + 1) < 0 := arg_neg_iff.2 (by simpa using hi)
      have a2 : arg w < 0 := arg_neg_iff.2 hi
      rw [abs_lt]
      constructor <;> linarith [neg_pi_lt_arg (w + 1), neg_pi_lt_arg w]
    · have hr : 0 < w.re := (mem_slitPlane_iff.1 hw).resolve_right (not_not.2 hi)
      rw [show arg (w + 1) = 0 from arg_eq_zero_iff.2 ⟨by simp; linarith, by simpa using hi⟩,
        show arg w = 0 from arg_eq_zero_iff.2 ⟨hr.le, hi⟩]
      simpa using Real.pi_pos
    · have a1 : 0 ≤ arg (w + 1) := arg_nonneg_iff.2 (by simpa using hi.le)
      have a3 : arg (w + 1) < π :=
        lt_of_le_of_ne (arg_le_pi _) fun h => by
          simpa [hi.ne'] using (arg_eq_pi_iff.1 h).2
      have a2 : 0 ≤ arg w := arg_nonneg_iff.2 hi.le
      have a4 : arg w < π :=
        lt_of_le_of_ne (arg_le_pi _) fun h => by simpa [hi.ne'] using (arg_eq_pi_iff.1 h).2
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  have c1 := arg_le_pi (1 + w⁻¹)
  have c2 := neg_pi_lt_arg (1 + w⁻¹)
  by_contra hk0
  rcases lt_or_gt_of_ne hk0 with h | h
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith [Real.pi_pos]

/-- A step of the remainder is quadratically small. -/
theorem norm_stirlingStep_le {w : ℂ} (hw : w ∈ slitPlane) (h2 : 2 ≤ ‖w‖) :
    ‖stirlingStep w‖ ≤ 2 / ‖w‖ ^ 2 := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hz2 : ‖w⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, inv_le_comm₀ hn (by norm_num)]
    linarith
  have hz : ‖w⁻¹‖ < 1 := lt_of_le_of_lt hz2 (by norm_num)
  have h := norm_log_sub_logTaylor_le 2 hz
  have ht : logTaylor 3 w⁻¹ = w⁻¹ - w⁻¹ ^ 2 / 2 := by
    simp [logTaylor, Finset.sum_range_succ]
    ring
  rw [ht] at h
  set R := log (1 + w⁻¹) - (w⁻¹ - w⁻¹ ^ 2 / 2) with hR
  have hR' : ‖R‖ ≤ ‖w⁻¹‖ ^ 3 := by
    refine h.trans ?_
    have : (1 - ‖w⁻¹‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖w⁻¹‖ ^ (2 + 1) * (1 - ‖w⁻¹‖)⁻¹ / (2 + 1)
        ≤ ‖w⁻¹‖ ^ (2 + 1) * 2 / (2 + 1) := by gcongr
      _ ≤ ‖w⁻¹‖ ^ 3 := by
          norm_num
          linarith [inv_nonneg.2 (pow_nonneg hn.le 3)]
  have e : stirlingStep w = -(w⁻¹ ^ 2) / 4 + (w + 1 / 2) * R := by
    rw [stirlingStep, log_add_one_sub_log hw, hR]
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hw2 : ‖w + 1 / 2‖ ≤ ‖w‖ + 1 / 2 := (norm_add_le _ _).trans (by norm_num)
  have a : ‖-(w⁻¹ ^ 2) / 4‖ = ‖w‖⁻¹ ^ 2 / 4 := by simp
  rw [a, norm_mul]
  calc ‖w‖⁻¹ ^ 2 / 4 + ‖w + 1 / 2‖ * ‖R‖
      ≤ ‖w‖⁻¹ ^ 2 / 4 + (‖w‖ + 1 / 2) * ‖w⁻¹‖ ^ 3 := by gcongr
    _ ≤ 2 / ‖w‖ ^ 2 := by
        have hi : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hi' : 0 ≤ ‖w‖⁻¹ := inv_nonneg.2 hn.le
        have e1 : (‖w‖ + 1 / 2) * ‖w⁻¹‖ ^ 3 = ‖w‖⁻¹ ^ 2 + ‖w‖⁻¹ ^ 3 / 2 := by
          rw [norm_inv]
          field_simp
        have e2 : 2 / ‖w‖ ^ 2 = 2 * ‖w‖⁻¹ ^ 2 := by field_simp
        rw [e1, e2]
        nlinarith [mul_le_mul_of_nonneg_left hi (pow_nonneg hi' 2)]

theorem exp_stirlingStep {w : ℂ} (hw : w ∈ slitPlane) :
    exp (stirlingStep w) * (w * stirlingMain w) = stirlingMain (w + 1) := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  rw [stirlingMain, stirlingMain, stirlingStep]
  conv_lhs => rw [show w * exp ((w - 1 / 2) * log w - w) =
    exp (log w) * exp ((w - 1 / 2) * log w - w) from by rw [exp_log h0]]
  rw [← exp_add, ← exp_add]
  ring_nf

theorem add_natCast_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) (n : ℕ) :
    w + n ∈ slitPlane := by
  rcases mem_slitPlane_iff.1 hw with h | h
  · exact mem_slitPlane_iff.2 (Or.inl (by simp; positivity))
  · exact mem_slitPlane_iff.2 (Or.inr (by simpa using h))

theorem Gamma_ne_zero_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : Gamma w ≠ 0 :=
  Gamma_ne_zero fun m h => by
    rcases mem_slitPlane_iff.1 hw with h' | h' <;> simp [h] at h'
    linarith [m.cast_nonneg (α := ℝ)]

/-- Telescoping of the remainder. -/
theorem Gamma_div_stirlingMain_eq {w : ℂ} (hw : w ∈ slitPlane) (n : ℕ) :
    Gamma w / stirlingMain w =
      exp (∑ i ∈ Finset.range n, stirlingStep (w + i)) * (Gamma (w + n) / stirlingMain (w + n)) :=
          by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, exp_add, mul_assoc]
    congr 1
    have hn := add_natCast_mem_slitPlane hw n
    have h := exp_stirlingStep hn
    have hG := Gamma_add_one (w + n) (slitPlane_ne_zero hn)
    push_cast
    rw [show w + ((n : ℂ) + 1) = w + n + 1 from by ring, hG, ← h]
    field_simp [stirlingMain, exp_ne_zero, slitPlane_ne_zero hn]

/-- Far to the right the ratio to the elementary factor tends to `√(2π)`. -/
theorem tendsto_Gamma_div_stirlingMain {w : ℂ} (hw : w ∈ slitPlane) :
    Tendsto (fun n : ℕ => Gamma (w + n) / stirlingMain (w + n)) atTop (𝓝 (√(2 * π) : ℝ)) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have hE : Tendsto (fun n : ℕ => -(w + n + 1 / 2) * log (1 + (w + 1) / n) + w + 1) atTop
      (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => (n : ℂ) * ((w + 1) / n)) atTop (𝓝 (w + 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      field_simp [(Nat.cast_ne_zero.2 hn.ne' : (n : ℂ) ≠ 0)]
    have h1 := tendsto_nat_mul_log_one_add_of_tendsto hg
    have h0 : Tendsto (fun n : ℕ => (w + 1) / (n : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℂ) _
    have h2 : Tendsto (fun n : ℕ => log (1 + (w + 1) / n)) atTop (𝓝 0) := by
      have h := (continuousAt_clog (one_mem_slitPlane)).tendsto.comp
        (by simpa using h0.const_add 1 : Tendsto (fun n : ℕ => 1 + (w + 1) / (n : ℂ)) atTop (𝓝 1))
      simpa [Function.comp_def] using h
    have := ((h1.add (h2.const_mul (w + 1 / 2))).neg.add_const (w + 1))
    simp only [mul_zero, add_zero, neg_add_cancel] at this
    exact this.congr fun n => by ring
  have hS : Tendsto (fun n : ℕ => ((Stirling.stirlingSeq n * √2 : ℝ) : ℂ)) atTop
      (𝓝 (√(2 * π) : ℝ)) := by
    rw [show √(2 * π) = √π * √2 by rw [mul_comm, Real.sqrt_mul Real.pi_pos.le]]
    exact (continuous_ofReal.tendsto _).comp (Stirling.tendsto_stirlingSeq_sqrt_pi.mul_const _)
  have hG : Tendsto (fun n : ℕ => Gamma w / GammaSeq w n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Gamma w)).div (GammaSeq_tendsto_Gamma w)
      (Gamma_ne_zero_of_mem_slitPlane hw)
    rwa [div_self (Gamma_ne_zero_of_mem_slitPlane hw)] at h
  have := (hG.mul hS).mul ((continuous_exp.tendsto 0).comp hE)
  rw [exp_zero, one_mul, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hprod : Gamma (w + (n + 1 : ℕ)) =
      Gamma w * ∏ j ∈ Finset.range (n + 1), (w + j) := by
    generalize n + 1 = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _
        (slitPlane_ne_zero (add_natCast_mem_slitPlane hw m)), ih, Finset.prod_range_succ]
      ring
  have hlog : log (w + (n + 1 : ℕ)) = (Real.log n : ℝ) + log (1 + (w + 1) / n) := by
    have hne : 1 + (w + 1) / n ≠ 0 := by
      intro h
      apply slitPlane_ne_zero (add_natCast_mem_slitPlane hw (n + 1))
      field_simp at h
      push_cast
      linear_combination h
    rw [← log_ofReal_mul hnR hne]
    congr 1
    push_cast
    field_simp
    ring
  have hst : ((Stirling.stirlingSeq n * √2 : ℝ) : ℂ) =
      (n.factorial : ℂ) * exp ((n : ℂ) - (n + 1 / 2) * (Real.log n : ℝ)) := by
    rw [show (n : ℂ) - (n + 1 / 2) * (Real.log n : ℝ) =
      (((n : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
      ← ofReal_natCast, ← ofReal_mul]
    congr 1
    rw [Stirling.stirlingSeq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, Real.exp_sub,
      add_mul, Real.exp_add, mul_comm (n : ℝ) (Real.log n), ← Real.rpow_def_of_pos hnR,
      mul_comm (1 / 2 : ℝ) (Real.log n), ← Real.rpow_def_of_pos hnR, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, ← Real.exp_nat_mul, mul_one]
    field_simp
  have hpow : (n : ℂ) ^ w = exp (w * (Real.log n : ℝ)) := by
    rw [cpow_def_of_ne_zero hnC, mul_comm, ← natCast_log]
  simp only [Function.comp, GammaSeq]
  rw [hprod, stirlingMain, hlog, hst, hpow]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  set L := log (1 + (w + 1) / n)
  set l := ((Real.log n : ℝ) : ℂ)
  have e : exp ((n : ℂ) - (n + 1 / 2) * l) * exp (-(w + n + 1 / 2) * L + w + 1) =
      exp (w * l) / exp ((w + (n + 1 : ℕ) - 1 / 2) * (l + L) - (w + (n + 1 : ℕ))) := by
    rw [← exp_add, ← exp_sub]
    congr 1
    push_cast
    ring
  rw [mul_assoc (Gamma w / _), mul_assoc (n.factorial : ℂ), e]
  field_simp

theorem summable_stirlingStep {w : ℂ} (hw : w ∈ slitPlane) :
    Summable fun n : ℕ => stirlingStep (w + n) := by
  have h0 : Summable fun n : ℕ => 8 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)) |>.mul_left (8 : ℝ)
    exact this.congr fun n => by push_cast; ring
  refine h0.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (⌈2 * ‖w‖⌉₊ + 5)] with n hn
  have hn' : 2 * ‖w‖ + 5 ≤ (n : ℝ) :=
    (add_le_add_left (Nat.le_ceil _) 5).trans (by exact_mod_cast hn)
  have hb : ((n : ℝ) + 1) / 2 ≤ ‖w + n‖ := by
    have h := norm_sub_norm_le (n : ℂ) (-w)
    simp [norm_neg] at h
    rw [add_comm w]
    linarith
  refine (norm_stirlingStep_le (add_natCast_mem_slitPlane hw n)
    (by linarith [norm_nonneg w])).trans ?_
  calc 2 / ‖w + n‖ ^ 2 ≤ 2 / (((n : ℝ) + 1) / 2) ^ 2 := by gcongr
    _ = 8 / ((n : ℝ) + 1) ^ 2 := by field_simp; ring

/-- **Stirling's formula** with its remainder. -/
theorem Gamma_eq_stirling {w : ℂ} (hw : w ∈ slitPlane) :
    Gamma w = (√(2 * π) : ℝ) * stirlingMain w * exp (stirlingRem w) := by
  have h := ((continuous_exp.tendsto _).comp (summable_stirlingStep hw).hasSum.tendsto_sum_nat).mul
    (tendsto_Gamma_div_stirlingMain hw)
  have h' : Gamma w / stirlingMain w = exp (stirlingRem w) * (√(2 * π) : ℝ) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n => Gamma_div_stirlingMain_eq hw n) h
  rw [div_eq_iff (by simp [stirlingMain])] at h'
  rw [h']
  ring

/-- On the half plane `1 ≤ Re w` the remainder is bounded. -/
theorem exists_norm_stirlingRem_le :
    ∃ C, ∀ w : ℂ, 1 ≤ w.re → ‖stirlingRem w‖ ≤ C := by
  have hs : Summable fun n : ℕ => 2 / ((n : ℝ) + 2) ^ 2 := by
    have := (summable_nat_add_iff 2).2
      (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)) |>.mul_left (2 : ℝ)
    exact this.congr fun n => by push_cast; ring
  refine ⟨31 + ∑' n : ℕ, 2 / ((n : ℝ) + 2) ^ 2, fun w hw => ?_⟩
  have hwm : w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by linarith))
  have hstep : ‖stirlingStep w‖ ≤ 31 := by
    rcases le_total 2 ‖w‖ with h | h
    · refine (norm_stirlingStep_le hwm h).trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have hl : ∀ v : ℂ, 1 ≤ v.re → ‖v‖ ≤ 3 → ‖log v‖ ≤ 6 := fun v hv hv' => by
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        have h1 : 1 ≤ ‖v‖ := hv.trans (re_le_norm v)
        have h2 := Real.log_nonneg h1
        have h3 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ‖v‖)
        rw [log_re, log_im, abs_of_nonneg h2]
        linarith [abs_arg_le_pi v, Real.pi_lt_four]
      rw [stirlingStep]
      have a : ‖w + 1 / 2‖ ≤ 5 / 2 :=
        (norm_add_le _ _).trans (by norm_num; linarith)
      have b1 := hl w hw (by linarith)
      have b2 := hl (w + 1) (by simp; linarith) ((norm_add_le _ _).trans (by simp; linarith))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_one]
      have b : ‖log (w + 1) - log w‖ ≤ 12 := (norm_sub_le _ _).trans (by linarith)
      calc ‖w + 1 / 2‖ * ‖log (w + 1) - log w‖ + 1 ≤ 5 / 2 * 12 + 1 := by gcongr
        _ ≤ 31 := by norm_num
  have hsum := summable_stirlingStep hwm
  have hb : ∀ n : ℕ, ‖stirlingStep (w + (n + 1 : ℕ))‖ ≤ 2 / ((n : ℝ) + 2) ^ 2 := fun n => by
    have : (n : ℝ) + 2 ≤ ‖w + (n + 1 : ℕ)‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp
      linarith
    refine (norm_stirlingStep_le (add_natCast_mem_slitPlane hwm _)
      (le_trans (by linarith [n.cast_nonneg (α := ℝ)]) this)).trans ?_
    gcongr
  rw [stirlingRem, hsum.tsum_eq_zero_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using hstep
  · exact tsum_of_norm_bounded hs.hasSum hb

/-- The remainder tends to zero along `k w_k` when `w_k` stays bounded and away from the real
axis. -/
theorem tendsto_stirlingRem {w : ℕ → ℂ} {e B : ℝ} (he : 0 < e)
    (hw : ∀ᶠ k : ℕ in atTop, e ≤ |(w k).im| ∧ ‖w k‖ ≤ B) :
    Tendsto (fun k : ℕ => stirlingRem (k * w k)) atTop (𝓝 0) := by
  have hev : ∀ᶠ k : ℕ in atTop, e ≤ |(w k).im| ∧ ‖w k‖ ≤ B ∧ 2 ≤ (k : ℝ) * e := by
    filter_upwards [hw, (tendsto_natCast_atTop_atTop (R :=
        ℝ)).eventually_ge_atTop (2 / e)] with k h c
    exact ⟨h.1, h.2, (div_le_iff₀ he).1 c⟩
  have hB : 0 < B := by
    obtain ⟨k, h1, h2, -⟩ := hev.exists
    exact (he.trans_le (h1.trans (abs_im_le_norm _))).trans_le h2
  set c := min (1 / 2) (e / (2 * B)) with hcdef
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have key : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ‖stirlingStep ((k : ℂ) * w k + n)‖ ≤
      2 / (max ((k : ℝ) * e) (c * n)) ^ 2 := by
    filter_upwards [hev] with k ⟨hi, hb, hk⟩ n
    have him : (k : ℝ) * e ≤ |((k : ℂ) * w k + n).im| := by
      simp [abs_mul, mul_im]
      gcongr
    have hge := him.trans (abs_im_le_norm _)
    have hm : (k : ℂ) * w k + n ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inr fun h => by rw [h, abs_zero] at him; linarith)
    have hn' : c * n ≤ ‖(k : ℂ) * w k + n‖ := by
      rcases le_total (2 * (k * B)) (n : ℝ) with hn | hn
      · have h := norm_sub_norm_le (n : ℂ) (-((k : ℂ) * w k))
        simp [norm_neg] at h
        have hkb : (k : ℝ) * ‖w k‖ ≤ k * B := by gcongr
        rw [add_comm]
        nlinarith [min_le_left (1 / 2) (e / (2 * B)), n.cast_nonneg (α := ℝ)]
      · refine le_trans ?_ hge
        calc c * n ≤ e / (2 * B) * (2 * (k * B)) := by
              gcongr
              exact min_le_right _ _
          _ = k * e := by field_simp
    refine (norm_stirlingStep_le hm (hk.trans hge)).trans ?_
    have : 0 < max ((k : ℝ) * e) (c * n) := lt_max_of_lt_left (by linarith)
    gcongr
    exact max_le hge hn'
  have hs : Summable fun n : ℕ => 2 / (max 1 (c * n)) ^ 2 := by
    refine ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left
      (2 / c ^ 2)).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.norm_of_nonneg (by positivity)]
    calc 2 / max 1 (c * (n : ℝ)) ^ 2 ≤ 2 / (c * n) ^ 2 := by
          gcongr
          exact le_max_right _ _
      _ = 2 / c ^ 2 * (1 / (n : ℝ) ^ 2) := by field_simp
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (k : ℕ) (n : ℕ) => stirlingStep ((k : ℂ) * w k + n)) (g := fun _ => (0 : ℂ))
    (bound := fun n : ℕ => 2 / (max 1 (c * n)) ^ 2) (𝓕 := atTop) hs ?_ ?_
  · simpa [stirlingRem] using h
  · intro n
    refine squeeze_zero_norm' (a := fun k : ℕ => 2 / ((k : ℝ) * e) ^ 2) ?_ ?_
    · filter_upwards [key, hev] with k hk hk'
      refine (hk n).trans ?_
      have : 0 < (k : ℝ) * e := by linarith [hk'.2.2]
      gcongr
      exact le_max_left _ _
    · refine tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ?_)
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity)
  · filter_upwards [key, hev] with k hk hk' n
    refine (hk n).trans ?_
    gcongr
    linarith [hk'.2.2]

/-- `Re (w log w)`, continued to the whole plane. -/
def xLogX (w : ℂ) : ℝ :=
  w.re * Real.log ‖w‖ - w.im * arg w

theorem xLogX_eq (w : ℂ) : xLogX w = (w * log w).re := by
  simp [xLogX, mul_re, log_re, log_im]

theorem continuousOn_xLogX : ContinuousOn xLogX {w : ℂ | 0 ≤ w.im} := by
  intro w _
  rcases eq_or_ne w.im 0 with hi | hi
  · have h1 : ContinuousWithinAt (fun v : ℂ => v.im * arg v) {w | 0 ≤ w.im} w := by
      have hb : ∀ v : ℂ, ‖v.im * arg v‖ ≤ π * |v.im| := fun v => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm π]
        gcongr
        exact abs_arg_le_pi v
      have hlim : Tendsto (fun v : ℂ => π * |v.im|) (𝓝[{w | 0 ≤ w.im}] w) (𝓝 0) := by
        have := (continuous_im.abs.const_mul π).tendsto w
        simp [hi] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa [ContinuousWithinAt, hi] using squeeze_zero_norm hb hlim
    have h2 : ContinuousWithinAt (fun v : ℂ => v.re * Real.log ‖v‖) {w | 0 ≤ w.im} w := by
      rcases eq_or_ne w 0 with rfl | hw0
      · have hlim : Tendsto (fun v : ℂ => |‖v‖ * Real.log ‖v‖|) (𝓝 0) (𝓝 0) := by
          simpa using ((Real.continuous_mul_log.comp continuous_norm).abs).tendsto (0 : ℂ)
        have : Tendsto (fun v : ℂ => v.re * Real.log ‖v‖) (𝓝 0) (𝓝 0) :=
          squeeze_zero_norm (fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_norm]
            gcongr
            exact abs_re_le_norm v) hlim
        simpa [ContinuousWithinAt] using this.mono_left nhdsWithin_le_nhds
      · exact (continuous_re.continuousAt.mul
          (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hw0))).continuousWithinAt
    exact h2.sub h1
  · have hm : w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hi)
    exact ((continuous_re.continuousAt.mul (continuous_norm.continuousAt.log
      (norm_ne_zero_iff.2 (slitPlane_ne_zero hm)))).sub
      (continuous_im.continuousAt.mul (continuousAt_arg hm))).continuousWithinAt

/-- The reflection of `Re (w log w)` in the closed upper half plane. -/
theorem xLogX_neg {w : ℂ} (hi : 0 ≤ w.im) : xLogX w + xLogX (-w) = -(π * w.im) := by
  rcases hi.eq_or_lt with h | h
  · simp [xLogX, ← h]
  · simp [xLogX, arg_neg_eq_arg_sub_pi_of_im_pos h]
    ring

/-- Two-sided bound of the Gamma function on the right half plane. -/
theorem exists_abs_log_norm_Gamma_le :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re →
      |Real.log ‖Gamma (1 + z)‖ - (xLogX z - z.re)| ≤ C * (1 + Real.log (1 + ‖z‖)) := by
  obtain ⟨C, hC⟩ := exists_norm_stirlingRem_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  refine ⟨C + 30, by linarith, fun z hz => ?_⟩
  have hw : 1 ≤ (1 + z).re := by simp; linarith
  have hm : 1 + z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by linarith))
  have hn1 : 1 ≤ ‖1 + z‖ := hw.trans (re_le_norm _)
  set L := Real.log (1 + ‖z‖)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [norm_nonneg z])
  have hl2 : Real.log ‖1 + z‖ ≤ L :=
    Real.log_le_log (by linarith) ((norm_add_le _ _).trans (by simp))
  have hl1 := Real.log_nonneg hn1
  have hG : Real.log ‖Gamma (1 + z)‖ = Real.log (√(2 * π)) +
      ((1 + z - 1 / 2) * log (1 + z) - (1 + z)).re + (stirlingRem (1 + z)).re := by
    rw [Gamma_eq_stirling hm, norm_mul, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
      stirlingMain, norm_exp, norm_exp, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  have hsq : |Real.log √(2 * π)| ≤ 4 := by
    have h1 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    rw [Real.log_sqrt (by linarith), abs_of_nonneg (by
      have := Real.log_nonneg h1
      positivity)]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * π)
    linarith [Real.pi_lt_four]
  have hkey : ‖z * (log (1 + z) - log z)‖ ≤ 20 := by
    rcases le_total 2 ‖z‖ with h | h
    · have hzm : z ∈ slitPlane := by
        rcases hz.lt_or_eq with h' | h'
        · exact mem_slitPlane_iff.2 (Or.inl h')
        · refine mem_slitPlane_iff.2 (Or.inr fun h'' => ?_)
          rw [show z = 0 from Complex.ext h'.symm h''] at h
          norm_num at h
      rw [add_comm, log_add_one_sub_log hzm, norm_mul]
      have hinv : ‖z⁻¹‖ ≤ 1 / 2 := by
        rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc ‖z‖ * ‖log (1 + z⁻¹)‖ ≤ ‖z‖ * (3 / 2 * ‖z⁻¹‖) := by
            gcongr
            exact norm_log_one_add_half_le_self hinv
        _ ≤ 20 := by
            rw [norm_inv, mul_comm (3 / 2 : ℝ), ← mul_assoc, mul_inv_cancel₀ (by linarith)]
            norm_num
    · rw [mul_sub]
      refine (norm_sub_le _ _).trans ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have b1 : ‖log (1 + z)‖ ≤ 5 := by
          refine (norm_le_abs_re_add_abs_im _).trans ?_
          rw [log_re, log_im, abs_of_nonneg hl1]
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ‖1 + z‖)
          have h3 : ‖1 + z‖ ≤ 3 := (norm_add_le _ _).trans (by simp; linarith)
          have : |arg (1 + z)| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
          linarith [Real.pi_lt_four]
        have b2 : ‖z * log z‖ ≤ 10 := by
          rw [norm_mul]
          refine le_trans (mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im _) hp.le) ?_
          rw [log_re, log_im, mul_add]
          have c1 : ‖z‖ * |Real.log ‖z‖| ≤ 2 := by
            rcases le_total ‖z‖ 1 with h1 | h1
            · have := Real.abs_log_mul_self_lt ‖z‖ hp h1
              rw [abs_mul, abs_norm, mul_comm] at this
              linarith
            · rw [abs_of_nonneg (Real.log_nonneg h1)]
              nlinarith [Real.log_le_sub_one_of_pos hp]
          have c2 : ‖z‖ * |arg z| ≤ 8 := by
            nlinarith [abs_arg_le_pi z, Real.pi_lt_four, abs_nonneg (arg z)]
          linarith
        rw [norm_mul]
        nlinarith [norm_nonneg (log (1 + z))]
  have h1 := abs_le.1 ((abs_re_le_norm _).trans hkey)
  have h2 := abs_le.1 ((abs_re_le_norm _).trans (hC _ hw))
  have h3 := abs_le.1 hsq
  have e : ((1 + z - 1 / 2) * log (1 + z) - (1 + z)).re =
      (z * (log (1 + z) - log z)).re + xLogX z + Real.log ‖1 + z‖ / 2 - 1 - z.re := by
    rw [xLogX_eq, show (1 + z - 1 / 2) * log (1 + z) - (1 + z) =
      z * (log (1 + z) - log z) + z * log z + log (1 + z) / 2 - (1 + z) by ring]
    simp [log_re]
    ring
  rw [hG, e, abs_le]
  have : 0 ≤ (C + 30) * L := by positivity
  constructor <;> nlinarith

/-- Bound of the reciprocal Gamma function on the closed upper half plane. -/
theorem exists_norm_inv_Gamma_le :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im →
      ‖(Gamma (1 + z))⁻¹‖ ≤
        Real.exp (-(xLogX z - z.re) + C * (1 + Real.log (1 + ‖z‖))) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_log_norm_Gamma_le
  have hball : IsCompact {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} :=
    ((isCompact_closedBall (0 : ℂ) 1).inter_right
        (isClosed_le continuous_const continuous_im)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const continuous_im))
      fun z hz => ⟨by simpa using hz.1, hz.2⟩
  obtain ⟨B, hB⟩ := hball.exists_bound_of_continuousOn
    (f := fun z : ℂ => ‖(Gamma (1 + z))⁻¹‖ * Real.exp (xLogX z - z.re))
    (((differentiable_one_div_Gamma.continuous.comp
      (continuous_const.add continuous_id)).norm.continuousOn).mul
      ((continuousOn_xLogX.mono fun z hz => hz.2).sub continuous_re.continuousOn).rexp)
  refine ⟨max (C + 1) (max B 0), le_max_of_le_left (by linarith), fun z hi => ?_⟩
  set K := max (C + 1) (max B 0) with hK
  set L := Real.log (1 + ‖z‖)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [norm_nonneg z])
  have hKC : C + 1 ≤ K := le_max_left _ _
  rcases le_or_gt 0 z.re with hr | hr
  · have hne : Gamma (1 + z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [norm_inv, ← Real.exp_log (norm_pos_iff.2 hne), ← Real.exp_neg]
    gcongr
    have := abs_le.1 (hC z hr)
    nlinarith
  rcases le_or_gt ‖z‖ 1 with hs | hs
  · have h := hB z ⟨hs, hi⟩
    rw [Real.norm_of_nonneg (by positivity)] at h
    have hKB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖(Gamma (1 + z))⁻¹‖
        = ‖(Gamma (1 + z))⁻¹‖ * Real.exp (xLogX z - z.re) * Real.exp (-(xLogX z - z.re)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp K * Real.exp (-(xLogX z - z.re)) := by
          gcongr
          linarith [Real.add_one_le_exp K]
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hR : (Gamma (1 + z))⁻¹ = Gamma (1 + -z) * (Complex.sin (π * -z) / (π * -z)) := by
      have hne : Gamma (-z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hr)
      have h := Gamma_mul_Gamma_one_sub (-z)
      rw [sub_neg_eq_add] at h
      have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      rw [show 1 + -z = -z + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hz0)]
      rcases eq_or_ne (Gamma (1 + z)) 0 with h1 | h1
      · rw [h1, mul_zero, eq_comm, div_eq_zero_iff] at h
        rcases h with h | h
        · exact absurd h hπ
        · simp [h1]
          right
          left
          simpa using h
      · have hs0 : Complex.sin (π * -z) ≠ 0 := fun h2 => by
          rw [h2, div_zero] at h
          exact mul_ne_zero hne h1 h
        rw [eq_div_iff hs0] at h
        generalize Complex.sin (π * -z) = S at h hs0 ⊢
        field_simp
        linear_combination -h
    have hgne : Gamma (1 + -z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hsin : ‖Complex.sin (π * -z)‖ ≤ Real.exp (π * z.im) := by
      rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp, norm_exp]
      simp [mul_re]
      have hπ : 0 ≤ π * z.im := mul_nonneg Real.pi_pos.le hi
      linarith [Real.exp_le_exp.2 (neg_le_self hπ)]
    have hden : 1 ≤ ‖(π : ℂ) * -z‖ := by
      simp [Real.pi_pos.le, abs_of_nonneg]
      nlinarith [Real.pi_gt_three]
    have h3 := abs_le.1 (hC (-z) (by simpa using hr.le))
    rw [norm_neg, neg_re] at h3
    have hx := xLogX_neg hi
    rw [hR, norm_mul, norm_div, ← Real.exp_log (norm_pos_iff.2 hgne)]
    calc Real.exp (Real.log ‖Gamma (1 + -z)‖) * (‖Complex.sin (π * -z)‖ / ‖(π : ℂ) * -z‖)
        ≤ Real.exp (Real.log ‖Gamma (1 + -z)‖) * Real.exp (π * z.im) := by
          gcongr
          exact (div_le_self (norm_nonneg _) hden).trans hsin
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)

end SixJ
