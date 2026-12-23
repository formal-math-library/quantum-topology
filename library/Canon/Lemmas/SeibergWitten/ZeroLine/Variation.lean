/-
The potential of the solutions along a line of zeros changes slowly with the constant.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Dependence
import Canon.Lemmas.SeibergWitten.ZeroLine.UpperBound

/-!
# The derivative of the potential in the constant

The potential of a solution along a line of zeros grows with the constant `c`. We compare it with
sums of the potential for one constant and of barriers. So its derivative in `c` is at most a
multiple of the inverse of the square root of `|m| ^ (4 / 3) + c²`.

## Main result

* `SeibergWitten.ZeroLine.exists_abs_deriv_le`: the bound of the derivative.
-/

open Filter InnerProductSpace Laplacian Real Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c c' ε B : ℝ} {m : ℂ} {g g' : ℂ → ℝ}

private theorem charge_add_le (m z : ℂ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    charge m z t + 2 * s * (‖z‖ ^ 2 * exp (2 * t)) ≤ charge m z (t + s) := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * s))
    (show 0 ≤ ‖z‖ ^ 2 * exp (2 * t) by positivity)
  have h2 : ‖m‖ ^ 2 * exp (-(2 * (t + s))) ≤ ‖m‖ ^ 2 * exp (-(2 * t)) := by gcongr; linarith
  rw [charge, charge, mul_add 2 t, exp_add, ← mul_assoc (‖z‖ ^ 2)]
  rw [mul_add 2 t] at h2
  linarith

private theorem charge_sub_le (m z : ℂ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    charge m z (t - s) + 2 * s * (‖m‖ ^ 2 * exp (-(2 * t))) ≤ charge m z t := by
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * s))
    (show 0 ≤ ‖m‖ ^ 2 * exp (-(2 * t)) by positivity)
  have h2 : ‖z‖ ^ 2 * exp (2 * (t - s)) ≤ ‖z‖ ^ 2 * exp (2 * t) := by gcongr; linarith
  have h3 : -(2 * (t - s)) = -(2 * t) + 2 * s := by ring
  rw [charge, charge, h3, exp_add, ← mul_assoc (‖m‖ ^ 2)]
  linarith

/-- The potential grows with the constant. -/
theorem IsPotential.le_of_lt (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (h' : IsPotential κ c' m g') (hc : c < c') (z : ℂ) : g z ≤ g' z := by
  refine le_of_laplacian_le hκ hm (contDiff_infty.1 h.contDiff 2) (contDiff_infty.1 h'.contDiff 2)
    (fun z => ?_) (fun z => (h'.laplacian_eq z).le) ?_ z
  · rw [h.laplacian_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hc.le _) hκ.le
  · filter_upwards [h.tendsto.eventually_lt_const (show c < (c + c') / 2 by linarith),
      h'.tendsto.eventually_const_lt (show (c + c') / 2 < c' by linarith)] with z h1 h2
    exact (h1.trans h2).le

/-- The growth of the potential where `β` is large. -/
private theorem IsPotential.sub_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hε : 0 < ε) (h' : IsPotential κ (c - ε) m g') (hB : 0 ≤ B)
    (hβ : ∀ z, 1 ≤ B * (‖m‖ ^ 2 * exp (-(2 * g z)))) (z : ℂ) : g z - ε * B ≤ g' z := by
  have h1 (z : ℂ) : charge m z (g z - ε * B) + 2 * ε ≤ charge m z (g z) := by
    have h2 := charge_sub_le m z (g z) (mul_nonneg hε.le hB)
    have h3 := mul_le_mul_of_nonneg_left (hβ z) hε.le
    linarith
  have h2 := contDiff_infty.1 h.contDiff 2
  refine le_of_laplacian_le (c := c - ε) hκ hm (u := fun z => g z - ε * B)
    (h2.sub contDiff_const) (contDiff_infty.1 h'.contDiff 2) (fun z => ?_)
    (fun z => (h'.laplacian_eq z).le) ?_ z
  · have h3 : Δ (fun z => g z - ε * B) z = Δ g z - 0 :=
      (h2.contDiffAt.laplacian_sub contDiffAt_const).trans
        (congrArg _ (congrFun laplacian_const z))
    rw [h3, h.laplacian_eq, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have h4 := h1 z
    rw [charge.eq_def m z (g z)] at h4
    linarith
  · filter_upwards [h.tendsto.eventually_lt_const (show c < c + ε / 2 by linarith),
      h'.tendsto.eventually_const_lt (show c - ε - ε / 2 < c - ε by linarith)] with z h3 h4
    have h5 := h1 z
    rw [charge.eq_def m z (g z)] at h5
    exact le_trans (by linarith) h4.le

/-- For a negative constant `β` is large. -/
private theorem IsPotential.neg_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : c < 0)
    (z : ℂ) : -c ≤ ‖m‖ ^ 2 * exp (-(2 * g z)) := by
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hc0 : 0 < -c := neg_pos.2 hc
  set t : ℝ := log (‖m‖ ^ 2 / -c) / 2 with ht
  have h1 : ‖m‖ ^ 2 * exp (-(2 * t)) = -c := by
    rw [ht, mul_div_cancel₀ _ two_ne_zero, exp_neg, exp_log (by positivity)]
    field_simp
  have h2 : g z ≤ t := by
    refine le_of_laplacian_le (v := fun _ => t) hκ hm (contDiff_infty.1 h.contDiff 2)
      contDiff_const (fun z => (h.laplacian_eq z).ge) (fun z => ?_) ?_ z
    · rw [laplacian_const, Pi.zero_apply, charge, h1]
      exact mul_nonneg hκ.le (by linarith [show 0 ≤ ‖z‖ ^ 2 * exp (2 * t) by positivity])
    · filter_upwards [h.tendsto.eventually_lt_const (lt_add_one c),
        (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (exp (-t))] with z h3 h4
      have h5 : 1 ≤ ‖z‖ ^ 2 * exp (2 * t) := by
        have h6 := pow_le_pow_left₀ (exp_pos _).le h4 2
        rw [← exp_nat_mul] at h6
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h6 (exp_pos _).le)
        rw [← exp_add]
        simp
      rw [charge.eq_def m z t, h1]
      exact h3.le.trans (by linarith)
  rw [← h1]
  gcongr

/-- For a positive constant `α` is large off the origin. -/
private theorem IsPotential.le_exp (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
    {σ : ℝ} (hσ : 0 < σ) (hσc : κ * c * σ ^ 2 = 2) {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hq0 : Tendsto q (cocompact ℂ) (𝓝 0)) (hqz : ∀ z, 0 < q z ∧ q z ^ 2 * (σ ^ 2 + ‖z‖ ^ 2) = 1 ∧
      Δ (fun w => log (q w)) z = -2 * σ ^ 2 * q z ^ 4) (z : ℂ) :
    c * q z ^ 2 ≤ exp (2 * g z) := by
  have h1 (z : ℂ) : exp (2 * (log c / 2 + log (q z))) = c * q z ^ 2 := by
    rw [mul_add, mul_div_cancel₀ _ two_ne_zero, exp_add, exp_log hc, ← Nat.cast_two (R := ℝ),
      exp_nat_mul, exp_log (hqz z).1]
  have h2 (z : ℂ) : charge m z (log c / 2 + log (q z)) =
      c - c * (σ ^ 2 * q z ^ 2) - ‖m‖ ^ 2 * (c * q z ^ 2)⁻¹ := by
    rw [charge, exp_neg, h1]
    linear_combination c * (hqz z).2.1
  have hl : ContDiff ℝ 2 fun z => log (q z) :=
    (contDiff_infty.1 hq 2).log fun z => (hqz z).1.ne'
  have h3 : log c / 2 + log (q z) ≤ g z := by
    refine le_of_laplacian_le (u := fun z => log c / 2 + log (q z)) hκ hm (contDiff_const.add hl)
      (contDiff_infty.1 h.contDiff 2) (fun z => ?_) (fun z => (h.laplacian_eq z).le) ?_ z
    · have h4 : Δ (fun z => log c / 2 + log (q z)) z = 0 + Δ (fun z => log (q z)) z :=
        (contDiffAt_const.laplacian_add hl.contDiffAt).trans
          (congrArg (· + _) (congrFun laplacian_const z))
      have h5 : 0 ≤ κ * (‖m‖ ^ 2 * (c * q z ^ 2)⁻¹) := by positivity
      have h6 := mul_nonneg (sq_nonneg (q z)) (mul_nonneg (sq_nonneg (q z)) (sq_nonneg ‖z‖))
      rw [h4, (hqz z).2.2, h2]
      linear_combination h5 + 2 * h6 - q z ^ 2 * hσc + 2 * q z ^ 2 * (hqz z).2.1
    · have h4 : Tendsto (fun z => c * q z ^ 2) (cocompact ℂ) (𝓝 0) := by
        simpa using (hq0.pow 2).const_mul c
      filter_upwards [h4.eventually_lt_const (show 0 < ‖m‖ ^ 2 by positivity),
        h.tendsto.eventually_const_lt (sub_one_lt c)] with z h5 h6
      rw [h2]
      have h7 := (hqz z).1
      have h8 : 1 ≤ ‖m‖ ^ 2 * (c * q z ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact h5.le
      refine le_trans ?_ h6.le
      linarith [show 0 ≤ c * (σ ^ 2 * q z ^ 2) by positivity]
  rw [← h1]
  gcongr

private theorem laplacian_add_add_mul {f h : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (a b : ℝ) (z : ℂ) : Δ (fun w => f w + (a + b * h w)) z = Δ f z + b * Δ h z := by
  have h1 : ContDiff ℝ 2 fun w => b * h w := contDiff_const.mul hh
  have h2 : Δ (fun w => a + b * h w) z = Δ (fun _ : ℂ => a) z + Δ (fun w => b * h w) z :=
    contDiffAt_const.laplacian_add h1.contDiffAt
  have h3 : Δ (fun w => b * h w) z = b * Δ h z := laplacian_smul b hh.contDiffAt
  have h4 : Δ (fun w => f w + (a + b * h w)) z = Δ f z + Δ (fun w => a + b * h w) z :=
    hf.contDiffAt.laplacian_add (contDiff_const.add h1).contDiffAt
  rw [h4, h2, h3, laplacian_const, Pi.zero_apply, zero_add]

/-- The growth of the potential for a positive constant. -/
private theorem IsPotential.le_add (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
    (hε : 0 < ε) (h' : IsPotential κ (c + ε) m g') (z : ℂ) : g' z ≤ g z + ε * (2 / c) := by
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ, 0 < σ ∧ κ * c * σ ^ 2 = 2 := by
    refine ⟨√(2 / (κ * c)), sqrt_pos.2 (by positivity), ?_⟩
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  obtain ⟨q, hq, hq0, hqz⟩ := exists_profile hσ
  have h1 := h.le_exp hκ hm hc hσ hσc hq hq0 fun z => ⟨(hqz z).1, (hqz z).2.1, (hqz z).2.2.1⟩
  set w : ℂ → ℝ := fun z => σ ^ 2 * q z ^ 2 with hw
  have hw0 (z : ℂ) : 0 ≤ w z := by positivity
  have hw1 (z : ℂ) : w z ≤ 1 := by
    rw [← (hqz z).2.1, hw]
    linarith [show 0 ≤ q z ^ 2 * ‖z‖ ^ 2 by positivity]
  have h2 (z : ℂ) : 2 * ε * (1 - w z ^ 2) ≤
      2 * (ε / c * (1 + w z)) * (‖z‖ ^ 2 * exp (2 * g z)) := by
    have h3 := mul_le_mul_of_nonneg_left (h1 z) (sq_nonneg ‖z‖)
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * (ε / c * (1 + w z)) by have := hw0 z; positivity)
    refine le_trans (le_of_eq ?_) h4
    have h5 : ‖z‖ ^ 2 * q z ^ 2 = 1 - w z := by linear_combination (hqz z).2.1
    rw [mul_left_comm (‖z‖ ^ 2), h5]
    field_simp
    ring
  have h3 (z : ℂ) : charge m z (g z) + 2 * ε * (1 - w z ^ 2) ≤
      charge m z (g z + ε / c * (1 + w z)) := by
    have := charge_add_le m z (g z) (s := ε / c * (1 + w z)) (by have := hw0 z; positivity)
    linarith [h2 z]
  have hgs := contDiff_infty.1 h.contDiff 2
  have hws : ContDiff ℝ 2 fun z => q z ^ 2 := (contDiff_infty.1 hq 2).pow 2
  have hv (z : ℂ) : g z + ε / c * (1 + w z) = g z + (ε / c + ε / c * σ ^ 2 * q z ^ 2) := by
    rw [hw]
    ring
  have h4 : g' z ≤ g z + ε / c * (1 + w z) := by
    refine le_of_laplacian_le (v := fun z => g z + ε / c * (1 + w z)) hκ hm
      (contDiff_infty.1 h'.contDiff 2) ?_ (fun z => (h'.laplacian_eq z).ge) (fun z => ?_) ?_ z
    · simp only [hv]
      exact hgs.add (contDiff_const.add (contDiff_const.mul hws))
    · have h5 : Δ (fun z => g z + ε / c * (1 + w z)) z =
          Δ g z + ε / c * σ ^ 2 * Δ (fun z => q z ^ 2) z := by
        simp only [hv]
        exact laplacian_add_add_mul hgs hws _ _ z
      have h6 : ε / c * σ ^ 2 * (4 * q z ^ 4 - 8 * σ ^ 2 * q z ^ 6) =
          κ * ε * (2 * w z ^ 2 - 4 * w z ^ 3) := by
        rw [hw]
        field_simp
        linear_combination (-(2 * q z ^ 4 * (1 - 2 * σ ^ 2 * q z ^ 2))) * hσc
      have h7 : 4 * w z ^ 2 - 4 * w z ^ 3 ≤ 1 := by
        have h8 := mul_nonneg (mul_nonneg (hw0 z) (sub_nonneg.2 (hw1 z))) (sub_nonneg.2 (hw1 z))
        linarith [sq_nonneg (2 * w z - 1)]
      rw [h5, (hqz z).2.2.2.2, h6, h.laplacian_eq]
      have h8 := mul_le_mul_of_nonneg_left (h3 z) hκ.le
      have h9 := mul_le_mul_of_nonneg_left h7 (mul_pos hκ hε).le
      rw [charge.eq_def m z (g z)] at h8
      linarith
    · have h5 : Tendsto (fun z => w z ^ 2) (cocompact ℂ) (𝓝 0) := by
        simpa using ((hq0.pow 2).const_mul (σ ^ 2)).pow 2
      filter_upwards [h5.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num),
        h'.tendsto.eventually_lt_const (show c + ε < c + ε + ε / 4 by linarith),
        h.tendsto.eventually_const_lt (show c - ε / 4 < c by linarith)] with z h6 h7 h8
      have h9 := mul_le_mul_of_nonneg_left h6.le hε.le
      have h10 := h3 z
      rw [charge.eq_def m z (g z)] at h10
      refine h7.le.trans ?_
      linarith
  refine h4.trans (add_le_add_right ?_ _)
  rw [mul_div_assoc', mul_comm ε, mul_div_assoc, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [hw1 z]) (by positivity)

/-- **The potential changes slowly** with the constant. -/
theorem exists_abs_deriv_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {G : ℝ → ℂ → ℝ}, m ≠ 0 →
    (∀ c, IsPotential κ c m (G c)) → ∀ c z,
      |deriv (fun c => G c z) c| * √(‖m‖ ^ (4 / 3 : ℝ) + c ^ 2) ≤ C := by
  obtain ⟨K, hK, hexp⟩ := exists_exp_sq_le hκ
  refine ⟨4 + 4 * K, by positivity, fun {m G} hm hG c z => ?_⟩
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  obtain ⟨a, ha, ha2, ha3⟩ : ∃ a, 0 < a ∧ ‖m‖ ^ (4 / 3 : ℝ) = a ^ 2 ∧ ‖m‖ ^ 2 = a ^ 3 := by
    refine ⟨‖m‖ ^ (2 / 3 : ℝ), by positivity, ?_, ?_⟩
    · rw [← rpow_natCast, ← rpow_mul hm0.le]
      norm_num
    · rw [← rpow_natCast (‖m‖ ^ (2 / 3 : ℝ)), ← rpow_mul hm0.le]
      norm_num
  have hd : HasDerivAt (fun c => G c z) (deriv (fun c => G c z) c) c := by
    refine DifferentiableAt.hasDerivAt ?_
    exact ((contDiff_of_isPotential hκ hm hG).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) c
  set f := deriv (fun c => G c z) c
  have hf0 : 0 ≤ f := by
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact smul_nonneg (inv_pos.2 ht).le (sub_nonneg.2
      ((hG c).le_of_lt hκ hm (hG (c + t)) (lt_add_of_pos_right c ht) z))
  have hB {B : ℝ} (hB : 0 ≤ B) (h : ∀ z, 1 ≤ B * (‖m‖ ^ 2 * exp (-(2 * G c z)))) : f ≤ B := by
    refine le_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : IsPotential κ (c - -t) m (G (c + t)) := by
      rw [sub_neg_eq_add]
      exact hG _
    have h2 := (hG c).sub_le hκ hm (neg_pos.2 ht) h1 hB h z
    rw [smul_eq_mul, inv_mul_eq_div, div_le_iff_of_neg ht]
    linarith
  rw [abs_of_nonneg hf0, ha2]
  set l := √(a ^ 2 + c ^ 2) with hl
  have hl2 : l ^ 2 = a ^ 2 + c ^ 2 := sq_sqrt (by positivity)
  have hl0 : 0 < l := sqrt_pos.2 (by positivity)
  have hle {b D : ℝ} (hb : 0 < b) (hab : a ≤ b) (hcb : |c| ≤ b) (h : f ≤ D / b) :
      f * l ≤ 2 * D := by
    have h1 : l ≤ 2 * b := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith [pow_le_pow_left₀ ha.le hab 2, sq_le_sq' (abs_le.1 hcb).1 (abs_le.1 hcb).2,
        sq_nonneg b]
    refine (mul_le_mul h h1 hl0.le (hf0.trans h)).trans_eq ?_
    field_simp
  rcases lt_or_ge a c with h1 | h1
  · have hc : 0 < c := ha.trans h1
    refine (hle hc h1.le (abs_of_pos hc).le ?_).trans (show 2 * 2 ≤ _ by linarith)
    refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h2 := (hG c).le_add hκ hm hc ht (hG (c + t)) z
    rw [smul_eq_mul, inv_mul_le_iff₀ ht]
    linarith
  rcases lt_or_ge c (-a) with h2 | h2
  · have hc : 0 < -c := ha.trans (lt_neg_of_lt_neg h2)
    refine (hle hc (lt_neg_of_lt_neg h2).le (abs_of_neg (neg_pos.1 hc)).le
      (hB (by positivity) fun z => ?_)).trans (show 2 * 1 ≤ _ by linarith)
    rw [one_div_mul_eq_div, one_le_div hc]
    exact (hG c).neg_le hκ hm (neg_pos.1 hc) z
  · refine (hle ha le_rfl (abs_le.2 ⟨h2, h1⟩) (hB (B := 2 * K / a) (by positivity)
      fun z => ?_)).trans (show 2 * (2 * K) ≤ _ by linarith)
    have h3 : exp (2 * G c z) ≤ 2 * K * a ^ 2 := by
      have h4 := hexp hm (hG c) z
      rw [← exp_nat_mul, Nat.cast_two, ha2] at h4
      refine h4.trans ?_
      linarith [mul_le_mul_of_nonneg_left (sq_le_sq' h2 h1) hK.le]
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-(2 * G c z))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h4
    refine h4.trans_eq ?_
    rw [ha3]
    field_simp

end SeibergWitten.ZeroLine
