/-
Bounds for the solutions along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Coercive

/-!
# Bounds for the potential

For a solution along a line of zeros with the constants `c` and `m` let `l` be at least `|c|` and
`(2 |m|² / κ) ^ (1 / 3)`. The squares of both parts of the spinor are bounded by the root of
`l² + |m|² |z|²`, and so is the square of the derivative of the potential. The part `β` is bounded
below by the same function if `c` is negative or small, and the part `α` is bounded below off the
core if `c` is positive. All these are comparisons with explicit functions.

## Main definition

* `SeibergWitten.ZeroLine.growth`: the root of `l² + |m|² |z|²`.

## Main results

* `SeibergWitten.ZeroLine.IsPotential.norm_profileSection_sq_le`,
  `SeibergWitten.ZeroLine.IsPotential.norm_betaSection_sq_le`: upper bounds of the spinor.
* `SeibergWitten.ZeroLine.IsPotential.le_norm_betaSection_sq`,
  `SeibergWitten.ZeroLine.IsPotential.le_norm_betaSection_sq_of_neg`,
  `SeibergWitten.ZeroLine.IsPotential.le_exp`: lower bounds.
* `SeibergWitten.ZeroLine.IsPotential.norm_fderiv_sq_le_of_le`,
  `SeibergWitten.ZeroLine.IsPotential.norm_fderiv_sq_le_of_pos`: the derivative of the potential.
-/

open Complex InnerProductSpace Laplacian Metric Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c l : ℝ} {m z : ℂ} {g : ℂ → ℝ}

/-- The size of the spinor: at the distance `r` from zero it is the root of `l² + |m|² r²`. -/
def growth (l : ℝ) (m z : ℂ) : ℝ := √(l ^ 2 + ‖m‖ ^ 2 * ‖z‖ ^ 2)

theorem le_growth (l : ℝ) (m z : ℂ) : l ≤ growth l m z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

theorem growth_sq (l : ℝ) (m z : ℂ) : growth l m z ^ 2 = l ^ 2 + ‖m‖ ^ 2 * ‖z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The functions for the comparison with the potential. -/
private theorem exists_comparison (hm : m ≠ 0) (hl : 0 < l) {k a : ℝ} (hk : 0 < k) (ha : 0 < a)
    (p q : ℝ) : ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧ ∀ z,
      Real.exp (2 * v z) = k * growth l m z ^ p * (a + ‖z‖ ^ 2) ^ q ∧
      Δ v z = p * (l ^ 2 * ‖m‖ ^ 2 / growth l m z ^ 4) + q * (2 * a / (a + ‖z‖ ^ 2) ^ 2) := by
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hT : 0 < (l / ‖m‖) ^ 2 := by positivity
  have hG (z : ℂ) : 0 < growth l m z := hl.trans_le (le_growth l m z)
  have h0 (z : ℂ) : growth l m z ^ 2 = ‖m‖ ^ 2 * ((l / ‖m‖) ^ 2 + ‖z‖ ^ 2) := by
    rw [growth_sq]
    field_simp
  have hL {T : ℝ} (hT : 0 < T) : ContDiff ℝ 2 fun z : ℂ => Real.log (T + ‖z‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity
  refine ⟨fun z => (Real.log k + p * Real.log ‖m‖) / 2 +
    p / 4 * Real.log ((l / ‖m‖) ^ 2 + ‖z‖ ^ 2) + q / 2 * Real.log (a + ‖z‖ ^ 2),
    (contDiff_const.add (contDiff_const.mul (hL hT))).add (contDiff_const.mul (hL ha)),
      fun z => ⟨?_, ?_⟩⟩
  · have h1 : 2 * Real.log (growth l m z) =
        2 * Real.log ‖m‖ + Real.log ((l / ‖m‖) ^ 2 + ‖z‖ ^ 2) := by
      rw [← Real.log_rpow hm0, ← Real.log_rpow (hG z), Real.rpow_two, Real.rpow_two, h0,
        Real.log_mul (by positivity) (by positivity)]
    rw [Real.rpow_def_of_pos (hG z), Real.rpow_def_of_pos (by positivity), ← Real.exp_log hk,
      ← Real.exp_add, ← Real.exp_add, Real.exp_log hk]
    congr 1
    linear_combination (-p / 2) * h1
  · have h2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ} (hT : 0 < T) (b : ℝ) :
        Δ (fun z : ℂ => f z + b * Real.log (T + ‖z‖ ^ 2)) z =
          Δ f z + b * (4 * T / (T + ‖z‖ ^ 2) ^ 2) :=
      (hf.contDiffAt.laplacian_add (contDiff_const.mul (hL hT)).contDiffAt).trans
        (congrArg _ ((laplacian_smul b (hL hT).contDiffAt).trans
          (congrArg (b * ·) (laplacian_log_add_norm_sq hT z))))
    rw [h2 (contDiff_const.add (contDiff_const.mul (hL hT))) ha, h2 contDiff_const hT,
      congrFun laplacian_const z, Pi.zero_apply, show growth l m z ^ 4 = (growth l m z ^ 2) ^ 2 by
        ring, h0]
    field_simp
    ring

/-- The Laplacian in the comparison is small. -/
private theorem div_growth_le (hκ : 0 < κ) (hl0 : 0 < l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (z : ℂ) :
    l ^ 2 * ‖m‖ ^ 2 / growth l m z ^ 4 ≤ κ * l / 2 := by
  have h1 := pow_le_pow_left₀ hl0.le (le_growth l m z) 4
  rw [div_le_iff₀ ((pow_pos hl0 4).trans_le h1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg l)]

theorem norm_sections_sq (m : ℂ) (g : ℂ → ℝ) (z : ℂ) :
    ‖profileSection g z‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (2 * g z) ∧
      ‖betaSection m g z‖ ^ 2 = ‖m‖ ^ 2 * (Real.exp (2 * g z))⁻¹ := by
  have h (t : ℝ) : ‖(Real.exp t : ℂ)‖ ^ 2 = Real.exp (2 * t) := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_two]
  rw [profileSection, betaSection, norm_mul, mul_pow, norm_mul, mul_pow, h, h, mul_neg,
    Real.exp_neg]
  exact ⟨rfl, rfl⟩

/-- **An upper bound** for the part `β` of the spinor. -/
theorem IsPotential.norm_betaSection_sq_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (z : ℂ) :
    ‖betaSection m g z‖ ^ 2 ≤ 2 * growth l m z := by
  have hG (z : ℂ) : 0 < growth l m z := hl0.trans_le (le_growth l m z)
  obtain ⟨v, hv, hvz⟩ := exists_comparison hm hl0 (k := ‖m‖ ^ 2 / 2) (by positivity) one_pos (-1) 0
  simp only [Real.rpow_neg_one, Real.rpow_zero, mul_one, zero_mul, add_zero, neg_one_mul] at hvz
  have hcharge (z : ℂ) : charge m z (v z) ≤ -(3 / 2 * growth l m z) := by
    have h1 := hG z
    rw [charge, Real.exp_neg, (hvz z).1]
    have h2 : ‖z‖ ^ 2 * (‖m‖ ^ 2 / 2 * (growth l m z)⁻¹) ≤ growth l m z / 2 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h1]
      linarith [growth_sq l m z, sq_nonneg l]
    have h3 : ‖m‖ ^ 2 * (‖m‖ ^ 2 / 2 * (growth l m z)⁻¹)⁻¹ = 2 * growth l m z := by field_simp
    linarith
  have h1 : v z ≤ g z := by
    refine le_of_laplacian_le (c := c) hκ hm hv (contDiff_infty.1 h.contDiff 2) (fun z => ?_)
        (fun z => (h.laplacian_eq z).le) ?_ z
    · rw [(hvz z).2]
      have h1 : charge m z (v z) - c ≤ -(l / 2) := by
        linarith [hcharge z, le_growth l m z, neg_abs_le c]
      linarith [mul_le_mul_of_nonneg_left h1 hκ.le, div_growth_le hκ hl0 hl z]
    · filter_upwards [h.tendsto.eventually_const_lt (show -(3 / 2 * l) < c by
        linarith [neg_abs_le c])] with z hz
      exact (hcharge z).trans ((neg_le_neg (mul_le_mul_of_nonneg_left (le_growth l m z)
        (by norm_num))).trans hz.le)
  have h2 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 zero_le_two)
  have h3 := hG z
  rw [(hvz z).1] at h2
  rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2).trans_eq ?_
  field_simp

/-- **An upper bound** for the potential. -/
theorem IsPotential.exp_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (z : ℂ) :
    Real.exp (2 * g z) ≤ 4 * growth l m z / ((4 * κ * l)⁻¹ + ‖z‖ ^ 2) := by
  have ha : 0 < (4 * κ * l)⁻¹ := by positivity
  set a := (4 * κ * l)⁻¹ with hadef
  obtain ⟨v, hv, hvz⟩ := exists_comparison hm hl0 (k := 4) (by positivity) ha 1 (-1)
  simp only [Real.rpow_neg_one, Real.rpow_one, one_mul, neg_one_mul, ← div_eq_mul_inv] at hvz
  have hcharge (z : ℂ) : charge m z (v z) = 4 * growth l m z * (‖z‖ ^ 2 / (a + ‖z‖ ^ 2)) -
      ‖m‖ ^ 2 * (a + ‖z‖ ^ 2) / (4 * growth l m z) := by
    rw [charge, Real.exp_neg, (hvz z).1, inv_div]
    ring
  have h1 (z : ℂ) (hz : a ≤ ‖z‖ ^ 2) : 3 / 2 * growth l m z ≤ charge m z (v z) := by
    have hG := hl0.trans_le (le_growth l m z)
    have h2 : 1 / 2 ≤ ‖z‖ ^ 2 / (a + ‖z‖ ^ 2) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith
    have h3 : ‖m‖ ^ 2 * (a + ‖z‖ ^ 2) / (4 * growth l m z) ≤ growth l m z / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [growth_sq l m z, sq_nonneg l, mul_le_mul_of_nonneg_left hz (sq_nonneg ‖m‖)]
    rw [hcharge]
    linarith [mul_le_mul_of_nonneg_left h2 hG.le]
  have h2 : g z ≤ v z := by
    refine le_of_laplacian_le (c := c) hκ hm (contDiff_infty.1 h.contDiff 2) hv
      (fun z => (h.laplacian_eq z).ge) (fun z => ?_) ?_ z
    · rw [(hvz z).2]
      have h3 := div_growth_le hκ hl0 hl z
      rcases le_or_gt a (‖z‖ ^ 2) with hz | hz
      · have h4 : 0 ≤ 2 * a / (a + ‖z‖ ^ 2) ^ 2 := by positivity
        have h5 : l / 2 ≤ charge m z (v z) - c := by
          linarith [h1 z hz, le_growth l m z, le_abs_self c]
        linarith [mul_le_mul_of_nonneg_left h5 hκ.le]
      · have hG := hl0.trans_le (le_growth l m z)
        have h4 : 2 * κ * l ≤ 2 * a / (a + ‖z‖ ^ 2) ^ 2 := by
          have h5 : (a + ‖z‖ ^ 2) ^ 2 ≤ (2 * a) ^ 2 := by gcongr; linarith
          refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity)
            (by positivity) h5)
          rw [hadef]
          field_simp
          norm_num
        have h5 : ‖m‖ ^ 2 * (a + ‖z‖ ^ 2) / (4 * growth l m z) ≤ l / 16 := by
          rw [div_le_iff₀ (by positivity)]
          have h6 : ‖m‖ ^ 2 * (a + ‖z‖ ^ 2) ≤ ‖m‖ ^ 2 * (2 * a) := by gcongr; linarith
          have h7 : ‖m‖ ^ 2 * (2 * a) ≤ l / 16 * (4 * l) := by
            rw [hadef, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
            linarith
          exact h6.trans (h7.trans (by gcongr; exact le_growth l m z))
        have h6 : -(17 / 16 * l) ≤ charge m z (v z) - c := by
          have h7 : 0 ≤ 4 * growth l m z * (‖z‖ ^ 2 / (a + ‖z‖ ^ 2)) := by positivity
          linarith [hcharge z, le_abs_self c]
        linarith [mul_le_mul_of_nonneg_left h6 hκ.le, mul_pos hκ hl0]
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop √a,
        h.tendsto.eventually_lt_const (show c < 3 / 2 * l by
          linarith [le_abs_self c])] with z hz2 hz
      refine hz.le.trans (le_trans ?_ (h1 z (Real.sqrt_le_left ?_ |>.1 hz2)))
      · exact mul_le_mul_of_nonneg_left (le_growth l m z) (by norm_num)
      · exact norm_nonneg z
  have h3 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 zero_le_two)
  rwa [(hvz z).1] at h3

/-- **A lower bound** for the potential if `c` is positive. -/
theorem IsPotential.le_exp (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
    (z : ℂ) : growth c m z / (2 * (4 / (κ * c) + ‖z‖ ^ 2)) ≤ Real.exp (2 * g z) := by
  have ha : 0 < 4 / (κ * c) := by positivity
  set a := 4 / (κ * c) with hadef
  obtain ⟨v, hv, hvz⟩ := exists_comparison hm hc (k := 1 / 2) (by positivity) ha 1 (-1)
  simp only [Real.rpow_neg_one, Real.rpow_one, one_mul, neg_one_mul, ← div_eq_mul_inv] at hvz
  have hcharge (z : ℂ) : charge m z (v z) - c ≤ -(c / 2) := by
    have hG := hc.trans_le (le_growth c m z)
    have h1 : ‖z‖ ^ 2 * (1 / 2 * growth c m z / (a + ‖z‖ ^ 2)) ≤ growth c m z / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [mul_pos hG ha]
    have h2 : 2 * growth c m z - 2 * c ≤ ‖m‖ ^ 2 * ((a + ‖z‖ ^ 2) / (1 / 2 * growth c m z)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h3 := growth_sq c m z
      have h4 := mul_le_mul_of_nonneg_left (le_growth c m z) hc.le
      linarith [mul_nonneg (sq_nonneg ‖m‖) ha.le]
    rw [charge, Real.exp_neg, (hvz z).1, inv_div]
    linarith [le_growth c m z]
  have h2 : v z ≤ g z := by
    refine le_of_laplacian_le (c := c) hκ hm hv (contDiff_infty.1 h.contDiff 2) (fun z => ?_)
      (fun z => (h.laplacian_eq z).le) ?_ z
    · rw [(hvz z).2]
      have h3 : 2 * a / (a + ‖z‖ ^ 2) ^ 2 ≤ κ * (c / 2) := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le
          (le_add_of_nonneg_right (sq_nonneg ‖z‖)) 2)).trans_eq ?_
        rw [hadef]
        field_simp
        norm_num
      have h4 : 0 ≤ c ^ 2 * ‖m‖ ^ 2 / growth c m z ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left (hcharge z) hκ.le]
    · filter_upwards [h.tendsto.eventually_const_lt (show c / 2 < c by linarith)] with z hz
      exact le_trans (by linarith [hcharge z]) hz.le
  have h3 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 zero_le_two)
  rw [(hvz z).1] at h3
  refine (le_of_eq ?_).trans h3
  field_simp

/-- **A lower bound** for the part `β` of the spinor if `c` is negative. -/
theorem IsPotential.neg_le_norm_betaSection_sq (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hc : c < 0) (z : ℂ) : -c ≤ ‖betaSection m g z‖ ^ 2 := by
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hc0 := neg_pos.2 hc
  have hE : Real.exp (2 * (Real.log (‖m‖ ^ 2 / -c) / 2)) = ‖m‖ ^ 2 / -c := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]
  have hcharge (z : ℂ) : charge m z (Real.log (‖m‖ ^ 2 / -c) / 2) =
      ‖z‖ ^ 2 * (‖m‖ ^ 2 / -c) + c := by
    rw [charge, Real.exp_neg, hE]
    field_simp
    ring
  have h2 : g z ≤ Real.log (‖m‖ ^ 2 / -c) / 2 := by
    refine le_of_laplacian_le (c := c) hκ hm (contDiff_infty.1 h.contDiff 2) contDiff_const
      (fun z => (h.laplacian_eq z).ge) (fun z => ?_) ?_ z
    · rw [congrFun laplacian_const z, Pi.zero_apply, hcharge, add_sub_cancel_right]
      positivity
    · filter_upwards [h.tendsto.eventually_le_const (lt_add_one c),
        tendsto_norm_cocompact_atTop.eventually_ge_atTop (√(-c) / ‖m‖)] with z hz hz2
      rw [hcharge, ← mul_div_assoc]
      refine hz.trans ?_
      rw [div_le_iff₀ hm0, Real.sqrt_le_left (by positivity), mul_pow] at hz2
      rw [add_comm, add_le_add_iff_right, le_div_iff₀ hc0, one_mul]
      exact hz2
  have h3 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 zero_le_two)
  rw [hE] at h3
  rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rwa [le_div_iff₀ hc0, mul_comm] at h3

/-- **An upper bound** for the part `α` of the spinor. -/
theorem IsPotential.norm_profileSection_sq_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (z : ℂ) :
    ‖profileSection g z‖ ^ 2 ≤ 4 * growth l m z := by
  have ha : 0 < (4 * κ * l)⁻¹ := by positivity
  have hG := hl0.trans_le (le_growth l m z)
  rw [(norm_sections_sq m g z).1]
  refine (mul_le_mul_of_nonneg_left (h.exp_le hκ hm hl0 hc hl z) (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_pos hG ha]

/-- **A lower bound** for the part `β` of the spinor if `c` is small. -/
theorem IsPotential.le_norm_betaSection_sq (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) {T : ℝ} (hT : 1 ≤ 4 * κ * T)
    (hlT : l ^ 3 ≤ T * ‖m‖ ^ 2) (z : ℂ) :
    growth l m z / (16 * κ * T) ≤ ‖betaSection m g z‖ ^ 2 := by
  have hG := hl0.trans_le (le_growth l m z)
  have h1 := h.exp_le hκ hm hl0 hc hl z
  rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) h1)
  have h2 : l ^ 2 / (4 * κ * T) ≤ ‖m‖ ^ 2 * (4 * κ * l)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlT (show 0 ≤ 4 * κ by positivity)]
  have h3 : ‖m‖ ^ 2 * ‖z‖ ^ 2 / (4 * κ * T) ≤ ‖m‖ ^ 2 * ‖z‖ ^ 2 :=
    div_le_self (by positivity) hT
  have h4 : growth l m z ^ 2 / (4 * κ * T) ≤ ‖m‖ ^ 2 * ((4 * κ * l)⁻¹ + ‖z‖ ^ 2) := by
    rw [growth_sq, add_div, mul_add]
    exact add_le_add h2 h3
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (le_of_eq ?_).trans h4
  field_simp
  norm_num

/-- **A lower bound** for the part `β` of the spinor if `c` is negative. -/
theorem IsPotential.le_norm_betaSection_sq_of_neg (hκ : 0 < κ) (hm : m ≠ 0)
    (h : IsPotential κ c m g) (hc : c < 0) (hl : 2 * ‖m‖ ^ 2 ≤ κ * (-c) ^ 3) (z : ℂ) :
    growth (-c) m z / 8 ≤ ‖betaSection m g z‖ ^ 2 := by
  have hc0 := neg_pos.2 hc
  have hG := hc0.trans_le (le_growth (-c) m z)
  have ha : 0 < (4 * κ * -c)⁻¹ := by positivity
  have h1 := h.neg_le_norm_betaSection_sq hκ hm hc z
  have h2 : ‖m‖ ^ 2 * ‖z‖ ^ 2 / (4 * growth (-c) m z) ≤ ‖betaSection m g z‖ ^ 2 := by
    rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv]
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _)
      (h.exp_le hκ hm hc0 (abs_of_neg hc).le hl z))
    rw [div_div_eq_mul_div]
    gcongr
    linarith
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 := growth_sq (-c) m z
  have h4 := mul_le_mul h1 (le_growth (-c) m z) hc0.le (sq_nonneg _)
  refine le_of_mul_le_mul_right ?_ hG
  linarith [mul_nonneg (sq_nonneg ‖betaSection m g z‖) hG.le]

/-- Nearby points have comparable absolute values. -/
private theorem norm_sq_le_add (z w : ℂ) : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w - z‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg w) (norm_le_norm_add_norm_sub' w z) 2
  linarith [sq_nonneg (‖z‖ - ‖w - z‖)]

/-- The growth changes little. -/
private theorem growth_le_mul (hl0 : 0 < l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) {z w : ℂ}
    (hw : κ * l * ‖w - z‖ ^ 2 ≤ 1) : growth l m w ≤ 2 * growth l m z := by
  have h2 : 2 * ‖m‖ ^ 2 * ‖w - z‖ ^ 2 ≤ l ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg l)]
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (hl0.le.trans (le_growth l m z)))
  rw [mul_pow, growth_sq, growth_sq]
  linarith [mul_le_mul_of_nonneg_left (norm_sq_le_add z w) (sq_nonneg ‖m‖), sq_nonneg l,
    mul_nonneg (sq_nonneg ‖m‖) (sq_nonneg ‖z‖)]

/-- The derivative of the potential, if the potential changes little nearby. -/
private theorem IsPotential.norm_fderiv_sq_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) {K : ℝ} (z : ℂ)
    (hK : ∀ w, κ * l * ‖w - z‖ ^ 2 ≤ 1 → |g w - g z| ≤ K / 2) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (K + 5) ^ 2 * growth l m z := by
  have hG := hl0.trans_le (le_growth l m z)
  have hr : 0 < √(κ * growth l m z) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(κ * growth l m z) ^ 2 = κ * growth l m z := Real.sq_sqrt (by positivity)
  have hnear (w : ℂ) (hw : w ∈ closedBall z (√(κ * growth l m z))⁻¹) : κ * l * ‖w - z‖ ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hw) 2
    rw [inv_pow, hr2] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_growth l m z) hκ.le
  have h1 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (f := fun w => g w - g z) (M := K / 2)
    (N := κ * (10 * growth l m z)) (inv_pos.2 hr) isOpen_univ (subset_univ _)
    ((contDiff_infty.1 h.contDiff 2).sub contDiff_const).contDiffOn (fun w hw => hK w (hnear w hw))
    (fun w hw => ?_)
  · rw [fderiv_sub_const, finrank_real_complex] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    have h2 : κ * (10 * growth l m z) * (√(κ * growth l m z))⁻¹ = 10 * √(κ * growth l m z) := by
      rw [← div_eq_mul_inv, div_eq_iff hr.ne']
      linear_combination -10 * hr2
    rw [h2, div_inv_eq_mul, Nat.cast_two]
    linear_combination (K + 5) ^ 2 * hr2
  · have h2 : Δ (fun w => g w - g z) w = Δ g w - 0 :=
      ((contDiff_infty.1 h.contDiff 2).contDiffAt.laplacian_sub contDiffAt_const).trans
        (congrArg _ (congrFun laplacian_const w))
    have h4 := growth_le_mul hl0 hl (hnear w hw)
    have h5 := h.norm_profileSection_sq_le hκ hm hl0 hc hl w
    have h6 := h.norm_betaSection_sq_le hκ hm hl0 hc hl w
    rw [(norm_sections_sq m g w).1] at h5
    rw [(norm_sections_sq m g w).2, ← Real.exp_neg] at h6
    rw [h2, sub_zero, h.laplacian_eq, norm_mul, Real.norm_of_nonneg hκ.le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hκ.le
    have h7 := abs_le.1 (hc.trans (le_growth l m z))
    have h8 : 0 ≤ ‖w‖ ^ 2 * Real.exp (2 * g w) := by positivity
    have h9 : 0 ≤ ‖m‖ ^ 2 * Real.exp (-(2 * g w)) := by positivity
    constructor <;> linarith

/-- Numbers with comparable exponentials. -/
private theorem abs_sub_le_of_exp {K s t : ℝ} (hK : 0 < K)
    (h1 : Real.exp (2 * s) ≤ K * Real.exp (2 * t)) (h2 : Real.exp (2 * t) ≤ K * Real.exp (2 * s)) :
    |s - t| ≤ Real.log K / 2 := by
  rw [← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp] at h1 h2
  refine abs_le.2 ⟨by linarith, by linarith⟩

/-- **The derivative of the potential** if the part `β` of the spinor is large. -/
theorem IsPotential.norm_fderiv_sq_le_of_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ z, δ * growth l m z ≤ ‖betaSection m g z‖ ^ 2) (z : ℂ) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (Real.log (4 / δ) + 5) ^ 2 * growth l m z := by
  have key {w z : ℂ} (hw : κ * l * ‖w - z‖ ^ 2 ≤ 1) :
      Real.exp (2 * g w) ≤ 4 / δ * Real.exp (2 * g z) := by
    have hG := hl0.trans_le (le_growth l m w)
    have h1 := hβ w
    have h2 := h.norm_betaSection_sq_le hκ hm hl0 hc hl z
    rw [(norm_sections_sq m g _).2, ← div_eq_mul_inv] at h1 h2
    rw [le_div_iff₀ (Real.exp_pos _)] at h1
    rw [div_le_iff₀ (Real.exp_pos _)] at h2
    have h3 := growth_le_mul hl0 hl ((congrArg (κ * l * · ^ 2) (norm_sub_rev z w)).trans_le hw)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    refine le_of_mul_le_mul_left ?_ hG
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * g z)).le
    linarith
  exact h.norm_fderiv_sq_le hκ hm hl0 hc hl z fun w hw =>
    abs_sub_le_of_exp (by positivity) (key hw) (key (by rwa [norm_sub_rev]))

/-- **The derivative of the potential** if `c` is positive. -/
theorem IsPotential.norm_fderiv_sq_le_of_pos (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hc : 0 < c) (hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (z : ℂ) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (Real.log 400 + 5) ^ 2 * growth c m z := by
  have key {w z : ℂ} (hw : κ * c * ‖w - z‖ ^ 2 ≤ 1) :
      Real.exp (2 * g w) ≤ 400 * Real.exp (2 * g z) := by
    have hG := hc.trans_le (le_growth c m z)
    have h1 := h.exp_le hκ hm hc (abs_of_pos hc).le hl w
    have h2 := h.le_exp hκ hm hc z
    have h3 := growth_le_mul hc hl hw
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ‖z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 / (κ * c) := by
      refine (norm_sq_le_add w z).trans ?_
      rw [norm_sub_rev, add_le_add_iff_left, le_div_iff₀ (by positivity)]
      linarith
    have h5 : 4 / (κ * c) + ‖z‖ ^ 2 ≤ 25 * ((4 * κ * c)⁻¹ + ‖w‖ ^ 2) := by
      have h6 : 25 * (4 * κ * c)⁻¹ = 4 / (κ * c) + 2 / (κ * c) + 1 / (4 * (κ * c)) := by
        field_simp
        norm_num
      have h7 : 0 ≤ 1 / (4 * (κ * c)) := by positivity
      linarith [sq_nonneg ‖w‖]
    have h6 := mul_le_mul h3 h5 (by positivity) (by positivity)
    linarith
  exact h.norm_fderiv_sq_le hκ hm hc (abs_of_pos hc).le hl z fun w hw =>
    abs_sub_le_of_exp (by positivity) (key hw) (key (by rwa [norm_sub_rev]))

end SeibergWitten.ZeroLine
