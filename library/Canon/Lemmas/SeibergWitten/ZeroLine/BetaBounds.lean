/-
The part of the solutions along a line of zeros that is small near the line.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds

/-!
# The small part of the solutions along a line of zeros

The spinor of the solutions along a line of zeros has two parts. The second is as large as the
perturbation allows, unless the component of the perturbation along the line is positive. Then it is
small near the line, and we give its size.

## Main result

* `SeibergWitten.ZeroLine.exists_norm_betaSection_bounds`: the size of the second part.
-/

open Complex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- If the size of `β` is that of the perturbation, all bounds hold. -/
private theorem bounds_of_le {c : ℝ} {m z : ℂ} {S b K L : ℝ} (hm : m ≠ 0) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hS : S = fieldSize c m z) (h1 : S ≤ K * b ^ 2) (h2 : b ^ 2 ≤ K * S)
    (h3 : |c| ≤ L * ‖m‖ ^ (2 / 3 : ℝ)) :
    √S ≤ (K + 1) * b ∧ ‖m‖ * (‖z‖ + (√S)⁻¹) ≤ (2 * (K + 1)) * (b * √S) ∧
      b * √S ≤ (K + 1) * (L + 2) ^ 2 * (‖m‖ * (‖z‖ + (√S)⁻¹)) := by
  have hm0 := norm_pos_iff.2 hm
  have hS0 : 0 < S := by
    rw [hS, fieldSize]
    positivity
  have hr := Real.sqrt_pos.2 hS0
  have hrS := Real.mul_self_sqrt hS0.le
  have hK1 : K ≤ (K + 1) ^ 2 := by nlinarith
  have k1 : √S ≤ (K + 1) * b := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    rw [mul_pow]
    gcongr
  have k2 : b ≤ (K + 1) * √S := by
    refine (abs_le_of_sq_le_sq' (h2.trans ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hS0.le]
    gcongr
  -- the third root
  obtain ⟨q, hq, hq3, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 3 = ‖m‖ ∧ ‖m‖ ^ (2 / 3 : ℝ) = q ^ 2 := by
    refine ⟨‖m‖ ^ (1 / 3 : ℝ), by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      norm_num
  rw [hq2] at h3
  have hS' : S = |c| + ‖m‖ * ‖z‖ + q ^ 2 := by rw [hS, fieldSize, hq2]
  have hqS : q ≤ √S := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hS']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨k1, ?_, ?_⟩
  · have h4 : ‖m‖ * (√S)⁻¹ ≤ S := by
      rw [← div_eq_mul_inv, div_le_iff₀ hr, ← hq3, pow_succ]
      refine mul_le_mul ?_ hqS hq.le hS0.le
      rw [hS']
      exact le_add_of_nonneg_left (by positivity)
    have h5 : ‖m‖ * ‖z‖ ≤ S := by
      rw [hS']
      linarith [abs_nonneg c, sq_nonneg q]
    have h6 := mul_le_mul_of_nonneg_right k1 hr.le
    rw [hrS] at h6
    linarith
  · have h4 := mul_le_mul_of_nonneg_right k2 hr.le
    rw [mul_assoc, hrS] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
    have h5 : 0 ≤ ‖m‖ * ‖z‖ := by positivity
    have h6 : 0 ≤ ‖m‖ * (√S)⁻¹ := by positivity
    rw [mul_add]
    rcases le_total (‖m‖ * ‖z‖) (q ^ 2) with h7 | h7
    · have h8 : S ≤ (L + 2) * q ^ 2 := by rw [hS']; linarith
      have h9 : √S ≤ (L + 2) * q := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, h8.trans ?_⟩
        rw [mul_pow]
        gcongr
        nlinarith
      have h10 : q ^ 2 ≤ (L + 2) * (‖m‖ * (√S)⁻¹) := by
        rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hr, ← hq3]
        refine (mul_le_mul_of_nonneg_left h9 (sq_nonneg q)).trans_eq (by ring)
      calc S ≤ (L + 2) * q ^ 2 := h8
        _ ≤ (L + 2) * ((L + 2) * (‖m‖ * (√S)⁻¹)) := by gcongr
        _ = (L + 2) ^ 2 * (‖m‖ * (√S)⁻¹) := by ring
        _ ≤ (L + 2) ^ 2 * (‖m‖ * ‖z‖ + ‖m‖ * (√S)⁻¹) := by
          gcongr
          linarith
    · have h8 : S ≤ (L + 2) * (‖m‖ * ‖z‖) := by
        have h9 := mul_le_mul_of_nonneg_left h7 hL
        rw [hS']
        linarith
      refine h8.trans (mul_le_mul (by nlinarith) (by linarith) h5 (by positivity))

/-- The bounds if the component along the line is positive. -/
private theorem bounds_of_exp {κ c T S G b E M z r : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hT : 2 ≤ T)
    (hz : 0 ≤ z) (hG : 0 < G) (hcS : c ≤ S) (hGS : G ≤ S) (hSG : S ≤ T * G)
    (hST : M * z ≤ c → S ≤ T * c) (hr : 0 ≤ r) (hrS : r ^ 2 = S⁻¹) (hb : b ^ 2 * E = M ^ 2)
    (h1 : E ≤ 4 * G / ((4 * κ * c)⁻¹ + z ^ 2)) (h2 : G / (2 * (4 / (κ * c) + z ^ 2)) ≤ E)
    (h3 : 2 * M ^ 2 ≤ κ * c ^ 3) :
    (M * (z + r)) ^ 2 ≤ 8 * (1 + 4 * κ) * (b ^ 2 * S) ∧
      b ^ 2 * S ≤ (8 / κ * T ^ 2 + 6 * T) * (M * (z + r)) ^ 2 := by
  have hS : 0 < S := hc.trans_le hcS
  have hA : 0 < (4 * κ * c)⁻¹ := by positivity
  have hE : 0 < E := h2.trans_lt' (by positivity)
  constructor
  · have h4 : r ^ 2 ≤ 4 * κ * (4 * κ * c)⁻¹ := by
      rw [hrS]
      refine (inv_anti₀ hc hcS).trans_eq ?_
      field_simp
    have h5 : (z + r) ^ 2 ≤ 2 * (1 + 4 * κ) * ((4 * κ * c)⁻¹ + z ^ 2) := by
      have h6 : 0 ≤ 4 * κ * z ^ 2 := by positivity
      linarith [sq_nonneg (z - r)]
    rw [le_div_iff₀ (by positivity)] at h1
    calc (M * (z + r)) ^ 2 = b ^ 2 * E * (z + r) ^ 2 := by rw [mul_pow, hb]
      _ ≤ b ^ 2 * E * (2 * (1 + 4 * κ) * ((4 * κ * c)⁻¹ + z ^ 2)) := by gcongr
      _ = 2 * (1 + 4 * κ) * b ^ 2 * (E * ((4 * κ * c)⁻¹ + z ^ 2)) := by ring
      _ ≤ 2 * (1 + 4 * κ) * b ^ 2 * (4 * S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * (1 + 4 * κ) * (b ^ 2 * S) := by ring
  · have h4 : b ^ 2 * S ≤ 2 * T * M ^ 2 * (4 / (κ * c) + z ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at h2
      calc b ^ 2 * S ≤ b ^ 2 * (T * (E * (2 * (4 / (κ * c) + z ^ 2)))) := by
            gcongr
            exact hSG.trans (by gcongr)
        _ = 2 * T * (b ^ 2 * E) * (4 / (κ * c) + z ^ 2) := by ring
        _ = _ := by rw [hb]
    have h5 : M ^ 2 * (4 / (κ * c)) ≤ M ^ 2 * (4 / κ * T * r ^ 2 + 2 * z ^ 2) := by
      rcases le_or_gt (M * z) c with h6 | h6
      · gcongr
        have h7 : c⁻¹ ≤ T * r ^ 2 := by
          rw [hrS, ← div_eq_mul_inv, le_div_iff₀ hS, inv_mul_le_iff₀ hc, mul_comm]
          exact hST h6
        have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 / κ by positivity)
        have h9 : 4 / (κ * c) = 4 / κ * c⁻¹ := by field_simp
        rw [h9]
        linarith [sq_nonneg z]
      · have h7 : M ^ 2 * (4 / (κ * c)) ≤ 2 * (M * z) ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have h8 : c ^ 2 ≤ (M * z) ^ 2 := pow_le_pow_left₀ hc.le h6.le 2
          have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * (κ * c) by positivity)
          linarith
        refine h7.trans ?_
        have h8 : 0 ≤ M ^ 2 * (4 / κ * T * r ^ 2) := by positivity
        linarith
    have h6 : 0 ≤ z * r := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * T by positivity)
    have h8 : 0 ≤ 8 / κ * T ^ 2 * (M ^ 2 * (z ^ 2 + 2 * (z * r))) := by positivity
    have h9 : 0 ≤ 6 * T * (M ^ 2 * (r ^ 2 + 2 * (z * r))) := by positivity
    calc b ^ 2 * S ≤ 2 * T * M ^ 2 * (4 / (κ * c) + z ^ 2) := h4
      _ ≤ 8 / κ * T ^ 2 * (M ^ 2 * r ^ 2) + 6 * T * (M ^ 2 * z ^ 2) := by
        refine (le_of_eq ?_).trans ((add_le_add_left h7 (2 * T * (M ^ 2 * z ^ 2))).trans_eq ?_) <;>
          ring
      _ ≤ _ := by linarith

/-- The size of the perturbation and that of the spinor. -/
private theorem fieldSize_le_growth {c l t : ℝ} {m : ℂ} (ht : 0 < t) (h1 : |c| ≤ l)
    (h2 : t * ‖m‖ ^ (2 / 3 : ℝ) ≤ l) (z : ℂ) : fieldSize c m z ≤ (2 + t⁻¹) * growth l m z := by
  have h3 := le_growth l m z
  have h4 : ‖m‖ * ‖z‖ ≤ growth l m z := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg l)
  have h5 : ‖m‖ ^ (2 / 3 : ℝ) ≤ t⁻¹ * growth l m z := by
    rw [inv_mul_eq_div, le_div_iff₀' ht]
    exact h2.trans h3
  rw [fieldSize]
  linarith

/-- **The part `β` of the solutions along a line of zeros.** If the component `c` of the
perturbation along the line is positive, it is smaller than the perturbation near the line. -/
theorem exists_norm_betaSection_bounds (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ}
    {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      (c ≤ 0 → √(fieldSize c m z) ≤ C * ‖betaSection m g z‖) ∧
      (0 ≤ c → ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) ≤
          C * (‖betaSection m g z‖ * √(fieldSize c m z)) ∧
        ‖betaSection m g z‖ * √(fieldSize c m z) ≤
          C * (‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹))) := by
  obtain ⟨t, ht0, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 3 = 2 / κ := by
    refine ⟨(2 / κ) ^ (1 / 3 : ℝ), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ + 32 * (2 + t⁻¹) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * (1 + 4 * κ) + (8 / κ * (2 + t⁻¹) ^ 2 + 6 * (2 + t⁻¹)) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C, 2 * (K + 1) ≤ C ∧ (K + 1) * (t + 2) ^ 2 ≤ C ∧ R + 1 ≤ C :=
    ⟨max (2 * (K + 1)) (max ((K + 1) * (t + 2) ^ 2) (R + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun {c m g} hm h z => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hq : (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 = 2 / κ * ‖m‖ ^ 2 := by
    rw [mul_pow, ht3, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  have hS0 : 0 < fieldSize c m z := by
    rw [fieldSize]
    positivity
  have hr := Real.sqrt_pos.2 hS0
  have hX : 0 ≤ ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) := by positivity
  have hb := norm_nonneg (betaSection m g z)
  rcases le_or_gt (|c| ^ 3) (2 / κ * ‖m‖ ^ 2) with h1 | h1
  · have h3 : 0 < t * ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    have h4 := le_of_pow_le_pow_left₀ three_ne_zero h3.le (h1.trans_eq hq.symm)
    have h5 : 2 * ‖m‖ ^ 2 ≤ κ * (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [hq]
      field_simp
      rfl
    have h6 : fieldSize c m z ≤ K * ‖betaSection m g z‖ ^ 2 := by
      have h7 : 1 / 32 * growth (t * ‖m‖ ^ (2 / 3 : ℝ)) m z ≤ ‖betaSection m g z‖ ^ 2 := by
        refine le_trans (le_of_eq ?_)
          (h.le_norm_betaSection_sq hκ hm h3 h4 h5 (T := 2 / κ) ?_ hq.le z)
        · field_simp
          ring
        · field_simp
          norm_num
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 32 * (2 + t⁻¹) by positivity)
      have h9 := mul_nonneg hC₀.le (sq_nonneg ‖betaSection m g z‖)
      rw [hK]
      linarith [fieldSize_le_growth ht0 h4 le_rfl z]
    obtain ⟨h7, h8, h9⟩ := bounds_of_le hm hK0.le ht0.le hb rfl h6
      ((h0 hm h z).2.1.trans (mul_le_mul_of_nonneg_right
        (by rw [hK]; exact le_add_of_nonneg_right (by positivity)) hS0.le)) h4
    exact ⟨fun _ => h7.trans (mul_le_mul_of_nonneg_right (by linarith) hb),
      fun _ => ⟨h8.trans (mul_le_mul_of_nonneg_right hC1 (by positivity)),
        h9.trans (mul_le_mul_of_nonneg_right hC2 hX)⟩⟩
  have h2 : 2 * ‖m‖ ^ 2 ≤ κ * |c| ^ 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀' hκ] at h1
    exact h1.le
  have h3 : t * ‖m‖ ^ (2 / 3 : ℝ) ≤ |c| :=
    le_of_pow_le_pow_left₀ three_ne_zero (abs_nonneg c) (hq.trans_le h1.le)
  have h4 := fieldSize_le_growth ht0 le_rfl h3 z
  have h5 : 0 < |c| := h3.trans_lt' (by positivity)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hc' := hc.lt_of_ne (abs_pos.1 h5)
    rw [abs_of_neg hc'] at h2 h4
    have h7 := mul_le_mul_of_nonneg_left (h.le_norm_betaSection_sq_of_neg hκ hm hc' h2 z)
      (show 0 ≤ 8 * (2 + t⁻¹) by positivity)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h8 : 8 * (2 + t⁻¹) ≤ C ^ 2 := by
      have h9 : 0 ≤ C₀ + 24 * (2 + t⁻¹) := by positivity
      nlinarith
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h8 (sq_nonneg _))
    linarith
  have hc' := hc.lt_of_ne (abs_pos.1 h5).symm
  rw [abs_of_pos hc'] at h2 h3 h4 h5
  have h6 : ‖betaSection m g z‖ ^ 2 * Real.exp (2 * g z) = ‖m‖ ^ 2 := by
    rw [(norm_sections_sq m g z).2]
    field_simp
  have hq1 : ‖m‖ ^ (2 / 3 : ℝ) ≤ t⁻¹ * c := by rwa [inv_mul_eq_div, le_div_iff₀' ht0]
  have hSc : fieldSize c m z = c + ‖m‖ * ‖z‖ + ‖m‖ ^ (2 / 3 : ℝ) := by
    rw [fieldSize, abs_of_pos hc']
  have hmz : 0 ≤ ‖m‖ * ‖z‖ := by positivity
  have hq0 : 0 < ‖m‖ ^ (2 / 3 : ℝ) := by positivity
  have hGS : growth c m z ≤ fieldSize c m z := by
    refine ((Real.sqrt_le_iff (y := c + ‖m‖ * ‖z‖)).2 ⟨by positivity, ?_⟩).trans (by linarith)
    linarith [mul_nonneg hc hmz]
  obtain ⟨h7, h8⟩ := bounds_of_exp (r := (√(fieldSize c m z))⁻¹) hκ hc'
    (le_add_of_nonneg_right (by positivity)) (norm_nonneg z) (hc'.trans_le (le_growth _ m z))
    (by linarith) hGS h4 (fun h7 => by linarith) (by positivity)
    (by rw [inv_pow, Real.sq_sqrt hS0.le]) h6 (h.exp_le hκ hm hc' (abs_of_pos hc').le h2 z)
    (h.le_exp hκ hm hc' z) h2
  have hR1 : R ≤ C ^ 2 := by nlinarith
  have hsq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ R * y ^ 2) : x ≤ C * y := by
    refine (abs_le_of_sq_le_sq' (h.trans ?_) (by positivity)).2
    rw [mul_pow]
    gcongr
  have hbS := mul_pow ‖betaSection m g z‖ (√(fieldSize c m z)) 2
  rw [Real.sq_sqrt hS0.le] at hbS
  refine ⟨hsq (by positivity) (h7.trans ?_), hsq hX (hbS.trans_le (h8.trans ?_))⟩
  · rw [hbS]
    gcongr
    rw [hR]
    exact le_add_of_nonneg_right (by positivity)
  · gcongr
    rw [hR]
    exact le_add_of_nonneg_left (by positivity)

end SeibergWitten.ZeroLine
