import Canon.Other.Proofs.Lemmas.Analysis.StripShift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sums over half-integers as integrals, and shifts of planar contours

A sum of values of a holomorphic function at the points `(k + 1/2) / N` is `N` times its integral
up to an error controlled on the boundary of a thin rectangle. An integral over a rectangle in
`ℝ²` of a function holomorphic in both variables changes under a diagonal imaginary shift by at
most the supremum on the boundary.

## Main results

* `Complex.norm_sum_sub_integral_le`
* `Complex.norm_sub_le_of_diagonal_shift`
-/

noncomputable section

open Complex MeasureTheory Set Topology Filter

namespace Complex

/-- The exponential `exp (2 π i N z)` on horizontal lines. -/
theorem norm_exp_two_pi_mul (N : ℕ) (z : ℂ) :
    ‖exp (2 * Real.pi * I * N * z)‖ = Real.exp (-(2 * Real.pi * N * z.im)) := by
  rw [norm_exp]
  congr 1
  simp

/-- The denominator with simple zeros at the half-integers over `N`. -/
theorem one_add_exp_eq_zero_iff {N : ℕ} (hN : 0 < N) {z : ℂ} :
    1 + exp (2 * Real.pi * I * N * z) = 0 ↔ ∃ k : ℤ, z = (2 * k + 1) / (2 * N) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [add_comm, add_eq_zero_iff_eq_neg, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  rw [eq_div_iff (mul_ne_zero two_ne_zero hN'),
    show (Real.pi : ℂ) * I + k * (2 * Real.pi * I) = Real.pi * I * (2 * k + 1) by ring,
    show 2 * (Real.pi : ℂ) * I * N * z = Real.pi * I * (z * (2 * N)) by ring,
    mul_right_inj' (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)]

/-- A sum over the points `(k + 1/2) / N` in `[n / N, m / N]` is `N` times the integral, up to a
multiple of `exp (-2 π N Y)` times the supremum on the lines at height `± Y` and of the supremum
on the sides of `f` weighted by `exp (-2 π N |Im|)`. -/
theorem norm_sum_sub_integral_le {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {N : ℕ} (hN : 0 < N) {n m : ℕ} (hnm : n ≤ m) {Y M S : ℝ}
    (hY : 0 < Y) (hexp : Real.exp (-(2 * Real.pi * N * Y)) ≤ 1 / 2)
    (hmem : ∀ z : ℂ, (n : ℝ) / N ≤ z.re → z.re ≤ (m : ℝ) / N → |z.im| ≤ Y → z ∈ U)
    (hline : ∀ x ∈ Icc ((n : ℝ) / N) ((m : ℝ) / N), ∀ y : ℝ, |y| = Y → ‖f (x + y * I)‖ ≤ M)
    (hside : ∀ x : ℝ, (x = (n : ℝ) / N ∨ x = (m : ℝ) / N) → ∀ y : ℝ, |y| ≤ Y →
      ‖f (x + y * I)‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ S) :
    ‖(∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N))) -
        N * ∫ x : ℝ in (n : ℝ) / N..(m : ℝ) / N, f x‖ ≤
      N * (4 * ((m : ℝ) / N - (n : ℝ) / N) * M * Real.exp
        (-(2 * Real.pi * N * Y)) + 4 * Y * S) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set a := (n : ℝ) / N with ha
  set b := (m : ℝ) / N with hb
  have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.2 hnm) hN'.le
  set c := (a + b) / 2 with hc
  set T := (b - a) / 2 with hT
  have hT0 : 0 ≤ T := by linarith
  set g : ℂ → ℂ := fun z => f (z + c)
  set D : ℂ → ℂ := fun z => 1 + exp (2 * Real.pi * I * N * (z + c))
  set V := (fun z : ℂ => z + c) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hgd : DifferentiableOn ℂ g V := hf.comp (by fun_prop) fun z hz => hz
  have hmemV : ∀ z : ℂ, |z.re| ≤ T → -Y ≤ z.im → z.im ≤ Y → z ∈ V := fun z h1 h2 h3 => by
    have := abs_le.1 h1
    exact hmem _ (by simp; linarith) (by simp; linarith) (by simpa using abs_le.2 ⟨h2, h3⟩)
  set pts := (Finset.Ico n m).image fun k : ℕ => (2 * k + 1) / (2 * (N : ℂ)) - c
  have hptre : ∀ k : ℕ, ((2 * (k : ℂ) + 1) / (2 * N) - c) = (((2 * k + 1) / (2 * N) - c : ℝ) : ℂ) :=
    fun k => by push_cast; rfl
  have hpt : ∀ k ∈ Finset.Ico n m, |(2 * (k : ℝ) + 1) / (2 * N) - c| < T := fun k hk => by
    rw [Finset.mem_Ico] at hk
    have h1 : a < (2 * (k : ℝ) + 1) / (2 * N) := by
      rw [ha, div_lt_div_iff₀ hN' (by positivity)]
      have : (n : ℝ) ≤ k := Nat.cast_le.2 hk.1
      nlinarith
    have h2 : (2 * (k : ℝ) + 1) / (2 * N) < b := by
      rw [hb, div_lt_div_iff₀ (by positivity) hN']
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk.2
      nlinarith
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hD : Differentiable ℂ D := by simp only [D]; fun_prop
  have hDd : ∀ z, D z = 0 → deriv D z = -(2 * Real.pi * I * N) := fun z hz => by
    have h : HasDerivAt D (exp (2 * Real.pi * I * N * (z + c)) * (2 * Real.pi * I * N)) z := by
      simpa [D] using ((((hasDerivAt_id z).add_const (c : ℂ)).const_mul
        (2 * Real.pi * I * (N : ℂ))).cexp).const_add 1
    rw [h.deriv, eq_neg_of_add_eq_zero_right hz]
    ring
  have hzero : ∀ z : ℂ, |z.re| ≤ T → -Y ≤ z.im → z.im ≤ Y → D z = 0 → z ∈ pts := by
    intro z h1 _ _ h0
    obtain ⟨k, hk⟩ := (one_add_exp_eq_zero_iff hN).1 h0
    have e : z = (((2 * k + 1) / (2 * N) - c : ℝ) : ℂ) := by
      push_cast
      linear_combination hk
    have hre := h1
    rw [e, ofReal_re] at hre
    obtain ⟨l1, l2⟩ := abs_le.1 hre
    have g1 : (n : ℝ) ≤ (2 * k + 1) / 2 := by
      have : a ≤ (2 * (k : ℝ) + 1) / (2 * N) := by linarith
      rw [ha, div_le_div_iff₀ hN' (by positivity)] at this
      nlinarith
    have g2 : ((2 * k + 1) / 2 : ℝ) ≤ m := by
      have : (2 * (k : ℝ) + 1) / (2 * N) ≤ b := by linarith
      rw [hb, div_le_div_iff₀ (by positivity) hN'] at this
      nlinarith
    have k1 : (2 * n : ℤ) ≤ 2 * k + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * n ≤ 2 * k + 1)
    have k2 : 2 * k + 1 ≤ (2 * m : ℤ) := by
      exact_mod_cast (by linarith : (2 : ℝ) * k + 1 ≤ 2 * m)
    refine Finset.mem_image.2 ⟨k.toNat, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    have hk0 : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hk0, e]
    push_cast
    rfl
  have hres := rectIntegral_div_eq_sum_of_differentiableOn (S := pts) hV hmemV hgd hD
    (by linarith) hT0 (fun z hz => ?_) hzero (fun z hz => ?_)
  rotate_left
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    rw [hptre, ofReal_im, ofReal_re]
    exact ⟨by linarith, hY, hpt k hk⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    have h0 : D ((2 * (k : ℂ) + 1) / (2 * N) - c) = 0 :=
      (one_add_exp_eq_zero_iff hN).2 ⟨k, by push_cast; ring⟩
    exact ⟨h0, by rw [hDd _ h0]; simp [Real.pi_ne_zero, hNC]⟩
  have hsum : (∑ z ∈ pts, g z / deriv D z * rectIntegral (fun w => (w - z)⁻¹) (-Y) Y T) =
      -(∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N))) / N := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib, Finset.sum_div]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [hDd _ ((one_add_exp_eq_zero_iff hN).2 ⟨k, by push_cast; ring⟩),
        rectIntegral_inv_sub (by rw [hptre, ofReal_im]; linarith)
          (by rw [hptre, ofReal_im]; exact hY)
          (by rw [hptre, ofReal_re]; exact hpt k hk)]
      simp only [g, sub_add_cancel]
      field_simp
    · intro x _ y _ h
      rw [sub_left_inj, div_left_inj' (mul_ne_zero two_ne_zero hNC)] at h
      exact_mod_cast (by linear_combination h / 2 : (x : ℂ) = y)
  rw [hsum] at hres
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn g (-(T : ℂ)) (T + Y * I)
    (hgd.mono fun z hz => ?_)
  swap
  · simp only [mem_reProdIm, neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, neg_im, neg_zero, add_im, mul_im, zero_add,
      uIcc_of_le (neg_le_self hT0), uIcc_of_le hY.le, Set.mem_Icc] at hz
    exact hmemV z (abs_le.2 hz.1) (by linarith [hz.2.1]) hz.2.2
  simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, neg_im, neg_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul, ofReal_neg,
    smul_eq_mul] at hcauchy
  have hreal : ∫ x : ℝ in -T..T, g x = ∫ x : ℝ in a..b, f x := by
    rw [show (fun x : ℝ => g x) = fun x : ℝ => f ((x + c : ℝ) : ℂ) from funext fun x => by
      simp [g], intervalIntegral.integral_comp_add_right (fun x : ℝ => f x)]
    congr 1 <;> rw [hc, hT] <;> ring
  rw [hreal] at hcauchy
  set e := Real.exp (-(2 * Real.pi * N * Y))
  have he0 : 0 < e := Real.exp_pos _
  have hxm : ∀ x ∈ uIoc (-T) T, x + c ∈ Icc a b := fun x hx => by
    rw [uIoc_of_le (neg_le_self hT0), Set.mem_Ioc] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hline' : ∀ x ∈ uIoc (-T) T, ∀ y : ℝ, |y| = Y → ‖g (x + y * I)‖ ≤ M := fun x hx y hy => by
    have := hline (x + c) (hxm x hx) y hy
    simpa [g, add_right_comm] using this
  have hM : ∀ x ∈ uIoc (-T) T, 0 ≤ M := fun x hx =>
    (norm_nonneg _).trans (hline' x hx Y (abs_of_pos hY))
  have hnexp : ∀ x y : ℝ, ‖exp (2 * Real.pi * I * N * ((x : ℂ) + y * I + c))‖ =
      Real.exp (-(2 * Real.pi * N * y)) := fun x y => by simp [norm_exp_two_pi_mul]
  have hbot : ‖∫ x : ℝ in -T..T, g (x + (-Y : ℝ) * I) / D (x + (-Y : ℝ) * I)‖ ≤
      2 * M * e * |T - -T| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have h := norm_sub_norm_le (exp (2 * Real.pi * I * N * ((x : ℂ) + (-Y : ℝ) * I + c))) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, hnexp,
      show -(2 * Real.pi * N * -Y) = -(-(2 * Real.pi * N * Y)) by ring, Real.exp_neg, add_comm] at h
    have hbig : (2 * e)⁻¹ ≤ ‖D (x + (-Y : ℝ) * I)‖ := by
      refine le_trans ?_ h
      have : (2 : ℝ) ≤ e⁻¹ := by rw [le_inv_comm₀ two_pos he0]; linarith
      rw [mul_inv]
      linarith
    rw [norm_div]
    calc ‖g (x + (-Y : ℝ) * I)‖ / ‖D (x + (-Y : ℝ) * I)‖ ≤ M / (2 * e)⁻¹ :=
          div_le_div₀ (hM x hx) (hline' x hx _ (by rw [abs_neg, abs_of_pos hY]))
            (by positivity) hbig
      _ = 2 * M * e := by rw [div_inv_eq_mul]; ring
  have hsmall : ∀ x : ℝ, 1 / 2 ≤ ‖D (x + Y * I)‖ := fun x => by
    have h := norm_sub_norm_le (1 : ℂ) (-exp (2 * Real.pi * I * N * ((x : ℂ) + Y * I + c)))
    rw [sub_neg_eq_add, norm_neg, norm_one, hnexp] at h
    simp only [D]
    linarith
  have htop : ‖(∫ x : ℝ in -T..T, g (x + Y * I)) - ∫ x : ℝ in -T..T,
    g (x + Y * I) / D (x + Y * I)‖ ≤
      2 * M * e * |T - -T| := by
    have hd : ∀ x ∈ uIcc (-T) T, (x : ℂ) + Y * I ∈ V := fun x hx => by
      rw [uIcc_of_le (neg_le_self hT0)] at hx
      exact hmemV _ (by simpa using abs_le.2 hx) (by simp; linarith) (by simp)
    have hcg : ContinuousOn (fun x : ℝ => g (x + Y * I)) (uIcc (-T) T) :=
      hgd.continuousOn.comp (by fun_prop) hd
    have hcgD : ContinuousOn (fun x : ℝ => g (x + Y * I) / D (x + Y * I)) (uIcc (-T) T) :=
      hcg.div (hD.continuous.comp (by fun_prop)).continuousOn
        fun x _ => norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsmall x))
    rw [← intervalIntegral.integral_sub hcg.intervalIntegrable hcgD.intervalIntegrable]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hDne : D (x + Y * I) ≠ 0 :=
      norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsmall x))
    rw [show g (x + Y * I) - g (x + Y * I) / D (x + Y * I) =
      g (x + Y * I) * (D (x + Y * I) - 1) / D (x + Y * I) by field_simp, norm_div, norm_mul]
    have hE : ‖D (x + Y * I) - 1‖ = e := by simp only [D, add_sub_cancel_left, hnexp]; rfl
    rw [hE]
    calc ‖g (x + Y * I)‖ * e / ‖D (x + Y * I)‖ ≤ M * e / (1 / 2) :=
          div_le_div₀ (by have := hM x hx; positivity)
            (mul_le_mul_of_nonneg_right (hline' x hx Y (abs_of_pos hY)) he0.le) (by norm_num)
            (hsmall x)
      _ = 2 * M * e := by ring
  have hsideD : ∀ x : ℝ, (x = -T ∨ x = T) → ∀ y : ℝ, |y| ≤ Y →
      ‖D (x + y * I)‖ = 1 + Real.exp (-(2 * Real.pi * N * y)) ∧
        ‖g (x + y * I)‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ S := by
    intro x hx y hyY
    obtain ⟨j, hj⟩ : ∃ j : ℕ, x + c = (j : ℝ) / N ∧ (j = n ∨ j = m) := by
      rcases hx with rfl | rfl
      · exact ⟨n, by rw [hc, hT, ← ha]; ring, Or.inl rfl⟩
      · exact ⟨m, by rw [hc, hT, ← hb]; ring, Or.inr rfl⟩
    refine ⟨?_, ?_⟩
    · have e1 : D (x + y * I) = ((1 + Real.exp (-(2 * Real.pi * N * y)) : ℝ) : ℂ) := by
        simp only [D]
        rw [show 2 * (Real.pi : ℂ) * I * N * ((x : ℂ) + y * I + c) =
          ((-(2 * Real.pi * N * y) : ℝ) : ℂ) + (j : ℤ) * (2 * Real.pi * I) by
            have hj' : (x : ℂ) + c = (j : ℂ) / N := by rw [← ofReal_add, hj.1]; push_cast; rfl
            push_cast
            linear_combination (2 * (Real.pi : ℂ) * I * N) * hj' +
              (2 * (Real.pi : ℂ) * I) * (mul_div_cancel₀ (j : ℂ) hNC) +
              (2 * (Real.pi : ℂ) * N * y) * (I_mul_I : I * I = -1),
          exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← ofReal_exp]
        push_cast
        rfl
      rw [e1, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · have := hside (x + c) (by rcases hj.2 with rfl | rfl <;> simp [hj.1, ha, hb]) y hyY
      simpa [g, add_right_comm] using this
  have hcont : ∀ x : ℝ, (x = -T ∨ x = T) → ContinuousOn (fun y : ℝ => g (x + y * I)) (Icc (-Y) Y) ∧
      ContinuousOn (fun y : ℝ => g (x + y * I) / D (x + y * I)) (Icc (-Y) Y) := by
    intro x hx
    have hg : ContinuousOn (fun y : ℝ => g (x + y * I)) (Icc (-Y) Y) := by
      refine hgd.continuousOn.comp (by fun_prop) fun y hy => hmemV _ ?_ (by simpa using hy.1)
        (by simpa using hy.2)
      rcases hx with rfl | rfl <;> simp [abs_of_nonneg hT0]
    refine ⟨hg, hg.div (hD.continuous.comp (by fun_prop)).continuousOn fun y hy => ?_⟩
    rw [← norm_pos_iff, (hsideD x hx y (abs_le.2 hy)).1]
    positivity
  set L : ℝ → ℂ := fun x => (∫ y : ℝ in -Y..Y, g (x + y * I) / D (x + y * I)) -
    ∫ y : ℝ in (0 : ℝ)..Y, g (x + y * I) with hL
  have hside' : ∀ x : ℝ, (x = -T ∨ x = T) → ‖L x‖ ≤ 2 * Y * S := by
    intro x hx
    obtain ⟨cg, cd⟩ := hcont x hx
    have hl : Icc (-Y) 0 ⊆ Icc (-Y) Y := Icc_subset_Icc le_rfl hY.le
    have hr : Icc 0 Y ⊆ Icc (-Y) Y := Icc_subset_Icc (by linarith) le_rfl
    simp only [hL]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        ((cd.mono hl).intervalIntegrable_of_Icc (by linarith))
        ((cd.mono hr).intervalIntegrable_of_Icc hY.le), add_sub_assoc,
      ← intervalIntegral.integral_sub ((cd.mono hr).intervalIntegrable_of_Icc hY.le)
        ((cg.mono hr).intervalIntegrable_of_Icc hY.le)]
    refine (norm_add_le _ _).trans ((add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun y hy => ?_)
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun y hy => ?_)).trans_eq ?_)
    · rw [uIoc_of_le (by linarith), Set.mem_Ioc] at hy
      obtain ⟨hd, hs⟩ := hsideD x hx y (abs_le.2 ⟨hy.1.le, by linarith⟩)
      rw [abs_of_nonpos hy.2, mul_neg, neg_neg] at hs
      rw [norm_div, hd]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _)
        (le_add_of_nonneg_left zero_le_one)).trans ?_
      rwa [Real.exp_neg, div_inv_eq_mul]
    · rw [uIoc_of_le hY.le, Set.mem_Ioc] at hy
      obtain ⟨hd, hs⟩ := hsideD x hx y (abs_le.2 ⟨by linarith, hy.2⟩)
      rw [abs_of_pos hy.1] at hs
      have hDne : D (x + y * I) ≠ 0 := by
        rw [← norm_pos_iff, hd]; positivity
      rw [show g (x + y * I) / D (x + y * I) - g (x + y * I) =
        -(g (x + y * I) * (D (x + y * I) - 1)) / D (x + y * I) by field_simp; ring,
        norm_div, norm_neg, norm_mul]
      have hE : ‖D (x + y * I) - 1‖ = Real.exp (-(2 * Real.pi * N * y)) := by
        simp only [D, add_sub_cancel_left, hnexp]
      rw [hE]
      refine (div_le_self (by positivity) ?_).trans hs
      rw [hd]
      linarith [Real.exp_pos (-(2 * Real.pi * N * y))]
    · rw [zero_sub, neg_neg, sub_zero, abs_of_pos hY]
      ring
  rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)] at hbot htop
  push_cast at hbot
  simp only [rectIntegral] at hres
  push_cast at hres
  set Sm := ∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N))
  set J := ∫ x : ℝ in a..b, f x
  have hkey : Sm - N * J = (N : ℂ) *
      (((∫ x : ℝ in -T..T, g (x + Y * I) / D (x + Y * I)) - ∫ x : ℝ in -T..T, g (x + Y * I)) -
        (∫ x : ℝ in -T..T, g (x + -Y * I) / D (x + -Y * I)) - I * (L T - L (-T))) := by
    have h5 := mul_div_cancel₀ (-Sm) hNC
    simp only [hL]
    push_cast
    linear_combination (N : ℂ) * hres - (N : ℂ) * hcauchy + h5
  rw [hkey, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hN'.le
  rw [norm_sub_rev] at htop
  refine le_trans ?_ (le_of_eq (a := 2 * M * e * (T - -T) + 2 * M * e * (T - -T) +
    (2 * Y * S + 2 * Y * S)) ?_)
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add htop hbot)) ?_)
    rw [norm_mul, norm_I, one_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hside' T (Or.inr rfl)) (hside' (-T) (Or.inl rfl)))
  · rw [hT]
    ring

/-- Interval integrals of a continuous function on a rectangle commute. -/
theorem intervalIntegral_comm_of_continuousOn {F : ℝ → ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- If `F` moves with velocity `c₁ ∂ₓ F + c₂ ∂ᵤ F`, its integral over a rectangle moves only
through the boundary. -/
theorem norm_sub_le_of_diagonal_shift {F F₁ F₂ : ℝ → ℝ → ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (c₁ c₂ : ℂ)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => F₁ p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ => F₂ p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a₁ b₁, ∀ u ∈ Icc a₂ b₂,
      HasDerivAt (fun s => F s x u) (c₁ * F₁ s x u + c₂ * F₂ s x u) s)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a₁ b₁, ∀ u ∈ Icc a₂ b₂,
      HasDerivAt (fun x => F s x u) (F₁ s x u) x)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a₁ b₁, ∀ u ∈ Icc a₂ b₂,
      HasDerivAt (fun u => F s x u) (F₂ s x u) u)
    {M : ℝ} (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a₂ b₂, ‖F s a₁ u‖ ≤ M ∧ ‖F s b₁ u‖ ≤ M)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a₁ b₁, ‖F s x a₂‖ ≤ M ∧ ‖F s x b₂‖ ≤ M) :
    ‖(∫ x in a₁..b₁, ∫ u in a₂..b₂, F 1 x u) - ∫ x in a₁..b₁, ∫ u in a₂..b₂, F 0 x u‖ ≤
      2 * M * (‖c₁‖ * (b₂ - a₂) + ‖c₂‖ * (b₁ - a₁)) := by
  set Z : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hsl : ∀ {Φ : ℝ → ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) Z →
      (∀ x ∈ Icc a₁ b₁, ∀ u ∈ Icc a₂ b₂, ContinuousOn (fun s => Φ s x u) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a₁ b₁, ContinuousOn (fun u => Φ s x u) (Icc a₂ b₂)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a₂ b₂, ContinuousOn (fun x => Φ s x u) (Icc a₁ b₁)) :=
    fun h => ⟨fun x hx u hu => h.comp (f := fun s => (s, x, u)) (by fun_prop) fun s hs => ⟨hs, hx,
      hu⟩,
      fun s hs x hx => h.comp (f := fun u => (s, x, u)) (by fun_prop) fun u hu => ⟨hs, hx, hu⟩,
      fun s hs u hu => h.comp (f := fun x => (s, x, u)) (by fun_prop) fun x hx => ⟨hs, hx, hu⟩⟩
  set G : ℝ → ℝ → ℝ → ℂ := fun s x u => c₁ * F₁ s x u + c₂ * F₂ s x u
  have hG : ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) Z :=
    (continuousOn_const.mul hF₁).add (continuousOn_const.mul hF₂)
  have hpair : ∀ {Φ : ℝ → ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) Z →
      ∀ x ∈ Icc a₁ b₁, ContinuousOn (fun p : ℝ × ℝ => Φ p.2 x p.1) (Icc a₂ b₂ ×ˢ Icc 0 1) :=
    fun h x hx => h.comp (f := fun p : ℝ × ℝ => (p.2, x, p.1)) (by fun_prop)
      fun p hp => ⟨hp.2, hx, hp.1⟩
  have hftc : ∀ x ∈ Icc a₁ b₁, (∫ u in a₂..b₂, F 1 x u) - ∫ u in a₂..b₂, F 0 x u =
      ∫ s in (0 : ℝ)..1, ∫ u in a₂..b₂, G s x u := by
    intro x hx'
    rw [← intervalIntegral_comm_of_continuousOn h₂ h01 (hpair hG x hx'),
      ← intervalIntegral.integral_sub
        (((hsl hF).2.1 1 (right_mem_Icc.2 h01) x hx').intervalIntegrable_of_Icc h₂)
        (((hsl hF).2.1 0 (left_mem_Icc.2 h01) x hx').intervalIntegrable_of_Icc h₂)]
    refine intervalIntegral.integral_congr fun u hu' => ?_
    rw [uIcc_of_le h₂] at hu'
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F s x u) (fun s hs' => ?_)
      (((hsl hG).1 x hx' u hu').intervalIntegrable_of_Icc h01)).symm
    rw [uIcc_of_le h01] at hs'
    exact hs s hs' x hx' u hu'
  have hcont2 : ∀ {Φ : ℝ → ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) Z →
      ContinuousOn (fun p : ℝ × ℝ => ∫ u in a₂..b₂, Φ p.2 p.1 u) (Icc a₁ b₁ ×ˢ Icc 0 1) := by
    intro Φ h
    simp only [intervalIntegral.integral_of_le h₂, ← integral_Icc_eq_integral_Ioc]
    have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Φ q.1.2 q.1.1 q.2)
        ((Icc a₁ b₁ ×ˢ Icc 0 1) ×ˢ Icc a₂ b₂) :=
      h.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1, q.2)) (by fun_prop)
        fun q hq => ⟨hq.1.2, hq.1.1, hq.2⟩
    obtain ⟨C, hC⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
    refine continuousOn_of_dominated (bound := fun _ => C) (fun p hp => ?_) (fun p hp => ?_)
      (integrable_const C) ?_
    · exact (hc.comp (f := fun u : ℝ => (p, u)) (by fun_prop)
        fun u hu => ⟨hp, hu⟩).aestronglyMeasurable measurableSet_Icc
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => hC (p, u) ⟨hp,
        hu⟩)
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu =>
        hc.comp (f := fun p : ℝ × ℝ => (p, u)) (by fun_prop) fun p hp => ⟨hp, hu⟩)
  rw [← intervalIntegral.integral_sub ?_ ?_]
  rotate_left
  · exact ((hcont2 hF).comp (f := fun x => (x, (1 : ℝ))) (by fun_prop)
      fun x hx => ⟨hx, right_mem_Icc.2 h01⟩).intervalIntegrable_of_Icc h₁
  · exact ((hcont2 hF).comp (f := fun x => (x, (0 : ℝ))) (by fun_prop)
      fun x hx => ⟨hx, left_mem_Icc.2 h01⟩).intervalIntegrable_of_Icc h₁
  rw [intervalIntegral.integral_congr (g := fun x => ∫ s in (0 : ℝ)..1, ∫ u in a₂..b₂, G s x u)
      (fun x hx' => hftc x (by rwa [uIcc_of_le h₁] at hx')),
    intervalIntegral_comm_of_continuousOn h₁ h01 (hcont2 hG)]
  have hbound : ∀ s ∈ uIoc (0 : ℝ) 1, ‖∫ x in a₁..b₁, ∫ u in a₂..b₂, G s x u‖ ≤
      2 * M * (‖c₁‖ * (b₂ - a₂) + ‖c₂‖ * (b₁ - a₁)) := by
    intro s hs0
    rw [uIoc_of_le h01] at hs0
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs0
    have hxu : ∀ {Φ : ℝ → ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) Z →
        ContinuousOn (fun p : ℝ × ℝ => Φ s p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := fun h =>
      h.comp (f := fun p : ℝ × ℝ => (s, p.1, p.2)) (by fun_prop) fun p hp => ⟨hs', hp.1, hp.2⟩
    have e2 : ∀ {Φ : ℝ → ℝ → ℝ → ℂ}, ContinuousOn (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) Z →
        IntervalIntegrable (fun x => ∫ u in a₂..b₂, Φ s x u) volume a₁ b₁ := fun h =>
      ((hcont2 h).comp (f := fun x => (x, s)) (by fun_prop)
        fun x hx => ⟨hx, hs'⟩).intervalIntegrable_of_Icc h₁
    have split : ∫ x in a₁..b₁, ∫ u in a₂..b₂, G s x u =
        c₁ * (∫ u in a₂..b₂, (F s b₁ u - F s a₁ u)) + c₂ * ∫ x in a₁..b₁,
          (F s x b₂ - F s x a₂) := by
      have step : ∫ x in a₁..b₁, ∫ u in a₂..b₂, G s x u =
          ∫ x in a₁..b₁, (c₁ * (∫ u in a₂..b₂, F₁ s x u) + c₂ * ∫ u in a₂..b₂, F₂ s x u) := by
        refine intervalIntegral.integral_congr fun x hx' => ?_
        rw [uIcc_of_le h₁] at hx'
        simp only [G]
        rw [intervalIntegral.integral_add
          ((((hsl hF₁).2.1 s hs' x hx').intervalIntegrable_of_Icc h₂).const_mul c₁)
          ((((hsl hF₂).2.1 s hs' x hx').intervalIntegrable_of_Icc h₂).const_mul c₂),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [step, intervalIntegral.integral_add ((e2 hF₁).const_mul c₁) ((e2 hF₂).const_mul c₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_comm_of_continuousOn h₁ h₂ (hxu hF₁)]
      congr 2
      · refine intervalIntegral.integral_congr fun u hu' => ?_
        rw [uIcc_of_le h₂] at hu'
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx' => hx s hs' x (by rwa [uIcc_of_le h₁] at hx') u hu')
          (((hsl hF₁).2.2 s hs' u hu').intervalIntegrable_of_Icc h₁)
      · refine intervalIntegral.integral_congr fun x hx' => ?_
        rw [uIcc_of_le h₁] at hx'
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu' => hu s hs' x hx' u (by rwa [uIcc_of_le h₂] at hu'))
          (((hsl hF₂).2.1 s hs' x hx').intervalIntegrable_of_Icc h₂)
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have b1 : ‖∫ u in a₂..b₂, (F s b₁ u - F s a₁ u)‖ ≤ 2 * M * (b₂ - a₂) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu' => ?_).trans
        (le_of_eq (by rw [abs_of_nonneg (sub_nonneg.2 h₂)]))
      rw [uIoc_of_le h₂] at hu'
      have h := hM₁ s hs' u (Ioc_subset_Icc_self hu')
      exact (norm_sub_le _ _).trans (by linarith [h.1, h.2])
    have b2 : ‖∫ x in a₁..b₁, (F s x b₂ - F s x a₂)‖ ≤ 2 * M * (b₁ - a₁) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx' => ?_).trans
        (le_of_eq (by rw [abs_of_nonneg (sub_nonneg.2 h₁)]))
      rw [uIoc_of_le h₁] at hx'
      have h := hM₂ s hs' x (Ioc_subset_Icc_self hx')
      exact (norm_sub_le _ _).trans (by linarith [h.1, h.2])
    have := mul_le_mul_of_nonneg_left b1 (norm_nonneg c₁)
    have := mul_le_mul_of_nonneg_left b2 (norm_nonneg c₂)
    linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
  norm_num

end Complex

end
