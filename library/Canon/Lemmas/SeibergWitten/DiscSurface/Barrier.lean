/-
Barriers behind a wall on the line.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallLine

/-!
# Barriers on the line

A wall behind an edge ends behind a barrier: there the coefficient of order zero is large, and its
integral is. Behind a barrier the solutions are small, except for the right side of the equation.

## Main results

* `SeibergWitten.DiscSurface.exists_le_of_barrier`: the estimate.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- Where `m` is large, the solutions of `f' = e + m f` are bounded by `e` and a small part of their
last value. -/
theorem sq_le_of_barrier {a b r : ℝ} {m f : ℝ → ℝ} (hr : 0 < r) (hab : a ≤ b) (hm : Continuous m)
    (hmr : ∀ x ∈ Ico a b, r⁻¹ ≤ m x) (hf : ContDiff ℝ 1 f) :
    f a ^ 2 ≤ Real.exp (-∫ x in a..b, m x) * f b ^ 2 +
      r * ∫ x in a..b, (deriv f x - m x * f x) ^ 2 := by
  have hM : Continuous fun y => ∫ x in a..y, m x :=
    intervalIntegral.continuous_primitive (fun a b => hm.intervalIntegrable a b) a
  have hf' := hf.continuous_deriv le_rfl
  have hf0 := hf.continuous
  have hd : ∀ y, HasDerivAt (fun y => Real.exp (-∫ x in a..y, m x) * f y ^ 2)
      (Real.exp (-∫ x in a..y, m x) * (2 * f y * deriv f y - m y * f y ^ 2)) y := fun y => by
    have h1 := (hm.integral_hasStrictDerivAt a y).hasDerivAt.fun_neg.exp
    have h2 := (hf.differentiable one_ne_zero y).hasDerivAt.fun_pow 2
    refine (h1.mul h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : ∫ y in a..b, -(r * (deriv f y - m y * f y) ^ 2) ≤
      ∫ y in a..b, Real.exp (-∫ x in a..y, m x) * (2 * f y * deriv f y - m y * f y ^ 2) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    have h3 : Real.exp (-∫ x in a..y, m x) ≤ 1 := Real.exp_le_one_iff.2 <| neg_nonpos.2 <|
      intervalIntegral.integral_nonneg hy.1.le fun x hx =>
        hr'.le.trans (hmr x ⟨hx.1, hx.2.trans_lt hy.2⟩)
    have h4 := mul_nonneg hr'.le (sq_nonneg (f y + r * (deriv f y - m y * f y)))
    have h5 : r⁻¹ * (f y + r * (deriv f y - m y * f y)) ^ 2 = r⁻¹ * f y ^ 2 +
        2 * f y * (deriv f y - m y * f y) + r * (deriv f y - m y * f y) ^ 2 := by
      field_simp
      ring
    have h6 := mul_le_mul_of_nonneg_right (hmr y (Ioo_subset_Ico_self hy)) (sq_nonneg (f y))
    have h7 : -(r * (deriv f y - m y * f y) ^ 2) ≤ 2 * f y * deriv f y - m y * f y ^ 2 := by
      linarith
    have h8 : 0 ≤ r * (deriv f y - m y * f y) ^ 2 := by positivity
    nlinarith [Real.exp_pos (-∫ x in a..y, m x)]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h1] at h2
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at h2
  linarith

/-- Behind a barrier the solutions are small, for the direction `1`. -/
theorem norm_sq_le_of_barrier {K r x₀ x₁ x : ℝ} {B : Set ℝ} {m c : ℝ → ℝ} {w g : ℝ → ℂ}
    (hK : 0 < K) (hr : 0 < r) (hx₁ : x₁ ≤ x₀) (hx₀ : x₀ ≤ 0) (hB : MeasurableSet B)
    (hBr : volume B ≤ ENNReal.ofReal (K * r)) (hBx : Disjoint B (Iio x₀)) (hm : Continuous m)
    (hc : Continuous c) (hmB : ∀ x ∈ B, -(K / r) ≤ m x ∧ |c x| ≤ K / r)
    (hmr : ∀ x, x ∉ B → x < 0 → r⁻¹ ≤ m x ∧ c x = 0)
    (ha : Real.log (4 * (Real.exp (K * (1 + 2 * K)) *
      (2 + 8 * K ^ 3 * Real.exp (K * (1 + 2 * K))))) ≤ ∫ x in x₁..x₀, m x)
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hg : ∀ x < 0, g x = I * deriv w x + c x * (w x - conj (w x)) - m x * I * conj (w x))
    (hx : x ≤ x₁) : ‖w x‖ ^ 2 ≤ 4 * (Real.exp (-∫ x in x₁..0, m x) ^ 2 * ‖w 0‖ ^ 2 +
      r * ∫ x in Iio 0, ‖g x‖ ^ 2) := by
  set E := Real.exp (K * (1 + 2 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set C := E * (2 + 8 * K ^ 3 * E) with hC
  have hC0 : 0 < C := by positivity
  set G := ∫ x in Iio 0, ‖g x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := integral_nonneg fun _ => by positivity
  have hi : ∀ a b, IntervalIntegrable m volume a b := fun a b => hm.intervalIntegrable a b
  have hb : ∀ y < x₀, r⁻¹ ≤ m y ∧ c y = 0 := fun y hy =>
    hmr y (fun h => hBx.le_bot ⟨h, hy⟩) (hy.trans_le hx₀)
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hmx : 0 ≤ ∫ t in x..x₁, m t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hx ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
      hr'.le.trans (hb y (hy.2.trans_le hx₁)).1
  have hgi := integrableOn_of_wall (V := univ) hm.continuousOn hc.continuousOn hw hwc
    (subset_univ _) hg
  -- the part of the value at the edge
  set M : ℝ → ℝ := fun y => ∫ t in 0..y, m t with hM
  have hMd : ∀ y, HasDerivAt M (m y) y := fun y => (hm.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hM1 : ContDiff ℝ 1 M := contDiff_one_iff_deriv.2
    ⟨fun y => (hMd y).differentiableAt, by rwa [funext fun y => (hMd y).deriv]⟩
  have h0 : (Real.exp (M x) * (w 0).re) ^ 2 ≤
      Real.exp (-∫ x in x₁..0, m x) ^ 2 * ‖w 0‖ ^ 2 := by
    have h1 : M x ≤ -∫ x in x₁..0, m x := by
      have := intervalIntegral.integral_add_adjacent_intervals (hi x x₁) (hi x₁ 0)
      rw [hM]
      beta_reduce
      rw [intervalIntegral.integral_symm, ← this]
      linarith
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h1) 2)
      (sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))) (sq_nonneg _) (sq_nonneg _)
  -- the other part
  set f : ℝ → ℝ := fun y => (w y).re - Real.exp (M y) * (w 0).re with hf
  have hf1 : ContDiff ℝ 1 f := (reCLM.contDiff.comp hw).sub (hM1.exp.mul contDiff_const)
  have hfd : ∀ y, deriv f y - m y * f y = deriv (fun x => (w x).re) y - m y * (w y).re := by
    intro y
    have h1 : HasDerivAt f (deriv (fun x => (w x).re) y - Real.exp (M y) * m y * (w 0).re) y :=
      (((reCLM.contDiff.comp hw).differentiable one_ne_zero y).hasDerivAt).sub
        ((hMd y).exp.mul_const _)
    rw [h1.deriv, hf]
    ring
  have hint : ∀ {a b : ℝ} {F : ℝ → ℝ}, a ≤ b → b ≤ x₀ → (∀ y, 0 ≤ F y) →
      (∀ y < x₀, F y ≤ ‖g y‖ ^ 2) → ∫ y in a..b, F y ≤ G := fun hab hb' hF hFg =>
    integral_le_of_nonpos hab (hb'.trans hx₀) hgi (fun _ => by positivity) hF
      fun y hy => hFg y (hy.2.trans_le hb')
  have h1 := sq_le_of_barrier hr (hx.trans hx₁) hm (fun y hy => (hb y hy.2).1) hf1
  have h2 := sq_le_of_wall' hK hr hx₀ hB hBr hm.continuousOn (fun y _ hy => (hmB y hy).1)
    (fun y hy hyB => (hmr y hyB hy.2).1) hf1
  have h3 := integral_re_sq_le_of_wall (V := univ) hK hr hB hBr hm.continuousOn hc.continuousOn
    (fun y hy => hmB y hy.2) (fun y _ => hmr y) hw hwc (subset_univ _) hg hx₀ le_rfl (subset_univ _)
  simp only [hfd] at h1 h2
  have h4 : ∫ y in x..x₀, (deriv (fun x => (w x).re) y - m y * (w y).re) ^ 2 ≤ G :=
    hint (hx.trans hx₁) le_rfl (fun _ => sq_nonneg _) fun y hy => by
      rw [(eq_of_wall hw hg (hy.trans_le hx₀)).2, (hb y hy).2]
      simpa using sq_le_sq.2 ((abs_im_le_norm (g y)).trans (le_abs_self _))
  have h5 : Real.exp (-∫ y in x..x₀, m y) ≤ (4 * C)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 4 * C), ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff,
      ← intervalIntegral.integral_add_adjacent_intervals (hi x x₁) (hi x₁ x₀)]
    linarith
  have h6 : f x ^ 2 ≤ (4 * C)⁻¹ * (C * (r * G)) + r * G := by
    refine h1.trans (add_le_add (mul_le_mul h5 ?_ (sq_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left h4 hr.le))
    refine h2.trans ?_
    have h7 : f 0 = 0 := by simp [hf, hM]
    rw [h7, ← hE, hC, mul_assoc E]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    linarith [mul_le_mul_of_nonneg_left h3 hr.le]
  have h7 : (4 * C)⁻¹ * (C * (r * G)) = r * G / 4 := by field_simp
  -- the imaginary part
  have h8 : (w x).im ^ 2 ≤ 3 / 2 * (r * G) := by
    by_cases hx0 : w x = 0
    · rw [hx0]
      simpa using by positivity
    obtain ⟨a, hax, hwa, -⟩ := exists_Icc_subset_tsupport hw.continuous hwc hx0
    have h9 := sq_le_of_wall (K := 1 / 10) (B := ∅) (by norm_num) hr hax.le .empty (by simp)
      hm.continuousOn (by simp) (fun y hy _ => (hb y (hy.2.trans_le (hx.trans hx₁))).1)
      (imCLM.contDiff.comp hw)
    have h10 : ∫ y in a..x, (deriv (imCLM ∘ w) y + m y * (imCLM ∘ w) y) ^ 2 ≤ G :=
      hint hax.le (hx.trans hx₁) (fun _ => sq_nonneg _) fun y hy => by
        have := (eq_of_wall hw hg (hy.trans_le hx₀)).1
        change (deriv (fun x => (w x).im) y + m y * (w y).im) ^ 2 ≤ _
        rw [this, neg_sq]
        exact sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))
    have h11 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10 * (1 + 2 * (1 / 10)))
      (by norm_num) (by norm_num)
    have h12 := intervalIntegral.integral_nonneg (μ := volume) (f := fun y =>
      (deriv (imCLM ∘ w) y + m y * (imCLM ∘ w) y) ^ 2) hax.le fun _ _ => sq_nonneg _
    simp only [Function.comp_apply, imCLM_apply, hwa, zero_im, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at h9
    exact h9.trans (mul_le_mul (h11.trans (by norm_num)) (mul_le_mul_of_nonneg_left h10 hr.le)
      (mul_nonneg hr.le h12) (by norm_num))
  have h9 : (w x).re = f x + Real.exp (M x) * (w 0).re := by simp [hf]
  rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq, h9]
  have h10 := add_sq_le (a := f x) (b := Real.exp (M x) * (w 0).re)
  have h11 : 0 ≤ Real.exp (-∫ x in x₁..0, m x) ^ 2 * ‖w 0‖ ^ 2 := by positivity
  linarith

/-- **Behind a barrier** on the line: nothing but the right side is seen. -/
theorem exists_le_of_barrier {K : ℝ} (hK : 0 < K) : ∃ a : ℝ, ∀ {r x₀ x₁ : ℝ} {B : Set ℝ} {p : ℂ}
    {m c : ℝ → ℝ} {u h : ℝ → ℂ}, 0 < r → x₁ ≤ x₀ → x₀ ≤ 0 → MeasurableSet B →
      volume B ≤ ENNReal.ofReal (K * r) → Disjoint B (Iio x₀) → ‖p‖ = 1 → Continuous m →
      Continuous c → (∀ x ∈ B, -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
      (∀ x, x ∉ B → x < 0 → r⁻¹ ≤ m x ∧ c x = 0) → a ≤ ∫ x in x₁..x₀, m x →
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ x < 0, h x = I * deriv u x + c x * (u x - p * conj (u x)) - m x * I * p * conj (u x)) →
        ∀ x ≤ x₁, ‖u x‖ ^ 2 ≤ 4 * (Real.exp (-∫ x in x₁..0, m x) ^ 2 * ‖u 0‖ ^ 2 +
          r * ∫ x in Iio 0, ‖h x‖ ^ 2) := by
  refine ⟨Real.log (4 * (Real.exp (K * (1 + 2 * K)) *
    (2 + 8 * K ^ 3 * Real.exp (K * (1 + 2 * K))))), ?_⟩
  intro r x₀ x₁ B p m c u h hr hx₁ hx₀ hB hBr hBx hp hm hc hmB hmr ha hu huc hh x hx
  obtain ⟨k, -, hk, -, hg⟩ := exists_rotation hp hu hh
  have := norm_sq_le_of_barrier hK hr hx₁ hx₀ hB hBr hBx hm hc hmB hmr ha
    (contDiff_const.mul hu) huc.mul_left hg hx
  simpa [hk] using this

end SeibergWitten.DiscSurface
