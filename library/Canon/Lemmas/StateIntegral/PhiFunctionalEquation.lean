import Canon.Lemmas.StateIntegral.Inversion

/-!
# The functional equation of Faddeev's quantum dilogarithm

The difference of the logarithm of the quantum dilogarithm at `z - ib/2` and `z + ib/2` has as its
derivative a Fourier integral of `1 / sinh`, which is computed by moving the line past one pole.
This gives `Φ_b(z - ib/2) = (1 + exp (2πbz)) Φ_b(z + ib/2)` inside the strip.

## Main results

* `StateIntegral.one_add_mul_integral_exp_div_sinh`
* `StateIntegral.exp_phiLog_sub_half`
-/

open MeasureTheory Filter Topology Complex
open scoped Real

noncomputable section

namespace StateIntegral

/-- The logarithm of the quantum dilogarithm on its strip, as the line integral of the kernel. -/
def phiLog (b : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, phiKernel b z (t + (π * min b b⁻¹ / 2 : ℝ) * I)

/-- The logarithm of Faddeev's function is symmetric under inverting `b`. -/
theorem phiLog_inv (b : ℝ) : phiLog b⁻¹ = phiLog b := by
  funext z
  simp only [phiLog, inv_inv, min_comm b⁻¹ b, phiKernel, ofReal_inv, div_inv_eq_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [mul_comm (b : ℂ)⁻¹, mul_comm _ (b : ℂ), ← div_eq_mul_inv]
  ring

/-- The factor of the functional equation does not vanish near the real axis. -/
theorem one_add_exp_ne_zero {a : ℝ} {z : ℂ} (h : |a * z.im| < 1 / 2) :
    1 + exp (2 * π * a * z) ≠ 0 := by
  intro h0
  have h1 : exp (2 * π * a * z) = exp (π * I) := by
    rw [exp_pi_mul_I]; linear_combination h0
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have him := congrArg Complex.im hn
  simp at him
  have h2 : a * z.im = 1 / 2 + n := by
    refine mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) ?_
    linear_combination him
  rw [h2, abs_lt] at h
  obtain ⟨h3, h4⟩ := h
  have h5 : (n : ℝ) < 0 := by linarith
  have h6 : (-1 : ℝ) < n := by linarith
  norm_cast at h5 h6
  omega

/-- The kernel of the Fourier integral of `1 / sinh`. -/
def sinhKernel (b : ℝ) (z w : ℂ) : ℂ :=
  exp (-2 * I * z * w) / sinh (w / b)

/-- `sinh (w / b)` vanishes only at `π i b` between the heights zero and `2π b`. -/
theorem sinh_div_ne_zero {b : ℝ} (hb : 0 < b) {w : ℂ} (h0 : 0 < w.im) (h2 : w.im < 2 * π * b)
    (hw : w ≠ π * I * b) : sinh (w / b) ≠ 0 := by
  intro h
  rw [sinh, div_eq_zero_iff] at h
  rcases h with h | h
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (sub_eq_zero.1 h)
    have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have hwn : w = n * π * I * b := by
      field_simp at hn
      linear_combination hn / 2
    have him : w.im = n * π * b := by rw [hwn]; simp
    rw [him] at h0 h2
    have h5 : (0 : ℝ) < n := by
      by_contra hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (mul_pos Real.pi_pos hb).le]
    have h6 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right
      (by linarith : (n : ℝ) * (π * b) < 2 * (π * b)) (mul_pos Real.pi_pos hb).le
    norm_cast at h5 h6
    obtain rfl : n = 1 := by omega
    exact hw (by rw [hwn]; simp)
  · norm_num at h

/-- The Fourier integral of `1 / sinh (w / b)` along a line below the first pole. -/
theorem one_add_mul_integral_exp_div_sinh {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hc' : c < π * b)
    {z : ℂ} (hz : |z.im| < b⁻¹ / 2) :
    (1 + exp (2 * π * b * z)) * ∫ t : ℝ, sinhKernel b z (t + c * I) =
      -2 * π * I * b * exp (2 * π * b * z) := by
  have hπb : 0 < π * b := by positivity
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  set p : ℂ := π * I * b with hp
  set δ : ℝ := b⁻¹ - 2 * |z.im| with hδ
  have hδ0 : 0 < δ := by linarith
  set C : ℝ := 4 * Real.exp (2 * |z.re| * (c + π * b)) with hC
  have hbound : ∀ {y t : ℝ}, c ≤ y → y ≤ c + π * b → b ≤ |t| →
      ‖sinhKernel b z (t + y * I)‖ ≤ C * Real.exp (-δ * |t|) := by
    intro y t hy hy' ht
    have h1 : 1 ≤ |t| / b := (one_le_div hb).2 ht
    have hd : Real.exp (|t| / b) / 4 ≤ ‖sinh ((t + y * I) / b)‖ := by
      refine (quarter_exp_le_sinh h1).trans ?_
      have := abs_sinh_re_le_norm_sinh (((t : ℂ) + y * I) / b)
      rwa [div_ofReal_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        Real.abs_sinh, abs_div, abs_of_pos hb] at this
    rw [sinhKernel, norm_div, norm_exp, re_exponent]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero, add_zero,
      zero_add]
    refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (?_ :
      _ ≤ 2 * |z.re| * (c + π * b) + 2 * |z.im| * |t|)) (by positivity) hd).trans (le_of_eq ?_)
    · have h2 : z.re * y ≤ |z.re| * (c + π * b) := (mul_le_mul_of_nonneg_right (le_abs_self _)
        (hc.le.trans hy)).trans (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
      have h3 : z.im * t ≤ |z.im| * |t| := (le_abs_self _).trans (abs_mul _ _).le
      linarith
    · rw [hC, Real.exp_add, show -δ * |t| = 2 * |z.im| * |t| - |t| / b by rw [hδ]; ring,
        Real.exp_sub]
      field_simp
  have hne : ∀ {y t : ℝ}, c ≤ y → y ≤ c + π * b → y ≠ π * b → sinh ((t + y * I) / b) ≠ 0 := by
    intro y t hy hy' hy''
    refine sinh_div_ne_zero hb (by simpa using hc.trans_le hy) (by simp; linarith) fun h => ?_
    exact hy'' (by simpa using congrArg Complex.im h)
  have hint : ∀ {y : ℝ}, c ≤ y → y ≤ c + π * b → y ≠ π * b →
      Integrable fun t : ℝ => sinhKernel b z (t + y * I) := by
    intro y hy hy' hy''
    have hcont : Continuous fun t : ℝ => sinhKernel b z (t + y * I) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t => hne hy hy' hy''
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine integrable_of_norm_le_exp_neg_abs hcont hδ0
      (C := max C (D * Real.exp (δ * b))) fun t _ => ?_
    rcases le_total b |t| with h | h
    · exact (hbound hy hy' h).trans (by gcongr; exact le_max_left _ _)
    · refine (hD t (abs_le.1 h)).trans ?_
      have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD t (abs_le.1 h))
      calc D = D * Real.exp (δ * b) * Real.exp (-δ * b) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ max C (D * Real.exp (δ * b)) * Real.exp (-δ * |t|) :=
            mul_le_mul (le_max_right _ _)
              (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h hδ0.le]))
              (Real.exp_pos _).le (le_max_of_le_right (by positivity))
  have hlim : Tendsto (fun R : ℝ => C * Real.exp (-δ * |R|)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ0))).const_mul C
  have hder : deriv (fun w => sinh (w / (b : ℂ))) p = cosh (p / b) * (1 / b) :=
    ((hasDerivAt_id' p).div_const (b : ℂ)).csinh.deriv
  have hres := integral_lineDiff_eq_sum_residues (f := sinhKernel b z) (a := c) (b := c + π * b)
    (S := {p}) (c := fun q => exp (-2 * I * z * q) / deriv (fun w => sinh (w / b)) q)
    (d := fun _ => 0) (by linarith) (fun q hq => ?_) (fun w hw hwS => ?_) (fun q hq => ?_)
    (hint le_rfl (by linarith) hc'.ne) (hint (by linarith) le_rfl (by linarith)) hlim ?_
  rotate_left
  · rw [Finset.mem_singleton.1 hq, hp]
    simpa using ⟨hc', hc⟩
  · exact DifferentiableAt.div (by fun_prop) (by fun_prop) (sinh_div_ne_zero hb
      (hc.trans_le hw.1) (by linarith [hw.2]) (by simpa using hwS))
  · rw [Finset.mem_singleton.1 hq]
    refine exists_tendsto_simplePole (by fun_prop) (by fun_prop) ?_ ?_
    · rw [hp, mul_div_cancel_right₀ _ hb', sinh_mul_I]; simp
    · rw [hder, hp, mul_div_cancel_right₀ _ hb', cosh_mul_I]
      simp [hb']
  · filter_upwards [eventually_ge_atTop b] with R hR y hy
    exact ⟨hbound hy.1 hy.2 (hR.trans (le_abs_self R)), by
      simpa using hbound hy.1 hy.2 (t := -R) (by rw [abs_neg]; exact hR.trans (le_abs_self R))⟩
  rw [Finset.sum_singleton, hder] at hres
  have hshift : ∀ t : ℝ, sinhKernel b z (t + (c + π * b : ℝ) * I) =
      -exp (2 * π * b * z) * sinhKernel b z (t + c * I) := by
    intro t
    simp only [sinhKernel]
    rw [show ((t : ℂ) + (c + π * b : ℝ) * I) / b = ((t : ℂ) + c * I) / b + π * I by
      push_cast; field_simp; ring, sinh_add, sinh_mul_I, cosh_mul_I,
      show -2 * I * z * ((t : ℂ) + (c + π * b : ℝ) * I) =
        -2 * I * z * ((t : ℂ) + c * I) + 2 * π * b * z by
        push_cast; linear_combination (-2 * z * (π : ℂ) * b) * I_sq, exp_add]
    simp only [cos_pi, sin_pi, zero_mul, mul_zero, add_zero, mul_neg, mul_one, div_neg]
    ring
  simp only [hshift, integral_const_mul] at hres
  rw [hp, mul_div_cancel_right₀ _ hb', cosh_mul_I, cos_pi,
    show -2 * I * z * (π * I * b) = 2 * π * b * z by
      linear_combination (-2 * z * (π : ℂ) * b) * I_sq] at hres
  field_simp at hres
  linear_combination hres

/-- The derivative of the difference of the logarithms at `z - ib/2` and `z + ib/2`. -/
theorem hasDerivAt_phiLog_sub {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < b⁻¹ / 2) :
    HasDerivAt (fun z => phiLog b (z - b / 2 * I) - phiLog b (z + b / 2 * I))
      (2 * π * b * exp (2 * π * b * z) / (1 + exp (2 * π * b * z))) z := by
  set c : ℝ := π * min b b⁻¹ / 2 with hc
  have hc0 : 0 < c := by have := lt_min hb (inv_pos.2 hb); positivity
  have hcb : c < π * b := by
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hb, min_le_left b b⁻¹]
  have hm : |(z - b / 2 * I).im| < (b + b⁻¹) / 2 := by
    have := abs_lt.1 hz; rw [abs_lt]; constructor <;> simp <;> linarith
  have hp : |(z + b / 2 * I).im| < (b + b⁻¹) / 2 := by
    have := abs_lt.1 hz; rw [abs_lt]; constructor <;> simp <;> linarith
  have hh := isPhiHeight_default hb
  refine (((hasDerivAt_integral_phiKernel hb hh hm).comp z ((hasDerivAt_id z).sub_const _)).sub
    ((hasDerivAt_integral_phiKernel hb hh hp).comp z
      ((hasDerivAt_id z).add_const _))).congr_deriv ?_
  simp only [mul_one]
  have hne : 1 + exp (2 * π * b * z) ≠ 0 := one_add_exp_ne_zero (a := b) (by
    rw [abs_mul, abs_of_pos hb]
    calc b * |z.im| < b * (b⁻¹ / 2) := mul_lt_mul_of_pos_left hz hb
      _ = 1 / 2 := by field_simp)
  have hi : ∀ w : ℂ, |w.im| < (b + b⁻¹) / 2 → Integrable fun t : ℝ =>
      exp (-2 * I * w * (t + c * I)) / (sinh (b * (t + c * I)) * sinh ((t + c * I) / b)) := by
    intro w hw
    have hs : ∀ t : ℝ,
        sinh (b * ((t : ℂ) + c * I)) * sinh (((t : ℂ) + c * I) / b) ≠ 0 := fun t => by
      have := phiKernel_denom_ne_zero hb hh t
      simp only [mul_ne_zero_iff] at this ⊢
      exact ⟨this.1.1.2, this.1.2⟩
    obtain ⟨K, hK0, hK⟩ := norm_phiKernel_le hb hh
    set δ : ℝ := (b + b⁻¹ - 2 * |w.im|) / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    refine integrable_of_norm_le_exp_neg_abs (δ := δ)
      (C := 4 * (c + δ⁻¹) * (K * Real.exp (2 * w.re * c)))
      (Continuous.div (by fun_prop) (by fun_prop) hs) hδ0 fun t _ => ?_
    have hw' : (t : ℂ) + c * I ≠ 0 := fun h => hc0.ne' (by simpa using congrArg Complex.im h)
    have he : exp (-2 * I * w * (t + c * I)) / (sinh (b * (t + c * I)) * sinh ((t + c * I) / b)) =
        4 * (t + c * I) * phiKernel b w (t + c * I) := by
      have := hs t
      rw [phiKernel]
      generalize sinh (b * ((t : ℂ) + c * I)) = σ at this ⊢
      generalize sinh (((t : ℂ) + c * I) / b) = τ at this ⊢
      generalize (t : ℂ) + c * I = w' at hw' ⊢
      simp only [mul_ne_zero_iff] at this
      obtain ⟨hσ, hτ⟩ := this
      field_simp
    have hn : ‖(t : ℂ) + c * I‖ ≤ (c + δ⁻¹) * Real.exp (δ * |t|) := by
      refine (norm_add_le _ _).trans ?_
      have h1 : |t| ≤ δ⁻¹ * Real.exp (δ * |t|) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ0]; linarith [Real.add_one_le_exp (δ * |t|)]
      have h2 : c ≤ c * Real.exp (δ * |t|) :=
        le_mul_of_one_le_right hc0.le (Real.one_le_exp (by positivity))
      simp [abs_of_pos hc0]
      linarith
    rw [he, norm_mul, norm_mul, RCLike.norm_ofNat]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) (hK w t) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [show -δ * |t| = δ * |t| + -(b + b⁻¹ - 2 * |w.im|) * |t| by rw [hδ]; ring, Real.exp_add]
    ring
  rw [← mul_sub, ← integral_sub (hi _ hm) (hi _ hp)]
  have he : ∀ t : ℝ,
      exp (-2 * I * (z - b / 2 * I) * (t + c * I)) /
          (sinh (b * (t + c * I)) * sinh ((t + c * I) / b)) -
        exp (-2 * I * (z + b / 2 * I) * (t + c * I)) /
          (sinh (b * (t + c * I)) * sinh ((t + c * I) / b)) =
      -2 * sinhKernel b z (t + c * I) := by
    intro t
    have h1 : sinh (b * ((t : ℂ) + c * I)) ≠ 0 := by
      have := phiKernel_denom_ne_zero hb hh t
      simp only [mul_ne_zero_iff] at this
      exact this.1.1.2
    set w : ℂ := (t : ℂ) + c * I
    rw [show -2 * I * (z - b / 2 * I) * w = -2 * I * z * w + -(b * w) by
        linear_combination (b : ℂ) * w * I_sq,
      show -2 * I * (z + b / 2 * I) * w = -2 * I * z * w + b * w by
        linear_combination -((b : ℂ) * w) * I_sq, exp_add, exp_add, sinhKernel]
    have h2 : exp (-((b : ℂ) * w)) - exp (b * w) = -2 * sinh (b * w) := by rw [sinh]; ring
    rw [div_sub_div_same, ← mul_sub, h2]
    generalize sinh ((b : ℂ) * w) = σ at h1 ⊢
    field_simp
  simp only [he, integral_const_mul]
  have h := one_add_mul_integral_exp_div_sinh hb hc0 hcb hz
  generalize (∫ t : ℝ, sinhKernel b z (t + c * I)) = J at h ⊢
  generalize exp (2 * (π : ℂ) * b * z) = X at h hne ⊢
  field_simp
  linear_combination I * h - 2 * (π : ℂ) * b * X * I_sq

/-- The logarithm of Faddeev's function tends to zero far to the left. -/
theorem tendsto_phiLog {b : ℝ} (hb : 0 < b) {d : ℂ} (hd : |d.im| < (b + b⁻¹) / 2) :
    Tendsto (fun r : ℝ => phiLog b (-(r : ℂ) + d)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := norm_phiKernel_le hb (isPhiHeight_default hb)
  set c : ℝ := π * min b b⁻¹ / 2 with hc
  have hc0 : 0 < c := by have := lt_min hb (inv_pos.2 hb); positivity
  set Q : ℝ := b + b⁻¹ - 2 * |d.im| with hQ
  refine squeeze_zero_norm (a := fun r => K * (∫ t : ℝ, Real.exp (-Q * |t|)) *
    Real.exp (2 * (-r + d.re) * c)) (fun r => ?_) ?_
  · have hQ0 : 0 < Q := by linarith
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hQ0).const_mul
      (K * Real.exp (2 * (-r + d.re) * c))) (.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · exact (hK _ t).trans (le_of_eq (by simp [Q, c]))
    · rw [integral_const_mul]; ring
  · simpa using (Real.tendsto_exp_atBot.comp
      (((tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := d.re))).const_mul_atBot
        two_pos).atBot_mul_const hc0)).const_mul (K * ∫ t : ℝ, Real.exp (-Q * |t|))

/-- **The functional equation** of the quantum dilogarithm inside its strip. -/
theorem exp_phiLog_sub_half {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < b⁻¹ / 2) :
    exp (phiLog b (z - b / 2 * I)) =
      (1 + exp (2 * π * b * z)) * exp (phiLog b (z + b / 2 * I)) := by
  set G : ℂ → ℂ := fun z => exp (phiLog b (z - b / 2 * I) - phiLog b (z + b / 2 * I)) /
    (1 + exp (2 * π * b * z)) with hG
  set U : Set ℂ := {z | |z.im| < b⁻¹ / 2}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hconv : Convex ℝ U := by
    have : U = imLm ⁻¹' Set.Ioo (-(b⁻¹ / 2)) (b⁻¹ / 2) := by ext x; simp [U, abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have hne : ∀ w ∈ U, 1 + exp (2 * π * b * w) ≠ 0 := fun w hw => one_add_exp_ne_zero (a := b) (by
    rw [abs_mul, abs_of_pos hb]
    calc b * |w.im| < b * (b⁻¹ / 2) := mul_lt_mul_of_pos_left hw hb
      _ = 1 / 2 := by field_simp)
  have hder : ∀ w ∈ U, HasDerivAt G 0 w := fun w hw => by
    refine ((hasDerivAt_phiLog_sub hb hw).cexp.div
      (((hasDerivAt_id w).const_mul (2 * (π : ℂ) * b)).cexp.const_add 1) (hne w hw)).congr_deriv ?_
    have := hne w hw
    simp only [id, mul_one]
    generalize exp (2 * (π : ℂ) * b * w) = X at this ⊢
    generalize exp (phiLog b (w - b / 2 * I) - phiLog b (w + b / 2 * I)) = Y
    field_simp
    ring
  have hconst : ∀ r : ℝ, G (-(r : ℂ)) = G z := fun r =>
    hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen hU hw]
        exact ((hder w hw).hasFDerivAt.fderiv).trans (by ext; simp))
      (by simp [U, hb]) hz
  have hlim : Tendsto (fun r : ℝ => G (-(r : ℂ))) atTop (𝓝 1) := by
    have hd : ∀ s : ℝ, |s| = b / 2 → |((s : ℂ) * I).im| < (b + b⁻¹) / 2 := fun s hs => by
      simp [hs]; linarith [inv_pos.2 hb]
    have h1 := tendsto_phiLog hb (d := ((-(b / 2) : ℝ) : ℂ) * I)
      (hd _ (by rw [abs_neg, abs_of_pos (by positivity)]))
    have h2 := tendsto_phiLog hb (d := ((b / 2 : ℝ) : ℂ) * I)
      (hd _ (abs_of_pos (by positivity)))
    have h3 : Tendsto (fun r : ℝ => exp (2 * π * b * -(r : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_exp, mul_neg, neg_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
        mul_im, mul_zero, zero_mul, add_zero, sub_zero]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
    have h := ((continuous_exp.tendsto _).comp (h1.sub h2)).div (h3.const_add 1)
      (by simp)
    simp only [sub_zero, exp_zero, add_zero, div_one] at h
    refine h.congr fun r => ?_
    simp only [hG, Pi.div_apply, Function.comp_apply]
    push_cast
    ring_nf
  have h1 : G z = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun r => (hconst r).symm) hlim
  rw [hG] at h1
  simp only [exp_sub] at h1
  have := hne z hz
  have h0 := exp_ne_zero (phiLog b (z + b / 2 * I))
  generalize exp (phiLog b (z - b / 2 * I)) = A at h1 ⊢
  generalize exp (phiLog b (z + b / 2 * I)) = B at h0 h1 ⊢
  generalize exp (2 * (π : ℂ) * b * z) = X at this h1 ⊢
  field_simp at h1
  linear_combination h1

end StateIntegral
