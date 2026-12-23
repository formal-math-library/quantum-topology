/-
An integral of the quantum dilogarithm whose residues stand at the golden ratio.
-/
import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral
import Canon.Lemmas.Dilogarithm.GoldenRatio
import Canon.Lemmas.StateIntegral.Growth
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Canon.Lemmas.StateIntegral.RationalPhi

/-!
# A state integral at the golden ratio

At the parameter `b = 1` the integral of `Φ(i - z) exp (-2πi z² - 2πz)` along a line is a sum of two
residues, at the solutions of `x² = x + 1` for `x = exp (2πz)`.

## Main results

* `StatementNotions.StateIntegral.integral_goldenIntegrand`: the value of the integral.
* `StatementNotions.StateIntegral.integral_goldenIntegrand_sq`: its square.
-/

open Complex Filter MeasureTheory Topology

open scoped goldenRatio Real

noncomputable section

namespace StatementNotions.StateIntegral

/-- Faddeev's function at `b = 1` in terms of the dilogarithm. -/
theorem faddeevPhi_one_eq {z : ℂ} (hz : 0 < z.re) (hz' : |z.im| < 1) :
    faddeevPhi 1 z = exp (π * I / 6 + π * I * z ^ 2 + I / (2 * π) *
      (2 * π * z * log (1 - exp (-(2 * π * z))) - dilog (exp (-(2 * π * z))))) := by
  have hπ := Real.pi_pos
  have e : 2 * (π : ℂ) * z = ((2 * π : ℝ) : ℂ) * z := by push_cast; ring
  have h := StateIntegral.faddeevPhi_eq_exp_closedExponent one_pos one_pos
    (Nat.coprime_one_left 1) (x := 2 * π * z) (by rw [e, re_ofReal_mul]; positivity) (by
      rw [e, im_ofReal_mul, abs_mul, abs_of_pos (by positivity)]
      push_cast
      nlinarith)
  have hb : StateIntegral.ratB 1 1 = 1 := by simp [StateIntegral.ratB]
  have hp : StateIntegral.ratPoint 1 1 (2 * π * z) = z := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    simp [StateIntegral.ratPoint, StateIntegral.ratS]
  rw [hb, hp] at h
  rw [h]
  congr 1
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  simp [StateIntegral.closedExponent, StateIntegral.dualVar]
  field_simp
  ring

/-- The integrand `Φ(i - z) exp (-2πi z² - 2πz)`. -/
def goldenIntegrand (z : ℂ) : ℂ :=
  faddeevPhi 1 (I - z) * exp (-(2 * π * I * z ^ 2) - 2 * π * z)

/-- A step up by `i` multiplies the integrand by `x² - x` for `x = exp (2πz)`. -/
theorem goldenIntegrand_add_I {z : ℂ} (hz : exp (2 * π * z) ≠ 1) :
    goldenIntegrand (z + I) = (exp (2 * π * z) ^ 2 - exp (2 * π * z)) * goldenIntegrand z := by
  have hβ : ((StateIntegral.phiStep 1 : ℝ) : ℂ) = 1 := by norm_num [StateIntegral.phiStep]
  have h1 : exp (2 * π * (I / 2 - z)) = -(exp (2 * π * z))⁻¹ := by
    rw [show 2 * π * (I / 2 - z) = π * I + -(2 * π * z) by ring, exp_add, exp_pi_mul_I, exp_neg]
    ring
  have hX := exp_ne_zero (2 * π * z)
  have h2 := StateIntegral.faddeevPhi_sub_half one_pos (z := I / 2 - z) (by
    rw [hβ, mul_one, h1, ← sub_eq_add_neg, sub_ne_zero]
    exact fun h => hz (inv_eq_one.1 h.symm))
  rw [hβ, mul_one, h1, show I / 2 - z - 1 / 2 * I = I - (z + I) by ring,
    show I / 2 - z + 1 / 2 * I = I - z by ring] at h2
  have h3 : exp (-(2 * π * I * (z + I) ^ 2) - 2 * π * (z + I)) =
      exp (2 * π * z) ^ 2 * exp (-(2 * π * I * z ^ 2) - 2 * π * z) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    linear_combination (-(4 * π * z) - 2 * π * I) * I_sq
  rw [goldenIntegrand, goldenIntegrand, h2, h3]
  field_simp
  ring

/-- The values of the integrand at the two solutions of `x² = x + 1`. -/
theorem goldenIntegrand_values :
    goldenIntegrand (Real.log φ / (2 * π) + I) = exp (Real.log φ + π * I / 20) ∧
      goldenIntegrand (-(Real.log φ / (2 * π)) + I / 2) =
        exp (-Real.log φ - 11 * π * I / 20) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hφ := Real.goldenRatio_sq
  have h1 := Real.one_lt_goldenRatio
  obtain ⟨ha, hb⟩ := dilog_inv_goldenRatio
  generalize Real.goldenRatio = g at h1 hφ ha hb ⊢
  have h0 : 0 < g := one_pos.trans h1
  have hL : 0 < Real.log g := Real.log_pos h1
  have hx : 1 - g⁻¹ = g⁻¹ ^ 2 := by
    field_simp
    linear_combination hφ
  have hx' : 1 + g⁻¹ = g := by
    field_simp
    linear_combination -hφ
  have e1 : exp (-(Real.log g : ℂ)) = (g⁻¹ : ℝ) := by
    rw [exp_neg, ← ofReal_exp, Real.exp_log h0, ofReal_inv]
  have l1 : log (1 - ((g⁻¹ : ℝ) : ℂ)) = -(2 * Real.log g : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, hx, ← ofReal_log (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have l2 : log (1 - ((-g⁻¹ : ℝ) : ℂ)) = Real.log g := by
    rw [← ofReal_one, ← ofReal_sub, sub_neg_eq_add, hx', ofReal_log h0.le]
  set L : ℝ := Real.log g
  have hℓ : (L : ℂ) / (2 * π) = ((L / (2 * π) : ℝ) : ℂ) := by push_cast; rfl
  have hre : 0 < L / (2 * π) := by positivity
  have hz : 2 * (π : ℂ) * (L / (2 * π)) = L := by field_simp
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  constructor
  · have hΦ := faddeevPhi_one_eq (z := L / (2 * π)) (by rw [hℓ, ofReal_re]; exact hre)
      (by rw [hℓ, ofReal_im]; simp)
    rw [hz, e1, l1, ha] at hΦ
    have hm := StateIntegral.faddeevPhi_mul_neg one_pos (z := L / (2 * π))
      (by rw [hℓ, ofReal_im]; simp)
    rw [hΦ, ← exp_add, mul_comm, ← eq_div_iff (exp_ne_zero _), ← exp_sub] at hm
    rw [goldenIntegrand, show I - (L / (2 * π) + I) = -(L / (2 * π) : ℂ) by ring, hm, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq, hI3]
    ring
  · have hΦ := faddeevPhi_one_eq (z := L / (2 * π) + I / 2)
      (by rw [hℓ, add_re, ofReal_re]; simpa only [div_ofNat_re, I_re, zero_div, add_zero] using hre)
      (by rw [hℓ, add_im, ofReal_im]; norm_num)
    have e2 : exp (-(2 * π * (L / (2 * π) + I / 2))) = ((-g⁻¹ : ℝ) : ℂ) := by
      rw [mul_add, hz, neg_add, exp_add, e1, show -(2 * π * (I / 2)) = -(π * I) by ring, exp_neg,
        exp_pi_mul_I]
      push_cast
      ring
    rw [e2, l2, hb] at hΦ
    rw [goldenIntegrand, show I - (-(L / (2 * π)) + I / 2) = (L / (2 * π) + I / 2 : ℂ) by ring, hΦ,
      ← exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq, hI3]
    ring

/-- The denominator `1 + x - x²` at `x = exp (2πz)`. -/
def goldenDenom (z : ℂ) : ℂ :=
  1 + exp (2 * π * z) - exp (2 * π * z) ^ 2

/-- The zeros of the denominator with `0 < Im z < 3/2`. -/
theorem goldenDenom_eq_zero {z : ℂ} (h0 : 0 < z.im) (h1 : z.im < 3 / 2) :
    goldenDenom z = 0 ↔ z = Real.log φ / (2 * π) + I ∨ z = -(Real.log φ / (2 * π)) + I / 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hφ := Real.goldenRatio_sq
  have hpos := Real.goldenRatio_pos
  generalize Real.goldenRatio = g at hφ hpos ⊢
  have hg : (g : ℂ) ^ 2 = g + 1 := by exact_mod_cast hφ
  have hg0 : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have e1 : exp (Real.log g : ℂ) = g := by rw [← ofReal_exp, Real.exp_log hpos]
  have e2 : exp (-(Real.log g : ℂ) + π * I) = -(g : ℂ)⁻¹ := by
    rw [exp_add, exp_pi_mul_I, exp_neg, e1, mul_neg_one]
  have hfac : goldenDenom z = -((exp (2 * π * z) - g) * (exp (2 * π * z) + (g : ℂ)⁻¹)) := by
    rw [goldenDenom]
    field_simp
    linear_combination (-exp (2 * π * z)) * hg
  have key (w : ℂ) (hw : exp (2 * π * z) = exp w) : ∃ n : ℤ, z = w / (2 * π) + n * I := by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hw
    exact ⟨n, by field_simp; linear_combination hn⟩
  have hre : ((Real.log g : ℂ) / (2 * π)).im = 0 := by
    rw [show (Real.log g : ℂ) / (2 * π) = ((Real.log g / (2 * π) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_im]
  rw [hfac, neg_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, ← e2]
  nth_rw 1 [← e1]
  constructor
  · rintro (h | h)
    · obtain ⟨n, rfl⟩ := key _ h
      simp [hre] at h0 h1
      obtain rfl : n = 1 := by
        have : (n : ℝ) < 2 := h1.trans (by norm_num)
        have : n < 2 := by exact_mod_cast this
        omega
      left; simp
    · obtain ⟨n, rfl⟩ := key _ h
      have e : (-(Real.log g : ℂ) + π * I) / (2 * π) = -(Real.log g / (2 * π)) + I / 2 := by
        field_simp
      rw [e] at h0 h1 ⊢
      simp [hre] at h0 h1
      obtain rfl : n = 0 := by
        have : (-1 : ℝ) < n := by linarith
        have h2 : -1 < n := by exact_mod_cast this
        have : (n : ℝ) < 1 := by linarith
        have h3 : n < 1 := by exact_mod_cast this
        omega
      right; simp
  · rintro (rfl | rfl)
    · left
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; field_simp⟩
    · right
      congr 1
      field_simp

/-- The denominator has the period `i`. -/
theorem goldenDenom_add_I (z : ℂ) : goldenDenom (z + I) = goldenDenom z := by
  rw [goldenDenom, goldenDenom, show 2 * (π : ℂ) * (z + I) = 2 * π * z + 2 * π * I by ring,
    exp_add, exp_two_pi_mul_I, mul_one]

/-- The derivative of the denominator. -/
theorem hasDerivAt_goldenDenom (z : ℂ) :
    HasDerivAt goldenDenom (2 * π * (exp (2 * π * z) - 2 * exp (2 * π * z) ^ 2)) z := by
  have h : HasDerivAt (fun z : ℂ => exp (2 * π * z)) (exp (2 * π * z) * (2 * π)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * π : ℂ)).cexp
  refine ((h.const_add 1).sub (h.pow 2)).congr_deriv ?_
  push_cast
  ring

/-- The integrand is holomorphic for `0 < Im z < 2`. -/
theorem differentiableAt_goldenIntegrand {z : ℂ} (h0 : 0 < z.im) (h2 : z.im < 2) :
    DifferentiableAt ℂ goldenIntegrand z := by
  have h : DifferentiableAt ℂ (faddeevPhi 1) (I - z) :=
    StateIntegral.differentiableAt_faddeevPhi one_pos (by
      simp only [sub_im, I_im]
      rw [abs_lt]
      constructor <;> norm_num <;> linarith)
  exact (h.comp z (by fun_prop : DifferentiableAt ℂ (fun z => I - z) z)).mul (by fun_prop)

/-- The growth of the integrand at the two ends of the strip. -/
theorem exists_bound_goldenIntegrand {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, η ≤ z.im → z.im ≤ η + 1 →
      (0 ≤ z.re → ‖goldenIntegrand z‖ ≤ K * Real.exp (2 * π * z.re * (2 * z.im - 1))) ∧
        (z.re ≤ 0 → ‖goldenIntegrand z‖ ≤ K * Real.exp (2 * π * z.re * z.im)) := by
  have hY : 1 - η < ((1 : ℝ) + 1⁻¹) / 2 := by norm_num; exact h0
  obtain ⟨K, hK0, hK⟩ := StateIntegral.exists_bound_faddeevPhi_of_re_nonpos one_pos hY
  obtain ⟨L, hL0, hL⟩ := StateIntegral.exists_bound_faddeevPhi_of_re_nonneg one_pos hY
  refine ⟨max K L, hK0.trans_le (le_max_left _ _), fun z hz hz' => ?_⟩
  have hi : |(I - z).im| ≤ 1 - η := by
    simp only [sub_im, I_im]
    rw [abs_le]
    constructor <;> linarith
  have he : ‖exp (-(2 * π * I * z ^ 2) - 2 * π * z)‖ =
      Real.exp (2 * π * z.re * (2 * z.im - 1)) := by
    rw [norm_exp]
    congr 1
    simp [pow_two]
    ring
  rw [goldenIntegrand, norm_mul, he]
  constructor
  · intro h
    gcongr
    exact (hK _ (by simpa using h) hi).2.trans (le_max_left _ _)
  · intro h
    refine (mul_le_mul_of_nonneg_right (hL _ (by simpa using h) hi).2 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    · exact le_max_right _ _
    · simp
      apply le_of_eq
      ring

/-- The quotient of the integrand by the denominator decays at both ends of the strip. -/
theorem exists_bound_goldenIntegrand_div {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ K m : ℝ, 0 < K ∧ 0 < m ∧ ∀ z : ℂ, η ≤ z.im → z.im ≤ η + 1 → 1 ≤ |z.re| →
      ‖goldenIntegrand z / goldenDenom z‖ ≤ K * Real.exp (-(m * |z.re|)) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_goldenIntegrand h0 h1
  have hπ := Real.two_le_pi
  have hm0 : 0 < min η (1 - 2 * η) := lt_min h0 (by linarith)
  have hm1 : min η (1 - 2 * η) ≤ η := min_le_left _ _
  have hm2 : min η (1 - 2 * η) ≤ 1 - 2 * η := min_le_right _ _
  generalize min η (1 - 2 * η) = m at hm0 hm1 hm2
  refine ⟨4 * K, 2 * π * m, by positivity, by positivity, fun z hz hz' hre => ?_⟩
  have hX : ‖exp (2 * π * z)‖ = Real.exp (2 * π * z.re) := by
    rw [norm_exp]
    simp
  have h2 := norm_add_le 1 (exp (2 * π * z))
  rw [hX, norm_one] at h2
  rw [norm_div]
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h] at hre ⊢
    have ht : 2 ≤ Real.exp (2 * π * z.re) := by
      have := Real.add_one_le_exp (2 * π * z.re)
      nlinarith
    have hD : Real.exp (2 * π * z.re) ^ 2 / 4 ≤ ‖goldenDenom z‖ := by
      have h3 : ‖exp (2 * π * z) ^ 2‖ - ‖1 + exp (2 * π * z)‖ ≤ ‖goldenDenom z‖ := by
        rw [goldenDenom, norm_sub_rev (1 + exp (2 * π * z))]
        exact norm_sub_norm_le _ _
      rw [norm_pow, hX] at h3
      nlinarith
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hD)]
    calc ‖goldenIntegrand z‖ ≤ K * Real.exp (2 * π * z.re * (2 * z.im - 1)) := (hK z hz hz').1 h
      _ ≤ K * Real.exp (-(2 * π * m * z.re) + 2 * (2 * π * z.re)) := by
        gcongr
        have : 0 ≤ 2 * π * z.re * (3 - 2 * z.im - m) := mul_nonneg (by positivity) (by linarith)
        linarith
      _ = 4 * K * Real.exp (-(2 * π * m * z.re)) * (Real.exp (2 * π * z.re) ^ 2 / 4) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]
        push_cast
        ring
      _ ≤ _ := by gcongr
  · rw [abs_of_nonpos h] at hre ⊢
    have ht : Real.exp (2 * π * z.re) ≤ 1 / 4 := by
      have := Real.add_one_le_exp (-(2 * π * z.re))
      rw [Real.exp_neg] at this
      rw [← inv_inv (Real.exp _), one_div]
      gcongr
      nlinarith
    have hD : 1 / 4 ≤ ‖goldenDenom z‖ := by
      have h3 := norm_sub_norm_le (1 : ℂ) (exp (2 * π * z) ^ 2 - exp (2 * π * z))
      have h4 := norm_sub_le (exp (2 * π * z) ^ 2) (exp (2 * π * z))
      rw [norm_pow, hX] at h4
      rw [norm_one, sub_sub_eq_add_sub, ← goldenDenom] at h3
      nlinarith [Real.exp_pos (2 * π * z.re)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hD)]
    calc ‖goldenIntegrand z‖ ≤ K * Real.exp (2 * π * z.re * z.im) := (hK z hz hz').2 h
      _ ≤ K * Real.exp (-(2 * π * m * -z.re)) := by
        gcongr
        have : 0 ≤ 2 * π * -z.re * (z.im - m) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        linarith
      _ = 4 * K * Real.exp (-(2 * π * m * -z.re)) * (1 / 4) := by ring
      _ ≤ _ := by gcongr

/-- The value of the integral, by the residue theorem. -/
theorem integral_goldenIntegrand {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∫ t : ℝ, goldenIntegrand (t + η * I) =
      -(I / √5) * (exp (π * I / 20) + exp (-(11 * π * I / 20))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set ℓ : ℂ := Real.log φ / (2 * π) with hℓ
  have hℓim : ℓ.im = 0 := by
    rw [hℓ, show (Real.log φ : ℂ) / (2 * π) = ((Real.log φ / (2 * π) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_im]
  have hne : ℓ + I ≠ -ℓ + I / 2 := fun h => by
    have := congrArg Complex.im h
    simp [hℓim] at this
  have hzero (z : ℂ) (ha : 0 < z.im) (hb : z.im < 3 / 2) :
      goldenDenom z = 0 ↔ z ∈ ({ℓ + I, -ℓ + I / 2} : Finset ℂ) := by
    rw [goldenDenom_eq_zero ha hb, Finset.mem_insert, Finset.mem_singleton]
  have hline (t : ℝ) : goldenIntegrand (t + η * I) / goldenDenom (t + η * I) -
      goldenIntegrand (t + (η + 1 : ℝ) * I) / goldenDenom (t + (η + 1 : ℝ) * I) =
        goldenIntegrand (t + η * I) := by
    have hi : ((t : ℂ) + η * I).im = η := by simp
    have hD : goldenDenom (t + η * I) ≠ 0 := by
      rw [Ne, hzero _ (by rw [hi]; exact h0) (by rw [hi]; linarith), Finset.mem_insert,
        Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg Complex.im h <;> simp [hℓim] at this <;> linarith
    have hX : exp (2 * π * (t + η * I)) ≠ 1 := fun h => by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
      have h2 : (t : ℂ) + η * I = n * I := by
        field_simp at hn
        linear_combination hn
      have h3 : η = n := by simpa using congrArg Complex.im h2
      rw [h3] at h0 h1
      have h4 : 0 < n := by exact_mod_cast h0
      have h5 : (n : ℝ) < 1 := by linarith
      have h6 : n < 1 := by exact_mod_cast h5
      omega
    have e : (t : ℂ) + (η + 1 : ℝ) * I = t + η * I + I := by push_cast; ring
    rw [e, goldenDenom_add_I, goldenIntegrand_add_I hX, ← sub_div, div_eq_iff hD, goldenDenom]
    ring
  have hint : Integrable fun t : ℝ => goldenIntegrand (t + η * I) := by
    obtain ⟨K, hK0, hK⟩ := exists_bound_goldenIntegrand h0 h1
    have hm0 : 0 < min η (1 - 2 * η) := lt_min h0 (by linarith)
    have hm1 : min η (1 - 2 * η) ≤ η := min_le_left _ _
    have hm2 : min η (1 - 2 * η) ≤ 1 - 2 * η := min_le_right _ _
    generalize min η (1 - 2 * η) = m at hm0 hm1 hm2
    refine ((StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * m)
      (by positivity)).const_mul K).mono' (Continuous.aestronglyMeasurable
        (continuous_iff_continuousAt.2 fun t => ?_)) (ae_of_all _ fun t => ?_)
    · exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + η * I)
        (differentiableAt_goldenIntegrand (by simpa using h0) (by simp; linarith)).continuousAt
        (by fun_prop)
    · have hre : ((t : ℂ) + η * I).re = t := by simp
      have him : ((t : ℂ) + η * I).im = η := by simp
      obtain ⟨h2, h3⟩ := hK (t + η * I) (by rw [him]) (by rw [him]; linarith)
      rw [hre, him] at h2 h3
      rcases le_total 0 t with h | h
      · refine (h2 h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
        rw [abs_of_nonneg h]
        have : 0 ≤ 2 * π * t * (1 - 2 * η - m) := mul_nonneg (by positivity) (by linarith)
        linarith
      · refine (h3 h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
        rw [abs_of_nonpos h]
        have : 0 ≤ 2 * π * -t * (η - m) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        linarith
  have hres := integral_sub_eq_sum_residues (F := fun z => goldenIntegrand z / goldenDenom z)
    (a := η) (b := η + 1) (by linarith) {ℓ + I, -ℓ + I / 2}
    (fun c => goldenIntegrand c / (2 * π * (exp (2 * π * c) - 2 * exp (2 * π * c) ^ 2)))
    (fun c hc => ?_) (fun z hz hz' hS => ?_) (fun c hc => ?_) (fun ε hε => ?_) ?_
  · simp only [hline] at hres
    have hφ := Real.goldenRatio_pos
    have hL : exp (Real.log φ : ℂ) = φ := by rw [← ofReal_exp, Real.exp_log hφ]
    have hℓ2 : 2 * π * ℓ = Real.log φ := by rw [hℓ]; field_simp
    have e1 : exp (2 * π * (ℓ + I)) = φ := by
      rw [mul_add, hℓ2, exp_add, exp_two_pi_mul_I, mul_one, hL]
    have e2 : exp (2 * π * (-ℓ + I / 2)) = -(φ : ℂ)⁻¹ := by
      rw [mul_add, mul_neg, hℓ2, show 2 * π * (I / 2) = π * I by ring, exp_add, exp_pi_mul_I,
        exp_neg, hL, mul_neg_one]
    obtain ⟨v1, v2⟩ := goldenIntegrand_values
    rw [← hℓ] at v1 v2
    have h5 : (√5 : ℂ) = 2 * φ - 1 := by
      rw [Real.goldenRatio]
      push_cast
      ring
    have hsq : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
    have hφ0 : (φ : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ.ne'
    have hs : (√5 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h1 : (φ : ℂ) - 2 * φ ^ 2 = -(φ * √5) := by rw [h5]; ring
    have h2 : -(φ : ℂ)⁻¹ - 2 * (-(φ : ℂ)⁻¹) ^ 2 = -((φ : ℂ)⁻¹ * √5) := by
      rw [h5]
      field_simp
      linear_combination 2 * hsq
    rw [hres, Finset.sum_pair hne, v1, v2, e1, e2, h1, h2, exp_add, sub_eq_add_neg, exp_add,
      exp_neg, hL]
    field_simp
    ring
  · rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [hℓim] <;> constructor <;> linarith
  · exact (differentiableAt_goldenIntegrand (by linarith) (by linarith)).div
      (hasDerivAt_goldenDenom z).differentiableAt
      ((hzero z (by linarith) (by linarith)).not.2 hS)
  · have hc' : 0 < c.im ∧ c.im < 3 / 2 := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [hℓim] <;> norm_num
    have h2 := (hzero c hc'.1 hc'.2).2 hc
    refine tendsto_sub_mul_div_of_simple_zero
      (differentiableAt_goldenIntegrand hc'.1 (by linarith)).continuousAt
      (hasDerivAt_goldenDenom c) h2 (mul_ne_zero (by simp) fun h3 => ?_)
    rw [goldenDenom] at h2
    have h4 : exp (2 * π * c) = -2 := by linear_combination 2 * h2 - h3
    rw [h4] at h2
    norm_num at h2
  · obtain ⟨K, m, hK, hm, hb⟩ := exists_bound_goldenIntegrand_div h0 h1
    refine ⟨max 1 (K / (m * ε)), fun z hz hz' hR => ?_⟩
    have h2 := (le_max_left _ _).trans hR
    have h3 := (le_max_right _ _).trans hR
    refine (hb z hz hz' h2).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 := Real.add_one_le_exp (m * |z.re|)
    nlinarith
  · simpa only [hline] using hint

/-- The square of the integral. -/
theorem integral_goldenIntegrand_sq {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    (∫ t : ℝ, goldenIntegrand (t + η * I)) ^ 2 = I * (5 - √5) / 10 := by
  have hs : (√5 : ℂ) ^ 2 = 5 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsin : sin (π / 10) = (√5 - 1) / 4 := by
    have h2 : sin ((π / 10 : ℝ) : ℂ) = Real.cos (2 * (π / 5)) := by
      rw [← ofReal_sin, ← Real.cos_pi_div_two_sub]
      congr 2
      ring
    rw [Real.cos_two_mul, Real.cos_pi_div_five] at h2
    push_cast at h2
    rw [h2]
    linear_combination hs / 8
  have e1 : exp (π * I / 20) ^ 2 = exp (π / 10 * I) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : exp (-(11 * π * I / 20)) ^ 2 = -exp (-(π / 10) * I) := by
    rw [← exp_nat_mul, ← exp_sub_pi_mul_I]
    congr 1
    push_cast
    ring
  have e3 : exp (π * I / 20) * exp (-(11 * π * I / 20)) = -I := by
    rw [← exp_add, ← exp_neg_pi_div_two_mul_I]
    congr 1
    ring
  have e4 := two_sin (π / 10)
  rw [hsin] at e4
  rw [integral_goldenIntegrand h0 h1]
  rw [neg_mul, neg_sq, mul_pow, div_pow, I_sq, hs]
  linear_combination -1 / 5 * (e1 + e2 + 2 * e3) + I / 5 * e4 +
    (exp (-(π / 10) * I) - exp (π / 10 * I)) / 5 * I_sq

end StatementNotions.StateIntegral

end
