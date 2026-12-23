import Canon.Lemmas.Analysis.StripResidue
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Ideal

/-!
# The partition function of the complement of `5₂` at the end of its interval

For `b = 1` the integral of the profile of `5₂` against `exp (-2πλx)` converges for `-1 < λ < 1`,
and its modulus tends to infinity as `λ` tends to `1`.  On the plane of `ξ` and `w = z - ξ + i`
the contour `Im w = (1 - λ) / 2` is moved below the pole of the integrand at `w = 0`: the integral
over the new plane stays bounded, and the residue is an integral over a line whose integrand is
`exp (2π(1 - λ)x)` times a function that tends to a non-zero constant as `x` tends to `-∞`.

## Main results

* `QuantisationTheory.FiveTwo.tendsto_norm_integral_waveProfile_atTop`
-/

noncomputable section

open MeasureTheory Complex StateIntegral Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

variable {ε τ x r : ℝ} {w : ℂ}

/-- The plane integrand at `ξ = x + i / 2` and `z = ξ + w - i` without its phase and without the
factor `1 - exp (2πw)` of `Φ₁(w - i)`. -/
def pinchKernel (ε x : ℝ) (w : ℂ) : ℂ :=
  exp (π * I * w ^ 2 + π * w + 2 * π * I * x * w + 2 * π * ε * x) /
    (faddeevPhiC 1 (w + 2 * x) * faddeevPhiC 1 (w + x - I / 2) * faddeevPhiC 1 w)

/-- The number `1` is a parameter. -/
theorem isParameter_one : IsParameter 1 := by
  simpa using isParameter_ofReal one_pos

/-- The half width at the parameter `1`. -/
theorem halfWidth_one : halfWidth 1 = 1 := by
  simpa [phiHalfWidth] using halfWidth_ofReal 1

/-- The function `Φ₁` on its strip. -/
theorem faddeevPhiC_one_eq (h : |w.im| < 1) : faddeevPhiC 1 w = exp (phiLog 1 w) := by
  have := AndersenKashaev.faddeevPhiC_ofReal one_pos w
  rw [ofReal_one] at this
  rw [this, faddeevPhi_eq one_pos (by norm_num; exact h)]
  rfl

/-- **The functional equation** of `Φ₁` below the real line. -/
theorem faddeevPhiC_one_sub_I (h0 : 0 < w.im) (h1 : w.im < 1) :
    faddeevPhiC 1 (w - I) = (1 - exp (2 * π * w)) * faddeevPhiC 1 w := by
  have h := exp_phiLog_sub_half one_pos (z := w - I / 2) (by
    simp [abs_lt]; constructor <;> linarith)
  simp only [ofReal_one, mul_one] at h
  rw [faddeevPhiC_one_eq (w := w - I) (by rw [sub_im, I_im, abs_lt]; constructor <;> linarith),
    faddeevPhiC_one_eq (by rw [abs_lt]; constructor <;> linarith),
    show w - I = w - I / 2 - 1 / 2 * I by ring, h,
    show w - I / 2 + 1 / 2 * I = w by ring,
    show 2 * (π : ℂ) * (w - I / 2) = 2 * π * w - π * I by ring, exp_sub, exp_pi_mul_I]
  ring

/-- The plane integrand at the heights `τ - 1/2` and `1/2`. -/
theorem planeIntegrand_eq_pinchKernel (h0 : 0 < τ) (h1 : τ < 1) :
    planeIntegrand 1 (1 - ε) (τ - 1 / 2) (1 / 2) (x, r + x) =
      -exp (π * I * ε) * (pinchKernel ε x (r + τ * I) / (1 - exp (2 * π * (r + τ * I)))) := by
  set w : ℂ := r + τ * I with hw
  have him : w.im = τ := by simp [hw]
  have hz : ((r + x : ℝ) : ℂ) + (1 : ℝ) * (τ - 1 / 2 : ℝ) * I = w + x - I / 2 := by
    rw [hw]; push_cast; ring
  simp only [planeIntegrand, waveKernel, halfWidth_one, hz]
  rw [show w + x - I / 2 + ((x : ℂ) + (1 : ℝ) * (1 / 2 : ℝ) * I) = w + 2 * x by push_cast; ring,
    show w + x - I / 2 - ((x : ℂ) + (1 : ℝ) * (1 / 2 : ℝ) * I) = w - I by push_cast; ring,
    faddeevPhiC_one_sub_I (him ▸ h0) (him ▸ h1), pinchKernel, div_div, div_mul_eq_mul_div,
    mul_div_assoc', ← exp_add]
  congr 1
  · rw [neg_mul, ← exp_add, ← exp_sub_pi_mul_I]
    congr 1
    push_cast
    linear_combination (-π * w - 2 * π * x) * I_sq
  · ring

/-- The exponent of the kernel in units of `2π`. -/
def pinchRate (ε x r τ : ℝ) : ℝ :=
  r / 2 - τ * r + (ε - τ) * x + τ * max (r + 2 * x) 0 + (τ - 1 / 2) * max (r + x) 0 +
    τ * max r 0

/-- The kernel is bounded by the exponential of its rate. -/
theorem exists_norm_pinchKernel_le :
    ∃ K : ℝ, 0 < K ∧ ∀ ε x r τ : ℝ, |τ| ≤ 1 / 4 →
      ‖pinchKernel ε x (r + τ * I)‖ ≤ K * Real.exp (2 * π * pinchRate ε x r τ) := by
  obtain ⟨K, hK0, hK⟩ := isParameter_one.exists_bound_faddeevPhiC (Y := 3 / 4)
    (by rw [halfWidth_one]; norm_num)
  refine ⟨K * K * K, by positivity, fun ε x r τ hτ => ?_⟩
  have him : ∀ a s : ℝ, |s| ≤ 3 / 4 →
      ‖(faddeevPhiC 1 (a + s * I))⁻¹‖ ≤ K * Real.exp (2 * π * max a 0 * s) := fun a s hs => by
    simpa using (hK (a + s * I) (by simpa using hs)).2
  have hτ' := abs_le.1 hτ
  have b1 := him (r + 2 * x) τ (hτ.trans (by norm_num))
  have b2 := him (r + x) (τ - 1 / 2) (by rw [abs_le]; constructor <;> linarith)
  have b3 := him r τ (hτ.trans (by norm_num))
  rw [pinchKernel, div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_exp,
    show (r : ℂ) + τ * I + 2 * x = ((r + 2 * x : ℝ) : ℂ) + τ * I by push_cast; ring,
    show (r : ℂ) + τ * I + x - I / 2 = ((r + x : ℝ) : ℂ) + (τ - 1 / 2 : ℝ) * I by
      push_cast; ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity))
    b3 (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  rw [show ∀ a b c d k : ℝ, a * (k * b * (k * c) * (k * d)) = k * k * k * (a * b * c * d) from
    fun a b c d k => by ring]
  simp only [← Real.exp_add]
  congr 2
  simp [pinchRate, pow_two, mul_re, mul_im]
  ring

/-- The kernel is continuous along continuous paths near the real line. -/
theorem continuousAt_pinchKernel {T : Type*} [TopologicalSpace T] {f : T → ℝ} {g : T → ℂ} {p : T}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (h : |(g p).im| < 1 / 2) :
    ContinuousAt (fun q => pinchKernel ε (f q) (g q)) p := by
  have hΦ : ∀ {u : T → ℂ}, ContinuousAt u p → |(u p).im| < 1 →
      ContinuousAt (fun q => faddeevPhiC 1 (u q)) p ∧ faddeevPhiC 1 (u p) ≠ 0 := fun hu h =>
    ⟨ContinuousAt.comp (g := faddeevPhiC 1)
      (isParameter_one.differentiableAt_faddeevPhiC (by rwa [halfWidth_one])).continuousAt hu,
      isParameter_one.faddeevPhiC_ne_zero (by rwa [halfWidth_one])⟩
  rw [abs_lt] at h
  obtain ⟨d1, n1⟩ := hΦ (u := fun q => g q + 2 * f q) (by fun_prop)
    (by simp [abs_lt]; constructor <;> linarith)
  obtain ⟨d2, n2⟩ := hΦ (u := fun q => g q + f q - I / 2) (by fun_prop)
    (by simp [abs_lt]; constructor <;> linarith)
  obtain ⟨d3, n3⟩ := hΦ hg (by rw [abs_lt]; constructor <;> linarith)
  unfold pinchKernel
  exact (by fun_prop : ContinuousAt (fun q => exp (π * I * g q ^ 2 + π * g q +
    2 * π * I * f q * g q + 2 * π * ε * f q)) p).div ((d1.mul d2).mul d3)
    (mul_ne_zero (mul_ne_zero n1 n2) n3)

/-- The kernel is holomorphic near the real line. -/
theorem differentiableAt_pinchKernel (h : |w.im| < 1 / 2) :
    DifferentiableAt ℂ (pinchKernel ε x) w := by
  have hΦ : ∀ {u : ℂ → ℂ}, DifferentiableAt ℂ u w → |(u w).im| < 1 →
      DifferentiableAt ℂ (fun q => faddeevPhiC 1 (u q)) w ∧ faddeevPhiC 1 (u w) ≠ 0 := fun hu h =>
    ⟨DifferentiableAt.comp (g := faddeevPhiC 1) w
      (isParameter_one.differentiableAt_faddeevPhiC (by rwa [halfWidth_one])) hu,
      isParameter_one.faddeevPhiC_ne_zero (by rwa [halfWidth_one])⟩
  rw [abs_lt] at h
  obtain ⟨d1, n1⟩ := hΦ (u := fun q => q + 2 * x) (by fun_prop)
    (by simp [abs_lt]; constructor <;> linarith)
  obtain ⟨d2, n2⟩ := hΦ (u := fun q => q + x - I / 2) (by fun_prop)
    (by simp [abs_lt]; constructor <;> linarith)
  obtain ⟨d3, n3⟩ := hΦ (u := fun q => q) (by fun_prop) (by rw [abs_lt]; constructor <;> linarith)
  unfold pinchKernel
  exact (by fun_prop : DifferentiableAt ℂ (fun q => exp (π * I * q ^ 2 + π * q +
    2 * π * I * x * q + 2 * π * ε * x)) w).div ((d1.mul d2).mul d3)
    (mul_ne_zero (mul_ne_zero n1 n2) n3)

/-- The pole factor away from its zeros. -/
theorem half_mul_exp_le_norm_one_sub_exp (h : τ = -(1 / 12) ∨ 1 ≤ |r|) :
    Real.exp (2 * π * max r 0) / 2 ≤ ‖1 - exp (2 * π * (r + τ * I))‖ := by
  set E := Real.exp (2 * π * r) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hmax : r ≤ 0 ∧ Real.exp (2 * π * max r 0) = 1 ∧ E ≤ 1 ∨
      0 ≤ r ∧ Real.exp (2 * π * max r 0) = E := by
    rcases le_total r 0 with hr | hr
    · exact .inl ⟨hr, by simp [max_eq_right hr],
        Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])⟩
    · exact .inr ⟨hr, by rw [max_eq_left hr]⟩
  rcases h with rfl | h
  · have hz : 1 - exp (2 * π * (r + (-(1 / 12) : ℝ) * I)) =
        ((1 - E * (√3 / 2) : ℝ) : ℂ) + (E / 2 : ℝ) * I := by
      rw [show 2 * (π : ℂ) * (r + (-(1 / 12) : ℝ) * I) =
        ((2 * π * r : ℝ) : ℂ) + (-(π / 6) : ℝ) * I by push_cast; ring, exp_add, exp_mul_I,
        ← ofReal_exp, ← hE, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast
      ring
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hz, ← sq_le_sq₀ (by positivity) (norm_nonneg _), Complex.sq_norm, normSq_add_mul_I]
    rcases hmax with ⟨-, h1, -⟩ | ⟨-, h1⟩ <;> rw [h1]
    · nlinarith [sq_nonneg (E - √3 / 2)]
    · nlinarith [sq_nonneg (1 - E * (√3 / 2))]
  · have hn : ‖exp (2 * π * (r + τ * I))‖ = E := by
      rw [norm_exp]; simp [hE]
    have hπ := Real.pi_gt_three
    rcases hmax with ⟨hr, h1, h2⟩ | ⟨hr, h1⟩ <;> rw [h1]
    · have h3 := norm_sub_norm_le 1 (exp (2 * π * (r + τ * I)))
      rw [hn, norm_one] at h3
      rw [abs_of_nonpos hr] at h
      have h4 := Real.add_one_le_exp (-(2 * π * r))
      rw [Real.exp_neg, ← hE] at h4
      have h5 : 2 ≤ E⁻¹ := le_trans (by nlinarith) h4
      have h6 : E ≤ 1 / 2 := by
        rw [← inv_inv E, one_div]
        exact inv_anti₀ two_pos h5
      linarith
    · have h3 := norm_sub_norm_le (exp (2 * π * (r + τ * I))) 1
      rw [hn, norm_one, norm_sub_rev] at h3
      rw [abs_of_nonneg hr] at h
      have h4 := Real.add_one_le_exp (2 * π * r)
      rw [← hE] at h4
      nlinarith

/-- The exponents below the pole. -/
theorem pinchRate_lower_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) (x r : ℝ) :
    pinchRate ε x r (-(1 / 12)) - max r 0 ≤ -(1 / 12 * (|x| + |r|)) := by
  unfold pinchRate
  have h2 : ε * x ≤ max x 0 / 5 := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  rcases le_total x 0 with hx | hx <;> rcases le_total r 0 with hr | hr <;>
    rcases le_total (r + 2 * x) 0 with h3 | h3 <;> rcases le_total (r + x) 0 with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, abs_of_nonneg, abs_of_nonpos, hx, hr, h3, h4] at h2 ⊢ <;>
    linarith

/-- The exponents far on the left and on the right. -/
theorem pinchRate_vertical_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) (hτ : |τ| ≤ 1 / 10) (x r : ℝ) :
    pinchRate ε x r τ - max r 0 ≤ -(|r| / 4) + 3 * |x| := by
  unfold pinchRate
  have h2 : ε * x ≤ |x| / 5 := by nlinarith [le_abs_self x, abs_nonneg x]
  have h3 : τ * (max (r + 2 * x) 0 + max (r + x) 0 + max r 0 - r - x) ≤
      1 / 10 * |max (r + 2 * x) 0 + max (r + x) 0 + max r 0 - r - x| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)))
  have h4 : |max (r + 2 * x) 0 + max (r + x) 0 + max r 0 - r - x| ≤ 2 * |r| + 4 * |x| ∧
      r / 2 - max (r + x) 0 / 2 - max r 0 ≤ -(|r| / 2) + |x| / 2 := by
    rw [abs_le]
    rcases le_total x 0 with hx | hx <;> rcases le_total r 0 with hr | hr <;>
      rcases le_total (r + 2 * x) 0 with h3 | h3 <;> rcases le_total (r + x) 0 with h4 | h4 <;>
      simp only [max_eq_left, max_eq_right, abs_of_nonneg, abs_of_nonpos, hx, hr, h3, h4] <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  linarith [h4.1, h4.2, abs_nonneg x, abs_nonneg r]

/-- The heights of the plane integral are admissible. -/
theorem isWaveHeight_pinch (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) :
    IsWaveHeight (1 - ε / 2) (ε / 4) (1 - ε) (ε / 2 - 1 / 2) (1 / 2) := by
  refine ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith,
    by rw [abs_le]; constructor <;> linarith, fun t x => ?_⟩
  unfold waveRate
  rcases le_total x 0 with hx | hx <;> rcases le_total t 0 with ht | ht <;>
    rcases le_total (t + x) 0 with h3 | h3 <;> rcases le_total (t - x) 0 with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, abs_of_nonneg, abs_of_nonpos, hx, ht, h3, h4] <;>
    nlinarith

/-- The kernel over its pole factor is bounded by an exponential. -/
theorem exists_norm_pinchKernel_div_le :
    ∃ K : ℝ, 0 < K ∧ ∀ ε x r τ : ℝ, |τ| ≤ 1 / 4 → (τ = -(1 / 12) ∨ 1 ≤ |r|) →
      ‖pinchKernel ε x (r + τ * I) / (1 - exp (2 * π * (r + τ * I)))‖ ≤
        K * Real.exp (2 * π * (pinchRate ε x r τ - max r 0)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_pinchKernel_le
  refine ⟨2 * K, by positivity, fun ε x r τ hτ h => ?_⟩
  rw [norm_div]
  refine (div_le_div₀ (by positivity) (hK ε x r τ hτ) (by positivity)
    (half_mul_exp_le_norm_one_sub_exp h)).trans_eq ?_
  rw [mul_sub, Real.exp_sub]
  field_simp

/-- Below the pole the quotient is continuous. -/
theorem continuous_pinchKernel_div : Continuous fun p : ℝ × ℝ =>
    pinchKernel ε p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
      (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I))) :=
  continuous_iff_continuousAt.2 fun p =>
    (continuousAt_pinchKernel (by fun_prop) (by fun_prop) (by simp; norm_num)).div
      (by fun_prop) fun h => by
      have := half_mul_exp_le_norm_one_sub_exp (r := p.2) (Or.inl rfl)
      rw [h, norm_zero] at this
      linarith [Real.exp_pos (2 * π * max p.2 0)]

/-- The line above the pole and the line below it. -/
theorem integral_pinchKernel_div (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10)
    (hi : Integrable fun r : ℝ =>
      pinchKernel ε x (r + τ * I) / (1 - exp (2 * π * (r + τ * I)))) :
    ∫ r : ℝ, pinchKernel ε x (r + τ * I) / (1 - exp (2 * π * (r + τ * I))) =
      (∫ r : ℝ, pinchKernel ε x (r + (-(1 / 12) : ℝ) * I) /
        (1 - exp (2 * π * (r + (-(1 / 12) : ℝ) * I)))) + I * pinchKernel ε x 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_pinchKernel_div_le
  have hne : ∀ z : ℂ, |z.im| < 1 → z ≠ 0 → 1 - exp (2 * π * z) ≠ 0 := fun z hz hz0 h => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    have hzn : z = n * I := mul_left_cancel₀ (by simp [Real.pi_ne_zero] : 2 * (π : ℂ) ≠ 0)
      (hn.trans (by ring))
    rw [hzn] at hz
    have hn0 : n = 0 := by
      simp only [mul_I_im, intCast_re] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hz)
    exact hz0 (by simp [hzn, hn0])
  have hd : ∀ z : ℂ, z.im ∈ Set.Icc (-(1 / 12)) τ → |z.im| < 1 / 2 := fun z hz => by
    rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
  have key := integral_lineDiff_eq_sum_residues
    (f := fun w => pinchKernel ε x w / (1 - exp (2 * π * w))) (a := -(1 / 12)) (b := τ) (S := {0})
    (c := fun _ => -pinchKernel ε x 0 / (2 * π)) (d := fun _ => 0) (by linarith)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; simpa using hτ0)
    (fun z hz hzS => (differentiableAt_pinchKernel (hd z hz)).div (by fun_prop)
      (hne z ((hd z hz).trans (by norm_num)) (by simpa using hzS)))
    (fun p hp => ?_) ?_ hi (B := fun R => K * Real.exp (2 * π * (-(R / 4) + 3 * |x|))) ?_ ?_
  · rw [Finset.sum_singleton] at key
    rw [← sub_eq_iff_eq_add', ← neg_sub, key]
    have := Real.pi_ne_zero
    field_simp
  · rw [Finset.mem_singleton.1 hp]
    set D : ℂ → ℂ := fun w => 1 - exp (2 * π * w) with hD
    have hDd : Differentiable ℂ D := by fun_prop
    have hD' : dslope D 0 0 = -(2 * π) := by
      rw [dslope_same]
      exact ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (π : ℂ))).cexp.const_sub 1).congr_deriv
        (by simp)).deriv
    have hG : DifferentiableAt ℂ (fun z => pinchKernel ε x z / dslope D 0 z) 0 :=
      (differentiableAt_pinchKernel (by simp)).div
        (((differentiableOn_dslope Filter.univ_mem).2 hDd.differentiableOn).differentiableAt
          Filter.univ_mem) (by rw [hD']; simp [Real.pi_ne_zero])
    refine ⟨_, (hasDerivAt_iff_tendsto_slope.1 hG.hasDerivAt).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    rw [slope_def_field, hD', dslope_of_ne _ hz, slope_def_field,
      show D 0 = 0 by simp [hD], sub_zero, sub_zero, div_div_eq_mul_div, mul_div_right_comm]
    change _ = pinchKernel ε x z / D z - -pinchKernel ε x 0 / (2 * π) / z - 0 / z ^ 2
    have := Real.pi_ne_zero
    field_simp
    ring
  · refine ((integrable_exp_neg_mul_abs (a := π / 6) (by positivity)).const_mul K).mono'
      (continuous_pinchKernel_div.comp (by fun_prop : Continuous fun r : ℝ =>
        (x, r))).aestronglyMeasurable (.of_forall fun r => ?_)
    refine (hK ε x r (-(1 / 12)) (by rw [abs_le]; constructor <;> norm_num) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    have := mul_le_mul_of_nonneg_left (pinchRate_lower_le h0 h1 x r) (by positivity : 0 ≤ 2 * π)
    have := mul_nonneg Real.pi_pos.le (abs_nonneg x)
    linarith
  · simpa using (Real.tendsto_exp_atBot.comp (((tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).atBot_add
      (tendsto_const_nhds (x := 3 * |x|))).const_mul_atBot (by positivity : 0 < 2 * π))).const_mul K
  · filter_upwards [eventually_ge_atTop 1] with R hR y hy
    have hy' : |y| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hb : ∀ r : ℝ, |r| = R → ‖pinchKernel ε x (r + y * I) /
        (1 - exp (2 * π * (r + y * I)))‖ ≤ K * Real.exp (2 * π * (-(R / 4) + 3 * |x|)) :=
      fun r hr => (hK ε x r y (hy'.trans (by norm_num)) (.inr (hr ▸ hR))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (hr ▸ pinchRate_vertical_le h0 h1 hy' x r) (by positivity))) hK0.le)
    have hR0 : |R| = R := abs_of_nonneg (by linarith)
    exact ⟨hb R hR0, by simpa using hb (-R) (by rw [abs_neg, hR0])⟩

/-- Below the pole the plane integrals are bounded. -/
theorem exists_norm_integral_pinchKernel_div_le :
    ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 →
      Integrable (fun p : ℝ × ℝ => pinchKernel ε p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
        (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I)))) (volume.prod volume) ∧
      ‖∫ p : ℝ × ℝ, pinchKernel ε p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
        (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I))) ∂(volume.prod volume)‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_pinchKernel_div_le
  have hi := (integrable_exp_neg_abs_add_abs (κ := π / 6) (by positivity)).const_mul K
  refine ⟨∫ p : ℝ × ℝ, K * Real.exp (-(π / 6) * (|p.1| + |p.2|)) ∂(volume.prod volume),
    fun ε h0 h1 => ?_⟩
  have hb : ∀ p : ℝ × ℝ, ‖pinchKernel ε p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
      (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I)))‖ ≤
      K * Real.exp (-(π / 6) * (|p.1| + |p.2|)) := fun p => by
    refine (hK ε p.1 p.2 (-(1 / 12)) (by rw [abs_le]; constructor <;> norm_num) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    linarith [mul_le_mul_of_nonneg_left (pinchRate_lower_le h0 h1 p.1 p.2)
      (by positivity : 0 ≤ 2 * π)]
  exact ⟨hi.mono' continuous_pinchKernel_div.aestronglyMeasurable (.of_forall hb),
    norm_integral_le_of_norm_le hi (.of_forall hb)⟩

/-- The residues have an integral that tends to infinity. -/
theorem tendsto_norm_integral_pinchKernel_zero :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 → Integrable fun x : ℝ => pinchKernel ε x 0) ∧
      Tendsto (fun ε : ℝ => ‖∫ x : ℝ, pinchKernel ε x 0‖) (𝓝[>] 0) atTop := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_pinchKernel_le
  have hu : ∀ ε x : ℝ, pinchKernel ε x 0 = Real.exp (2 * π * (ε * x)) * pinchKernel 0 x 0 :=
    fun ε x => by
    simp only [pinchKernel]
    push_cast
    rw [mul_div_assoc', ← exp_add]
    ring_nf
  have hc : ∀ ε : ℝ, Continuous fun x : ℝ => pinchKernel ε x 0 := fun ε =>
    continuous_iff_continuousAt.2 fun x =>
      continuousAt_pinchKernel (by fun_prop) (by fun_prop) (by simp)
  have hb : ∀ ε x : ℝ, ‖pinchKernel ε x 0‖ ≤ K * Real.exp (2 * π * (ε * x - max x 0 / 2)) :=
    fun ε x => by
    have := hK ε x 0 0 (by simp)
    simp only [pinchRate, ofReal_zero, zero_mul, add_zero] at this
    refine this.trans (le_of_eq ?_)
    congr 3
    rw [zero_add]
    ring
  have hb' : ∀ ε x : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ‖pinchKernel ε x 0‖ ≤ K * Real.exp (-(2 * π) * |ε * x|) := fun ε x h0 h1 => by
    refine (hb ε x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    rw [neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_mul, abs_of_pos h0]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; linarith
    · rw [max_eq_left hx, abs_of_nonneg hx]; nlinarith
  have hΦ0 : faddeevPhiC 1 0 ≠ 0 :=
    isParameter_one.faddeevPhiC_ne_zero (by simp [halfWidth_one])
  have hl : Tendsto (fun x : ℝ => pinchKernel 0 x 0) atBot (𝓝 (faddeevPhiC 1 0)⁻¹) := by
    have hΦ : ∀ d : ℂ, |d.im| < 1 → Tendsto (fun r : ℝ => faddeevPhiC 1 (-(r : ℂ) + d)) atTop
        (𝓝 1) := fun d hd => by
      have h := (continuous_exp.tendsto _).comp (tendsto_phiLog one_pos (d := d)
        (by norm_num; exact hd))
      rw [exp_zero] at h
      exact h.congr fun r => (faddeevPhiC_one_eq (by simpa using hd)).symm
    have h1 := (hΦ 0 (by simp)).comp ((tendsto_neg_atBot_atTop (G := ℝ)).const_mul_atTop two_pos)
    have h2 := (hΦ (-(I / 2)) (by simp; norm_num)).comp (tendsto_neg_atBot_atTop (G := ℝ))
    have h3 := ((h1.mul h2).mul_const (faddeevPhiC 1 0)).inv₀ (by simpa using hΦ0)
    rw [one_mul, one_mul] at h3
    refine h3.congr fun x => ?_
    simp [pinchKernel, sub_eq_add_neg]
  have hlim : Tendsto (fun ε : ℝ => ∫ x : ℝ, pinchKernel ε (x / ε) 0) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (Set.Iic 0).indicator
        (fun x : ℝ => (Real.exp (2 * π * x) : ℂ) * (faddeevPhiC 1 0)⁻¹) x)) := by
    have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 4 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num :
        (0 : ℝ) < 1 / 4))] with ε h0 h1 using ⟨h0, h1⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => K * Real.exp (-(2 * π) * |x|))
      (.of_forall fun ε => ((hc ε).comp (continuous_id.div_const ε)).aestronglyMeasurable)
      (hε.mono fun ε h => .of_forall fun x => ?_)
      ((integrable_exp_neg_mul_abs (by positivity)).const_mul K) ?_
    · simpa [mul_div_cancel₀ _ h.1.ne'] using hb' ε (x / ε) h.1 h.2
    · filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx0
      rcases lt_or_gt_of_ne (show x ≠ 0 from hx0) with hx | hx
      · rw [Set.indicator_of_mem (show x ∈ Set.Iic 0 from hx.le)]
        refine ((hl.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hx)).const_mul _).congr' ?_
        filter_upwards [hε] with ε h
        rw [hu, mul_div_cancel₀ _ h.1.ne', Function.comp_apply, div_eq_mul_inv]
      · rw [Set.indicator_of_notMem (show x ∉ Set.Iic 0 from not_le.2 hx)]
        refine squeeze_zero_norm' (hε.mono fun ε h => hb ε (x / ε)) ?_
        have h1 : Tendsto (fun ε : ℝ => 2 * π * (x + -(x * ε⁻¹ / 2))) (𝓝[>] 0) atBot :=
          (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
            ((tendsto_inv_nhdsGT_zero.const_mul_atTop hx).atTop_div_const two_pos))).const_mul_atBot
            (by positivity)
        have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
        rw [mul_zero] at h2
        refine h2.congr' (hε.mono fun ε h => ?_)
        simp only [Function.comp_apply, ← sub_eq_add_neg]
        rw [mul_div_cancel₀ _ h.1.ne', max_eq_left (div_pos hx h.1).le, div_eq_mul_inv x]
  have hL : ‖∫ x : ℝ, (Set.Iic 0).indicator
      (fun x : ℝ => (Real.exp (2 * π * x) : ℂ) * (faddeevPhiC 1 0)⁻¹) x‖ ≠ 0 := by
    rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_complex_ofReal,
      integral_exp_mul_Iic (by positivity)]
    simp [hΦ0, Real.pi_ne_zero]
  refine ⟨fun ε h0 h1 => ((integrable_exp_neg_mul_abs (a := 2 * π * ε) (by positivity)).const_mul
    K).mono' (hc ε).aestronglyMeasurable (.of_forall fun x => ?_), ?_⟩
  · simpa [abs_mul, abs_of_pos h0, mul_assoc] using hb' ε x h0 (h1.trans (by norm_num))
  · refine (hlim.norm.pos_mul_atTop ((norm_nonneg _).lt_of_ne' hL)
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε h
    have h0 : 0 < ε := h
    rw [Measure.integral_comp_div (fun x : ℝ => pinchKernel ε x 0), norm_smul, Real.norm_eq_abs,
      abs_abs, abs_of_pos h0, mul_right_comm, mul_inv_cancel₀ h0.ne', one_mul]

/-- The bounds on heights may be weakened. -/
theorem IsWaveHeight.mono {Y κ Y' κ' lam σ δ : ℝ} (h : IsWaveHeight Y κ lam σ δ) (hY : Y ≤ Y')
    (hκ : κ' ≤ κ) : IsWaveHeight Y' κ' lam σ δ :=
  ⟨h.add_le.trans hY, h.sub_le.trans hY, h.mid_le.trans hY, fun t x => (h.rate_le t x).trans
    (neg_le_neg (mul_le_mul_of_nonneg_right hκ (by positivity)))⟩

/-- The integral of the profile is the bounded plane integral and the integral of the residues. -/
theorem integral_waveProfile_eq_pinch (h0 : 0 < ε) (h1 : ε ≤ 1 / 5) :
    ∫ x : ℝ, waveProfile 1 x * Real.exp (-(2 * π * halfWidth 1 * (1 - ε) * x)) =
      -exp (π * I * ε) * exp (-(π * I / 3)) *
        ((∫ p : ℝ × ℝ, pinchKernel ε p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
          (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I))) ∂(volume.prod volume)) +
        I * ∫ x : ℝ, pinchKernel ε x 0) := by
  set A : Fin 3 → ℝ := ![1 - ε / 2, 1 / 2 + ε / 8, 1 / 2 - ε / 8] with hA
  set C : Fin 3 → ℝ := ![ε / 4, ε / 4, ε / 4] with hC
  have hs : IsShape A C := by
    constructor <;> intro k <;> fin_cases k <;> simp [hA, hC] <;> linarith
  have e1 : 2 * A 2 = A 0 + C 1 := by simp [hA, hC]; ring
  have e2 : 1 - A 2 - C 2 = C 0 + (1 - A 1 - C 1) := by simp [hA, hC]; ring
  have e3 : idealExponent A C = 1 - ε := by simp [idealExponent, hA, hC]; ring
  obtain ⟨-, hval⟩ := integral_planeIntegrand_profile isParameter_one hs e1 e2
  obtain ⟨-, -, Y, κ, hY, hκ, -, -, hstart, -⟩ := exists_isWaveHeight hs e1 e2
  rw [e3] at hval hstart
  have hend := isWaveHeight_pinch h0 h1
  rw [← hval, integral_planeIntegrand_eq isParameter_one (Y := max Y (1 - ε / 2))
    (κ := min κ (ε / 4)) (max_lt hY (by linarith)) (lt_min hκ (by linarith))
    (hstart.mono (le_max_left _ _) (min_le_left _ _))
    (hend.mono (le_max_right _ _) (min_le_right _ _))]
  have hi := integrable_planeIntegrand isParameter_one (by linarith) (by linarith) hend
  have hp : ∀ x r : ℝ, planeIntegrand 1 (1 - ε) (ε / 2 - 1 / 2) (1 / 2) (x, r + x) =
      -exp (π * I * ε) * (pinchKernel ε x (r + (ε / 2 : ℝ) * I) /
        (1 - exp (2 * π * (r + (ε / 2 : ℝ) * I)))) := fun x r =>
    planeIntegrand_eq_pinchKernel (by linarith) (by linarith)
  obtain ⟨_, hC'⟩ := exists_norm_integral_pinchKernel_div_le
  have hlow := (hC' ε h0.le h1).1
  rw [integral_prod _ hi, mul_comm (-exp (π * I * ε)), mul_assoc, integral_prod _ hlow,
    ← integral_const_mul I, ← integral_add hlow.integral_prod_left
      ((tendsto_norm_integral_pinchKernel_zero.1 ε h0 h1).const_mul I), ← integral_const_mul (-_)]
  congr 1
  refine integral_congr_ae (hi.prod_right_ae.mono fun x hx => ?_)
  have hx' := hx.comp_add_right x
  simp only [hp] at hx'
  dsimp only
  rw [← integral_pinchKernel_div h0.le h1 (half_pos h0) (by linarith)
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 (neg_ne_zero.2 (exp_ne_zero _))) _).1 hx'),
    ← integral_const_mul, ← integral_add_right_eq_self _ x]
  simp only [hp]

/-- **The partition function of the complement of `5₂` is unbounded** at the end of its
interval. -/
theorem tendsto_norm_integral_waveProfile_atTop :
    Tendsto (fun lam : ℝ => ‖∫ x : ℝ, waveProfile 1 x *
      Real.exp (-(2 * π * halfWidth 1 * lam * x))‖) (𝓝[<] 1) atTop := by
  obtain ⟨C, hC⟩ := exists_norm_integral_pinchKernel_div_le
  have hε : Tendsto (fun lam : ℝ => 1 - lam) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0
      (sub_self 1)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun lam h => Set.mem_Ioi.2 (sub_pos.2 h)⟩
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C)
    (tendsto_norm_integral_pinchKernel_zero.2.comp hε))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num :
    (4 / 5 : ℝ) < 1))] with lam h h'
  have h0 : 0 < 1 - lam := sub_pos.2 h
  have h1 : 1 - lam ≤ 1 / 5 := by linarith [show 4 / 5 ≤ lam from h']
  have hb := (hC (1 - lam) h0.le h1).2
  have := integral_waveProfile_eq_pinch h0 h1
  rw [sub_sub_cancel] at this
  have h2 : ‖-exp (π * I * (1 - lam : ℝ)) * exp (-(π * I / 3))‖ = 1 := by
    rw [norm_mul, norm_neg, norm_exp, norm_exp]; simp
  have h3 := norm_sub_le_norm_add (I * ∫ x : ℝ, pinchKernel (1 - lam) x 0)
    (∫ p : ℝ × ℝ, pinchKernel (1 - lam) p.1 (p.2 + (-(1 / 12) : ℝ) * I) /
      (1 - exp (2 * π * (p.2 + (-(1 / 12) : ℝ) * I))) ∂(volume.prod volume))
  rw [norm_mul, norm_I, one_mul, add_comm (I * _)] at h3
  rw [this, norm_mul, h2, one_mul]
  exact le_trans (by simp only [Function.comp_apply]; linarith) h3

end QuantisationTheory.FiveTwo

end
