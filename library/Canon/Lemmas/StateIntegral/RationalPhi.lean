import Canon.Lemmas.StateIntegral.ClosedExponent
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.SinhPairIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The quantum dilogarithm at a rational point

At `b ^ 2 = M / N` the logarithmic derivative of the quantum dilogarithm is a Fourier integral
which is evaluated by residues, and the constant of integration is found from the inversion
formula and the limit at `-∞`.

## Main results

* `StateIntegral.faddeevPhi_eq_exp_closedExponent`
-/

noncomputable section

open MeasureTheory Filter Topology Complex

namespace StateIntegral

/-- The parameter `b = √(M / N)`. -/
def ratB (M N : ℕ) : ℝ :=
  √((M : ℝ) / N)

/-- The parameter `s = √(MN)`. -/
def ratS (M N : ℕ) : ℝ :=
  √((M : ℝ) * N)

/-- The parameter `b` of a rational point is positive. -/
theorem ratB_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : 0 < ratB M N :=
  Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 hM) (Nat.cast_pos.2 hN))

/-- The scale of a rational point is positive. -/
theorem ratS_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : 0 < ratS M N :=
  Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hM) (Nat.cast_pos.2 hN))

/-- The square of the scale is `M N`. -/
theorem ratS_mul_self (M N : ℕ) : ratS M N * ratS M N = (M : ℝ) * N :=
  Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N))

/-- The scale times `b` is `M`. -/
theorem ratS_mul_ratB {M N : ℕ} (hN : 0 < N) : ratS M N * ratB M N = M := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [ratS, ratB, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N)),
    show (M : ℝ) * N * (M / N) = M * M by field_simp, Real.sqrt_mul_self (Nat.cast_nonneg M)]

/-- The parameter `b` is `M` divided by the scale. -/
theorem ratB_eq_div {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : ratB M N = M / ratS M N := by
  rw [eq_div_iff (ratS_pos hM hN).ne', mul_comm, ratS_mul_ratB hN]

/-- The inverse of `b` is `N` divided by the scale. -/
theorem ratB_inv_eq_div {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : (ratB M N)⁻¹ = N / ratS M N := by
  have hs := (ratS_pos hM hN).ne'
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [ratB_eq_div hM hN, inv_div, div_eq_div_iff hM' hs, ratS_mul_self, mul_comm]

/-- The square of `b` is `M / N`. -/
theorem ratB_sq (M N : ℕ) : ratB M N ^ 2 = (M : ℝ) / N :=
  Real.sq_sqrt (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N))

/-- The coordinate `z = x / (2π√(MN))`. -/
def ratPoint (M N : ℕ) (x : ℂ) : ℂ :=
  x / (2 * Real.pi * ratS M N)

/-- The real part of the rescaled point. -/
theorem ratPoint_re (M N : ℕ) (x : ℂ) :
    (ratPoint M N x).re = x.re / (2 * Real.pi * ratS M N) := by
  rw [ratPoint, show 2 * (Real.pi : ℂ) * ratS M N = ((2 * Real.pi * ratS M N : ℝ) : ℂ) by
    push_cast; ring, div_ofReal_re]

/-- The imaginary part of the rescaled point. -/
theorem ratPoint_im (M N : ℕ) (x : ℂ) :
    (ratPoint M N x).im = x.im / (2 * Real.pi * ratS M N) := by
  rw [ratPoint, show 2 * (Real.pi : ℂ) * ratS M N = ((2 * Real.pi * ratS M N : ℝ) : ℂ) by
    push_cast; ring, div_ofReal_im]

/-- Rescaling commutes with negation. -/
theorem ratPoint_neg (M N : ℕ) (x : ℂ) : ratPoint M N (-x) = -ratPoint M N x :=
  neg_div _ _

/-- Rescaling carries the strip of height `π (M + N)` into the strip of Faddeev's function. -/
theorem abs_ratPoint_im_lt {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℂ}
    (hx : |x.im| < Real.pi * (M + N)) :
    |(ratPoint M N x).im| < (ratB M N + (ratB M N)⁻¹) / 2 := by
  have hs := ratS_pos hM hN
  rw [ratPoint_im, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * ratS M N),
    ratB_inv_eq_div hM hN, ratB_eq_div hM hN, ← add_div, div_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- The logarithm of the quantum dilogarithm at `x / (2π√(MN))` given by its defining integral. -/
def ratExponent (M N : ℕ) (x : ℂ) : ℂ :=
  ∫ t : ℝ, phiKernel (ratB M N) (ratPoint M N x)
    (t + (Real.pi * min (ratB M N) (ratB M N)⁻¹ / 2 : ℝ) * I)

/-- The logarithmic derivative is a Fourier integral of two hyperbolic sines. -/
theorem hasDerivAt_ratExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℂ}
    (hx : |x.im| < Real.pi * (M + N)) :
    HasDerivAt (ratExponent M N) (-I / (4 * Real.pi) * ∫ u : ℝ, sinhPairKernel M N (x / Real.pi)
      (u + (Real.pi * min (ratB M N) (ratB M N)⁻¹ / 2 / ratS M N : ℝ) * I)) x := by
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  set b := ratB M N with hbdef
  set s := ratS M N with hsdef
  set c : ℝ := Real.pi * min b b⁻¹ / 2 with hc
  have hd : HasDerivAt (ratPoint M N) (1 / (2 * Real.pi * s)) x :=
    (hasDerivAt_id x).div_const _
  refine ((hasDerivAt_integral_phiKernel hb (isPhiHeight_default hb)
    (abs_ratPoint_im_lt hM hN hx)).comp x hd).congr_deriv ?_
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hbC : (b : ℂ) = M / s := by rw [hbdef, ratB_eq_div hM hN, hsdef]; push_cast; ring
  have hbiC : (b : ℂ)⁻¹ = N / s := by
    rw [← ofReal_inv, hbdef, ratB_inv_eq_div hM hN, hsdef]; push_cast; ring
  have hpt : ∀ t : ℝ,
      exp (-2 * I * ratPoint M N x * ((t : ℂ) + c * I)) /
          (sinh (b * ((t : ℂ) + c * I)) * sinh (((t : ℂ) + c * I) / b)) =
        sinhPairKernel M N (x / Real.pi) (((s⁻¹ * t : ℝ) : ℂ) + (c / s : ℝ) * I) := by
    intro t
    have e1 : (b : ℂ) * ((t : ℂ) + c * I) = M * (((s⁻¹ * t : ℝ) : ℂ) + (c / s : ℝ) * I) := by
      rw [hbC]; push_cast; field_simp
    have e2 : ((t : ℂ) + c * I) / b = N * (((s⁻¹ * t : ℝ) : ℂ) + (c / s : ℝ) * I) := by
      rw [div_eq_mul_inv, hbiC]; push_cast; field_simp
    have e3 : -2 * I * ratPoint M N x * ((t : ℂ) + c * I) =
        -I * (x / Real.pi) * (((s⁻¹ * t : ℝ) : ℂ) + (c / s : ℝ) * I) := by
      rw [ratPoint, ← hsdef]; push_cast; field_simp
    simp only [sinhPairKernel, e1, e2, e3]
  rw [integral_congr_ae (.of_forall hpt)]
  rw [Measure.integral_comp_mul_left (fun u : ℝ => sinhPairKernel M N (x / Real.pi)
    ((u : ℂ) + (c / s : ℝ) * I)), inv_inv, abs_of_pos hs, real_smul]
  field_simp
  ring

/-- The region `Re x > 0`, `|Im x| < π (M + N)`. -/
def halfStrip (M N : ℕ) : Set ℂ :=
  {x | 0 < x.re} ∩ {x | |x.im| < Real.pi * (M + N)}

/-- The half strip is open. -/
theorem isOpen_halfStrip (M N : ℕ) : IsOpen (halfStrip M N) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

/-- The half strip is convex. -/
theorem convex_halfStrip (M N : ℕ) : Convex ℝ (halfStrip M N) := by
  refine (convex_halfSpace_re_gt 0).inter ?_
  have : {x : ℂ | |x.im| < Real.pi * (M + N)} =
      imLm ⁻¹' Set.Ioo (-(Real.pi * (M + N))) (Real.pi * (M + N)) := by
    ext x; simp [abs_lt]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage imLm

/-- The two exponents have the same derivative. -/
theorem hasDerivAt_ratExponent_sub_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {x : ℂ} (hx : x ∈ halfStrip M N) :
    HasDerivAt (fun x => ratExponent M N x - closedExponent M N x) 0 x := by
  obtain ⟨D, hD, hDe⟩ := exists_hasDerivAt_closedExponent hM hN hMN hx.1
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  set c : ℝ := Real.pi * min (ratB M N) (ratB M N)⁻¹ / 2 / ratS M N with hc
  have hc0 : 0 < c := by
    have := lt_min hb (inv_pos.2 hb)
    positivity
  have h1 : c * M < Real.pi := by
    have := min_le_right (ratB M N) (ratB M N)⁻¹
    have hbb : (ratB M N)⁻¹ * (M / ratS M N) = 1 := by
      rw [← ratB_eq_div hM hN, inv_mul_cancel₀ hb.ne']
    have : c * M ≤ Real.pi / 2 := by
      calc c * M = Real.pi / 2 * (min (ratB M N) (ratB M N)⁻¹ * (M / ratS M N)) := by
            rw [hc]; field_simp
        _ ≤ Real.pi / 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hbb]
            gcongr
        _ = _ := mul_one _
    linarith [Real.pi_pos]
  have h2 : c * N < Real.pi := by
    have hbb : ratB M N * (N / ratS M N) = 1 := by
      rw [← ratB_inv_eq_div hM hN, mul_inv_cancel₀ hb.ne']
    have : c * N ≤ Real.pi / 2 := by
      calc c * N = Real.pi / 2 * (min (ratB M N) (ratB M N)⁻¹ * (N / ratS M N)) := by
            rw [hc]; field_simp
        _ ≤ Real.pi / 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hbb]
            gcongr
            exact min_le_left _ _
        _ = _ := mul_one _
    linarith [Real.pi_pos]
  have hξ : |(x / Real.pi : ℂ).im| < M + N := by
    rw [div_ofReal_im, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos, mul_comm]
    exact hx.2
  have hJ := one_sub_mul_integral_sinhPairKernel hM hN hMN hξ hc0 h1 h2
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [mul_div_cancel₀ _ hπ] at hJ
  have hne : 1 - (-1 : ℂ) ^ (M + N) * exp x ≠ 0 := fun h => by
    have h' := congrArg norm (sub_eq_zero.1 h).symm
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_exp] at h'
    exact absurd h' (Real.one_lt_exp_iff.2 hx.1).ne'
  refine ((hasDerivAt_ratExponent hM hN hx.2).sub hD).congr_deriv ?_
  refine sub_eq_zero.2 (mul_left_cancel₀ hne ?_)
  rw [hDe, ← hc, mul_left_comm, hJ, ← mul_assoc,
    show -I / (4 * (Real.pi : ℂ)) * (2 * Real.pi * I) = -(I * I) / 2 by field_simp; ring, I_mul_I]
  norm_num

/-- The exponent at a rational point tends to zero far to the left. -/
theorem tendsto_ratExponent_neg {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    Tendsto (fun r : ℝ => ratExponent M N (-(r : ℂ))) atTop (𝓝 0) := by
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  set c : ℝ := Real.pi * min (ratB M N) (ratB M N)⁻¹ / 2 with hc
  have hc0 : 0 < c := by
    have := lt_min hb (inv_pos.2 hb)
    positivity
  obtain ⟨K, _, hK⟩ := norm_phiKernel_le hb (isPhiHeight_default hb)
  set Q : ℝ := ratB M N + (ratB M N)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  have hbd : ∀ r : ℝ, ‖ratExponent M N (-(r : ℂ))‖ ≤
      (K * ∫ t : ℝ, Real.exp (-Q * |t|)) * Real.exp (-(c / (Real.pi * ratS M N)) * r) := by
    intro r
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hQ0).const_mul
      (K * Real.exp (-(c / (Real.pi * ratS M N)) * r))) (.of_forall fun t => ?_)).trans
        (le_of_eq ?_)
    · refine (hK (ratPoint M N (-(r : ℂ))) t).trans (le_of_eq ?_)
      rw [ratPoint_re, ratPoint_im]
      simp only [neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_div, abs_zero, mul_zero,
        sub_zero, ← hc]
      congr 2
      field_simp
    · rw [integral_const_mul]; ring
  refine squeeze_zero_norm hbd ?_
  have : Tendsto (fun r : ℝ => Real.exp (-(c / (Real.pi * ratS M N)) * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
      have : 0 < c / (Real.pi * ratS M N) := by positivity
      linarith))
  simpa using this.const_mul (K * ∫ t : ℝ, Real.exp (-Q * |t|))

/-- The dual variable tends to zero far to the right. -/
theorem tendsto_dualVar (M N : ℕ) (d : ℂ) :
    Tendsto (fun r : ℝ => dualVar M N (r + d)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_dualVar, add_re, ofReal_re]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_id))

/-- The weighted sum of logarithms over the roots tends to zero far to the right. -/
theorem tendsto_rootSum {M : ℕ} (N : ℕ) (hM : 0 < M) (d : ℂ) :
    Tendsto (fun r : ℝ =>
      ∑ j ∈ Finset.Ico 1 M, log (1 - rootOfUnity N M ^ j * rootVar M N (r + d)) * ((j : ℂ) / M))
      atTop (𝓝 0) := by
  have hy : Tendsto (fun r : ℝ => rootVar M N (r + d)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_rootVar, add_re, ofReal_re]
    exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)).atBot_div_const
        (Nat.cast_pos.2 hM : (0 : ℝ) < M))
  have h : ∀ j ∈ Finset.Ico 1 M, Tendsto (fun r : ℝ =>
      log (1 - rootOfUnity N M ^ j * rootVar M N (r + d)) * ((j : ℂ) / M)) atTop (𝓝 0) := by
    intro j _
    have h1 : Tendsto (fun r : ℝ => 1 - rootOfUnity N M ^ j * rootVar M N (r + d))
        atTop (𝓝 1) := by
      simpa using (hy.const_mul (rootOfUnity N M ^ j)).const_sub 1
    simpa using (((continuousAt_clog one_mem_slitPlane).tendsto.comp h1).mul_const ((j : ℂ) / M))
  simpa using tendsto_finsetSum _ h

/-- Far to the right the closed exponent is asymptotic to its quadratic part. -/
theorem tendsto_closedExponent_sub {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (d : ℂ) :
    Tendsto (fun r : ℝ => closedExponent M N (r + d) -
      (Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
        I * ((r : ℂ) + d) ^ 2 / (4 * Real.pi * M * N))) atTop (𝓝 0) := by
  have hv := tendsto_dualVar M N d
  have hlog : Tendsto (fun r : ℝ => log (1 - dualVar M N (r + d))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 - dualVar M N (r + d)) atTop (𝓝 1) := by
      simpa using hv.const_sub 1
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp h1
  have hli : Tendsto (fun r : ℝ => dilog (dualVar M N (r + d))) atTop (𝓝 0) := by
    have h0 : dilog 0 = 0 := by simp [dilog]
    have := (differentiableAt_dilog (z := 0) (by simp)).continuousAt.tendsto.comp hv
    rwa [h0] at this
  have hxlog : Tendsto (fun r : ℝ => ((r : ℂ) + d) * log (1 - dualVar M N (r + d)))
      atTop (𝓝 0) := by
    set g : ℂ → ℂ := fun v => log (1 - v)
    have hg : DifferentiableAt ℂ g 0 :=
      (differentiableAt_id.const_sub 1).clog (by simp)
    have hxv : Tendsto (fun r : ℝ => ((r : ℂ) + d) * dualVar M N (r + d)) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ‖d‖)).const_mul (Real.exp (-d.re))
      simp only [mul_zero, add_zero] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [norm_mul, norm_dualVar, add_re, ofReal_re, neg_add, Real.exp_add, pow_one]
      calc ‖(r : ℂ) + d‖ * (Real.exp (-r) * Real.exp (-d.re))
          ≤ (r + ‖d‖) * (Real.exp (-r) * Real.exp (-d.re)) := by
            gcongr
            simpa [abs_of_nonneg hr] using norm_add_le (r : ℂ) d
        _ = _ := by ring
    have := hxv.mul ((continuousAt_dslope_same.2 hg).tendsto.comp hv)
    rw [zero_mul] at this
    refine this.congr fun r => ?_
    have hne : dualVar M N (r + d) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (exp_ne_zero _)
    simp only [Function.comp, g, dslope_of_ne _ hne, slope_def_field, sub_zero, log_one]
    field_simp
  have := ((((hxlog.sub hli).const_mul (I / (2 * Real.pi * M * N))).add
    (hlog.mul_const (((M : ℂ) + N) / (2 * M * N) - 1))).add (tendsto_rootSum N hM d)).add
      (tendsto_rootSum M hN d)
  simp only [sub_zero, mul_zero, zero_mul, add_zero] at this
  refine this.congr fun r => ?_
  simp only [closedExponent]
  ring

/-- On the half strip the defining integral equals the closed exponent. -/
theorem ratExponent_eq_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {x : ℂ} (hx : x ∈ halfStrip M N) : ratExponent M N x = closedExponent M N x := by
  set F : ℂ → ℂ := fun x => ratExponent M N x - closedExponent M N x
  have hconst : ∀ y ∈ halfStrip M N, F y = F x := fun y hy =>
    (convex_halfStrip M N).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun z hz => (hasDerivAt_ratExponent_sub_closedExponent hM hN hMN hz).differentiableAt
        |>.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen (isOpen_halfStrip M N) hz]
        exact ((hasDerivAt_ratExponent_sub_closedExponent hM hN hMN hz).hasFDerivAt.fderiv).trans
          (by ext; simp))
      hy hx
  have hmem : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ halfStrip M N := fun r hr =>
    ⟨by simpa using hr, by
      simp only [Set.mem_ofPred_eq, ofReal_im, abs_zero]
      have : (0 : ℝ) < M := Nat.cast_pos.2 hM
      positivity⟩
  have hlim : Tendsto (fun r : ℝ => F r) atTop (𝓝 0) := by
    have h := ((tendsto_ratExponent_neg hM hN).neg).sub (tendsto_closedExponent_sub hM hN 0)
    rw [neg_zero, sub_zero] at h
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hb := ratB_pos hM hN
    have hi := integral_phiKernel_add_neg hb (abs_ratPoint_im_lt hM hN (hmem r hr).2)
    rw [← ratPoint_neg] at hi
    change ratExponent M N r + ratExponent M N (-(r : ℂ)) = _ at hi
    have hquad : Real.pi * I * ratPoint M N r ^ 2 +
        Real.pi * I * ((ratB M N : ℂ) ^ 2 + ((ratB M N : ℂ) ^ 2)⁻¹) / 12 =
        Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
          I * (r : ℂ) ^ 2 / (4 * Real.pi * M * N) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      rw [ratPoint, div_pow, show (2 * (Real.pi : ℂ) * ratS M N) ^ 2 =
          4 * (Real.pi : ℂ) ^ 2 * ((ratS M N * ratS M N : ℝ) : ℂ) by push_cast; ring,
        ratS_mul_self, ← ofReal_pow (ratB M N), ratB_sq]
      push_cast
      field_simp
      ring
    rw [hquad] at hi
    simp only [F]
    linear_combination -hi
  have : Tendsto (fun r : ℝ => F r) atTop (𝓝 (F x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using (hconst r (hmem r hr)).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique this hlim)

/-- **The quantum dilogarithm at `b ^ 2 = M / N`** is the exponential of the closed exponent. -/
theorem faddeevPhi_eq_exp_closedExponent {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {x : ℂ} (hx : 0 < x.re) (hx' : |x.im| < Real.pi * (M + N)) :
    faddeevPhi (ratB M N) (ratPoint M N x) = exp (closedExponent M N x) := by
  rw [faddeevPhi_eq (ratB_pos hM hN) (abs_ratPoint_im_lt hM hN hx'),
    ← ratExponent_eq_closedExponent hM hN hMN ⟨hx, hx'⟩]
  rfl

end StateIntegral

end
