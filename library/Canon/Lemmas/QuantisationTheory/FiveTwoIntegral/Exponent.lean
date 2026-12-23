import Canon.Lemmas.AndersenKashaev.Semiclassical
import Canon.Lemmas.Dilogarithm.NegativeReal
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.Volume
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Deriv

/-!
# The exponent of the state integral `I_{1,3}` on a horizontal line

For small `b` the integrand `Φ_b(x) ^ 3 exp (-π i x ^ 2)` at `x = u / 2πb` is the exponential of
`E(u) / b ^ 2` up to `O(b ^ 2)` in the exponent, uniformly on closed strips `|Im u| ≤ Y < π`.  On
each line `Im u = h` with `0 < h < π` the real part of `E` is strictly concave.

## Main results

* `QuantisationTheory.FiveTwo.exists_faddeevPhi_semiclassical_strip`: the semiclassical form of
  Faddeev's quantum dilogarithm on both halves of the strip.
* `QuantisationTheory.FiveTwo.exists_re_exponent_sub_le`: the decay of the exponent away from a
  critical point on a line.
-/

open MeasureTheory Filter Topology Complex AndersenKashaev
open scoped Real

noncomputable section

namespace QuantisationTheory.FiveTwo

/-- The exponent of the summand of `I_{1,3}` at the rescaled variable `u`. -/
def exponent (u : ℂ) : ℂ :=
  3 * sinhMoment 0 u - I * u ^ 2 / (4 * π)

/-- The derivative of the exponent. -/
def slope (u : ℂ) : ℂ :=
  I / (2 * π) * (3 * log (1 + exp u) - u)

/-- The second derivative of the exponent. -/
def curvature (u : ℂ) : ℂ :=
  I / (2 * π) * (3 * (exp u / (1 + exp u)) - 1)

/-- The point at height `h` over the real number `r`. -/
def onLine (h r : ℝ) : ℂ :=
  r + h * I

/-- The real part of a point of the line. -/
@[simp] theorem onLine_re (h r : ℝ) : (onLine h r).re = r := by simp [onLine]

/-- The imaginary part of a point of the line. -/
@[simp] theorem onLine_im (h r : ℝ) : (onLine h r).im = h := by simp [onLine]

/-- The derivative of the zeroth moment. -/
theorem hasDerivAt_sinhMoment_zero {u : ℂ} (hu : |u.im| < π) :
    HasDerivAt (sinhMoment 0) (I / (2 * π) * log (1 + exp u)) u := by
  refine (hasDerivAt_sinhMoment zero_le_one hu).congr_deriv ?_
  rw [zero_add, sinhMoment_one hu]
  ring

/-- The zeroth moment at the origin is `iπ / 24`. -/
theorem sinhMoment_zero_zero : sinhMoment 0 0 = π * I / 24 := by
  rw [sinhMoment_zero (by simp [Real.pi_pos]), exp_zero]
  have h : dilog (-1) = ((-(π ^ 2 / 12) : ℝ) : ℂ) := by
    have him : (dilog (-1)).im = 0 := by
      simpa using dilog_neg_ofReal_im (zero_le_one' ℝ)
    have hre : (dilog (-1)).re = -(π ^ 2 / 12) := by
      have := Complex.dilog_exp_mul_I_re (θ := π) Real.pi_pos.le
        (by linarith [Real.pi_pos])
      rw [exp_pi_mul_I] at this
      rw [this]
      ring
    exact Complex.ext (by rw [hre, ofReal_re]) (by rw [him, ofReal_im])
  rw [h]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp
  ring

/-- In the strip `log (1 + exp (-u)) = log (1 + exp u) - u`. -/
theorem log_one_add_exp_neg {u : ℂ} (hu : |u.im| < π) :
    log (1 + exp (-u)) = log (1 + exp u) - u := by
  set G : ℂ → ℂ := fun v => log (1 + exp (-v)) - (log (1 + exp v) - v) with hG
  have hd : ∀ v : ℂ, |v.im| < π → HasDerivAt G 0 v := fun v hv => by
    have hv' : |(-v).im| < π := by simpa using hv
    refine (((hasDerivAt_log_one_add_exp hv').comp v (hasDerivAt_neg v)).sub
      ((hasDerivAt_log_one_add_exp hv).sub (hasDerivAt_id' v))).congr_deriv ?_
    have h1 := slitPlane_ne_zero (one_add_exp_mem_slitPlane hv)
    have h2 := slitPlane_ne_zero (one_add_exp_mem_slitPlane hv')
    rw [exp_neg] at h2 ⊢
    have := exp_ne_zero v
    rw [show 1 + (exp v)⁻¹ = (1 + exp v) / exp v by field_simp; ring]
    field_simp
    ring
  have hconv : Convex ℝ {v : ℂ | |v.im| < π} := by
    have : {v : ℂ | |v.im| < π} = {v : ℂ | -π < v.im} ∩ {v : ℂ | v.im < π} := by
      ext v; simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hopen : IsOpen {v : ℂ | |v.im| < π} := isOpen_lt (by fun_prop) continuous_const
  have h0 : G u = G 0 := hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) hu (by simp [Real.pi_pos])
  have : G u = 0 := by rw [h0]; simp [hG]
  exact sub_eq_zero.1 this

/-- The inversion formula of the zeroth moment. -/
theorem sinhMoment_zero_add_neg {u : ℂ} (hu : |u.im| < π) :
    sinhMoment 0 u + sinhMoment 0 (-u) = I * u ^ 2 / (4 * π) + π * I / 12 := by
  set G : ℂ → ℂ := fun v =>
    sinhMoment 0 v + sinhMoment 0 (-v) - (I * v ^ 2 / (4 * π) + π * I / 12) with hG
  have hd : ∀ v : ℂ, |v.im| < π → HasDerivAt G 0 v := fun v hv => by
    have hv' : |(-v).im| < π := by simpa using hv
    refine (((hasDerivAt_sinhMoment_zero hv).add
      ((hasDerivAt_sinhMoment_zero hv').comp v (hasDerivAt_neg v))).sub
      (((((hasDerivAt_id' v).fun_pow 2).const_mul I).div_const _).add_const _)).congr_deriv ?_
    rw [log_one_add_exp_neg hv]
    ring
  have hconv : Convex ℝ {v : ℂ | |v.im| < π} := by
    have : {v : ℂ | |v.im| < π} = {v : ℂ | -π < v.im} ∩ {v : ℂ | v.im < π} := by
      ext v; simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hopen : IsOpen {v : ℂ | |v.im| < π} := isOpen_lt (by fun_prop) continuous_const
  have h0 : G u = G 0 := hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) hu (by simp [Real.pi_pos])
  have : G u = 0 := by
    rw [h0, hG]
    simp only [neg_zero, sinhMoment_zero_zero]
    ring
  exact sub_eq_zero.1 this

/-- On a closed strip `log Φ_b (u / 2πb) = S(u) / b ^ 2 + O(b ^ 2)`. -/
theorem exists_faddeevPhi_semiclassical_strip {Y : ℝ} (hY : Y < π) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℂ, |u.im| ≤ Y →
      ∃ R : ℂ, ‖R‖ ≤ C * b ^ 2 ∧
        faddeevPhi b (u / (2 * π * b)) = exp (sinhMoment 0 u / b ^ 2 + R) := by
  obtain ⟨C, hC⟩ := exists_faddeevPhi_semiclassical hY
  refine ⟨|C| + π / 12, fun b hb hb1 u hu => ?_⟩
  have hπ := Real.pi_pos
  have hsq : 0 ≤ b ^ 2 := sq_nonneg b
  rcases le_total u.re 0 with hre | hre
  · obtain ⟨R, hR, h⟩ := hC b hb hb1 u hre hu
    refine ⟨R, hR.trans (mul_le_mul_of_nonneg_right ?_ hsq), h⟩
    linarith [le_abs_self C]
  · obtain ⟨R, hR, h⟩ := hC b hb hb1 (-u) (by simpa using hre) (by simpa using hu)
    refine ⟨π * I * (b : ℂ) ^ 2 / 12 - R, ?_, ?_⟩
    · refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_div, norm_pow, norm_real, norm_I, RCLike.norm_ofNat, mul_one,
        Real.norm_of_nonneg hπ.le, Real.norm_of_nonneg hb.le]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hsq]
    · have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
      have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      have hz : |(u / (2 * π * b)).im| < (b + b⁻¹) / 2 := by
        rw [show (2 : ℂ) * π * b = ((2 * π * b : ℝ) : ℂ) by push_cast; ring, div_ofReal_im,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * b),
          div_lt_iff₀ (by positivity)]
        have : (b + b⁻¹) / 2 * (2 * π * b) = π * b ^ 2 + π := by field_simp
        rw [this]
        linarith [mul_pos hπ (pow_pos hb 2)]
      have hinv := StateIntegral.faddeevPhi_mul_neg hb hz
      rw [← neg_div, h, ← exp_add] at hinv
      rw [eq_div_of_mul_eq (exp_ne_zero _) hinv, ← exp_sub]
      congr 1
      rw [show sinhMoment 0 (-u) = I * u ^ 2 / (4 * π) + π * I / 12 - sinhMoment 0 u from
        eq_sub_of_add_eq (by rw [add_comm]; exact sinhMoment_zero_add_neg (hu.trans_lt hY))]
      field_simp
      ring

/-- The exponent is differentiable in the strip. -/
theorem hasDerivAt_exponent {u : ℂ} (hu : |u.im| < π) : HasDerivAt exponent (slope u) u := by
  refine (((hasDerivAt_sinhMoment_zero hu).const_mul 3).sub
    ((((hasDerivAt_id' u).fun_pow 2).const_mul I).div_const _)).congr_deriv ?_
  rw [slope]
  ring

/-- The slope is differentiable in the strip. -/
theorem hasDerivAt_slope {u : ℂ} (hu : |u.im| < π) : HasDerivAt slope (curvature u) u :=
  (((hasDerivAt_log_one_add_exp hu).const_mul 3).sub (hasDerivAt_id' u)).const_mul _

/-- The exponent is differentiable along a line. -/
theorem hasDerivAt_exponent_onLine {h : ℝ} (hh : |h| < π) (r : ℝ) :
    HasDerivAt (fun r : ℝ => exponent (onLine h r)) (slope (onLine h r)) r := by
  have h' := (hasDerivAt_exponent (u := onLine h r) (by simpa using hh)).comp (r : ℂ)
    ((hasDerivAt_id' (r : ℂ)).add_const ((h : ℂ) * I))
  rw [mul_one] at h'
  exact h'.comp_ofReal

/-- The slope is differentiable along a line. -/
theorem hasDerivAt_slope_onLine {h : ℝ} (hh : |h| < π) (r : ℝ) :
    HasDerivAt (fun r : ℝ => slope (onLine h r)) (curvature (onLine h r)) r := by
  have h' := (hasDerivAt_slope (u := onLine h r) (by simpa using hh)).comp (r : ℂ)
    ((hasDerivAt_id' (r : ℂ)).add_const ((h : ℂ) * I))
  rw [mul_one] at h'
  exact h'.comp_ofReal

/-- The real part of the curvature on a line. -/
theorem re_curvature_onLine (h r : ℝ) :
    (curvature (onLine h r)).re =
      -(3 * (Real.exp r * Real.sin h) / (2 * π * normSq (1 + exp (onLine h r)))) := by
  rw [curvature, show (I / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_im, sub_re, one_im, one_re,
    div_im, div_re, add_re, add_im, exp_re, exp_im, onLine_re, onLine_im, re_ofNat, im_ofNat]
  ring

/-- The exponent is strictly concave on a line in the upper half of the strip. -/
theorem re_curvature_onLine_neg {h : ℝ} (h0 : 0 < h) (hπ : h < π) (r : ℝ) :
    (curvature (onLine h r)).re < 0 := by
  rw [re_curvature_onLine, neg_neg_iff_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hn : 0 < normSq (1 + exp (onLine h r)) :=
    normSq_pos.2 (slitPlane_ne_zero (one_add_exp_mem_slitPlane
      (by rw [onLine_im, abs_of_pos h0]; exact hπ)))
  have := Real.pi_pos
  positivity

/-- Away from a critical point on a line the real part of the exponent decays quadratically near
the point and linearly far from it. -/
theorem exists_re_exponent_sub_le {h r₀ : ℝ} (h0 : 0 < h) (hπ : h < π)
    (hcrit : slope (onLine h r₀) = 0) :
    ∃ q : ℝ, 0 < q ∧ ∀ x : ℝ,
      (exponent (onLine h (r₀ + x))).re - (exponent (onLine h r₀)).re ≤
        -q * min (x ^ 2) |x| := by
  have hh : |h| < π := by rwa [abs_of_pos h0]
  set g : ℝ → ℝ := fun x => (exponent (onLine h (r₀ + x))).re - (exponent (onLine h r₀)).re
    with hg
  set g' : ℝ → ℝ := fun x => (slope (onLine h (r₀ + x))).re with hg'
  set g'' : ℝ → ℝ := fun x => (curvature (onLine h (r₀ + x))).re with hg''
  have d1 : ∀ x, HasDerivAt g (g' x) x := fun x =>
    (reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_exponent_onLine hh (r₀ + x)).comp_const_add r₀ x)).sub_const _
  have d2 : ∀ x, HasDerivAt g' (g'' x) x := fun x =>
    reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_slope_onLine hh (r₀ + x)).comp_const_add r₀ x)
  have hg'0 : g' 0 = 0 := by simp [hg', hcrit]
  have hg0 : g 0 = 0 := by simp [hg]
  have hcont : Continuous g'' := by
    simp only [hg'', curvature, onLine]
    refine continuous_re.comp (continuous_const.mul ((continuous_const.mul (Continuous.div
      (by fun_prop) (by fun_prop) fun x => ?_)).sub continuous_const))
    exact slitPlane_ne_zero (one_add_exp_mem_slitPlane (by simpa using hh))
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ hcont.continuousOn
  have hneg : ∀ x, g'' x < 0 := fun x => re_curvature_onLine_neg h0 hπ _
  set q : ℝ := -g'' m / 2 with hq
  have hq0 : 0 < q := by have := hneg m; rw [hq]; linarith
  have hquad : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x ≤ -q * x ^ 2 := by
    set k : ℝ → ℝ := fun x => g x + q * x ^ 2 with hk
    have dk : ∀ x, HasDerivAt k (g' x + 2 * q * x) x := fun x =>
      ((d1 x).add ((hasDerivAt_pow 2 x).const_mul q)).congr_deriv (by push_cast; ring)
    have dk' : ∀ x, HasDerivAt (fun x => g' x + 2 * q * x) (g'' x + 2 * q) x := fun x =>
      ((d2 x).add ((hasDerivAt_id' x).const_mul (2 * q))).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x => g' x + 2 * q * x) (Set.Icc (-1 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (dk' x).continuousAt.continuousWithinAt)
        (fun x _ => (dk' x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [(dk' x).deriv]
          have : g'' x ≤ g'' m := hm (interior_subset hx)
          rw [hq]
          linarith
    have hz : (fun x => g' x + 2 * q * x) 0 = 0 := by simp [hg'0]
    have k0 : k 0 = 0 := by simp [hk, hg0]
    intro x hx
    have : k x ≤ k 0 := by
      rcases le_total x 0 with hx0 | hx0
      · refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 0)
          (fun y _ => (dk y).continuousAt.continuousWithinAt)
          (fun y _ => (dk y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
          ⟨hx.1, hx0⟩ (Set.right_mem_Icc.2 (by norm_num)) hx0
        rw [interior_Icc] at hy
        rw [(dk y).deriv, ← hz]
        exact hanti ⟨hy.1.le, by linarith [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2.le
      · refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
          (fun y _ => (dk y).continuousAt.continuousWithinAt)
          (fun y _ => (dk y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
          (Set.left_mem_Icc.2 (by norm_num)) ⟨hx0, hx.2⟩ hx0
        rw [interior_Icc] at hy
        rw [(dk y).deriv, ← hz]
        exact hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hy.1], hy.2.le⟩ hy.1.le
    rw [k0] at this
    simp only [hk] at this
    linarith
  have hconc : ConcaveOn ℝ Set.univ g :=
    concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
      (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt)
      fun x _ => (hneg x).le
  refine ⟨q, hq0, fun x => ?_⟩
  change g x ≤ _
  rcases le_or_gt |x| 1 with hx | hx
  · refine (hquad x (abs_le.1 hx)).trans ?_
    nlinarith [min_le_left (x ^ 2) |x|]
  · have hx0 : 0 < |x| := one_pos.trans hx
    have hmem : x / |x| ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_abs, div_self hx0.ne']
    have hc := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
      (show 0 ≤ 1 - 1 / |x| by rw [sub_nonneg, div_le_one hx0]; exact hx.le)
      (show 0 ≤ 1 / |x| by positivity) (by ring)
    simp only [smul_eq_mul, hg0, mul_zero, zero_add, one_div_mul_eq_div] at hc
    have := hquad _ hmem
    have e : (x / |x|) ^ 2 = 1 := by
      rw [div_pow, sq_abs, div_self]
      exact pow_ne_zero 2 (abs_pos.1 hx0)
    rw [e, mul_one] at this
    have h3 : g x / |x| ≤ -q := hc.trans this
    rw [div_le_iff₀ hx0] at h3
    refine h3.trans ?_
    nlinarith [min_le_right (x ^ 2) |x|]

end QuantisationTheory.FiveTwo

end
