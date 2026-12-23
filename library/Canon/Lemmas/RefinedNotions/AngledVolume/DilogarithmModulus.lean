import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Exponent
import Canon.Lemmas.StateIntegral.Volume

/-!
# The leading term of the quantum dilogarithm and ideal tetrahedra

On a horizontal line of the strip the real part of the leading term `S(u)` of `b² log Φ_b (u/2πb)`
is the Legendre transform of the volume of an ideal tetrahedron as a function of its angles: for
angles `α + β + γ = π` and real `r` it is `2π Re S(r - (β + γ)i) ≥ β r + Λ(α) + Λ(β) + Λ(γ)`, with
equality at the shape of the tetrahedron.

## Main results

* `RefinedNotions.AngledVolume.two_pi_mul_re_sinhMoment_saddle`: the value at the shape.
* `RefinedNotions.AngledVolume.lobachevsky_add_le_re_sinhMoment`: the inequality.
-/

noncomputable section

open Complex AndersenKashaev
open QuantisationTheory.FiveTwo (hasDerivAt_sinhMoment_zero)
open Hyperbolic (lobachevsky)
open scoped Real

namespace RefinedNotions.AngledVolume

variable {c ω : ℝ}

/-- The logarithm of the ratio of the sides of the triangle with angles `π - c`, `ω`, `c - ω`. -/
def logRatio (c ω : ℝ) : ℝ :=
  Real.log (Real.sin ω) - Real.log (Real.sin (c - ω))

theorem sin_pos_of_mem (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    0 < Real.sin ω ∧ 0 < Real.sin (c - ω) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans hc),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem exp_logRatio (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    Real.exp (logRatio c ω) = Real.sin ω / Real.sin (c - ω) := by
  obtain ⟨hs, hs'⟩ := sin_pos_of_mem h0 h1 hc
  rw [logRatio, Real.exp_sub, Real.exp_log hs, Real.exp_log hs']

/-- The third side of the triangle. -/
theorem one_add_exp_logRatio (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    1 + exp (logRatio c ω - c * I) =
      ((Real.sin c / Real.sin (c - ω) : ℝ) : ℂ) * exp ((-ω : ℝ) * I) := by
  obtain ⟨hs, hs'⟩ := sin_pos_of_mem h0 h1 hc
  have e : exp (logRatio c ω - c * I) = ((Real.sin ω / Real.sin (c - ω) : ℝ) : ℂ) *
      exp ((-c : ℝ) * I) := by
    rw [← exp_logRatio h0 h1 hc, ofReal_exp, ← exp_add]
    congr 1
    push_cast
    ring
  have hsub : Real.sin (c - ω) = Real.sin c * Real.cos ω - Real.cos c * Real.sin ω :=
    Real.sin_sub c ω
  rw [e]
  apply Complex.ext
  · simp only [add_re, one_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]
    field_simp
    linarith
  · simp only [add_im, one_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
    field_simp
    ring

/-- The logarithm of the third side has the angle as its imaginary part. -/
theorem im_log_one_add_exp_logRatio (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    (log (1 + exp (logRatio c ω - c * I))).im = -ω := by
  obtain ⟨hs, hs'⟩ := sin_pos_of_mem h0 h1 hc
  rw [one_add_exp_logRatio h0 h1 hc, log_im,
    arg_real_mul _ (div_pos (Real.sin_pos_of_pos_of_lt_pi (h0.trans h1) hc) hs'),
    arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

theorem re_I_div_two_pi_mul (z : ℂ) : (I / (2 * π) * z).re = -z.im / (2 * π) := by
  rw [show I / (2 * (π : ℂ)) * z = ((1 / (2 * π) : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul, I_mul_re]
  ring

/-- The derivative of the logarithmic ratio. -/
theorem hasDerivAt_logRatio (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    HasDerivAt (logRatio c)
      (Real.cos ω / Real.sin ω + Real.cos (c - ω) / Real.sin (c - ω)) ω := by
  obtain ⟨hs, hs'⟩ := sin_pos_of_mem h0 h1 hc
  have h := ((hasDerivAt_id' ω).const_sub c).sin.log hs'.ne'
  refine (((Real.hasDerivAt_sin ω).log hs.ne').sub h).congr_deriv ?_
  ring

/-- Along a horizontal line the real part of `S` has the angle as its derivative. -/
theorem hasDerivAt_re_sinhMoment (hc : |c| < π) (r : ℝ) :
    HasDerivAt (fun r : ℝ => 2 * π * (sinhMoment 0 (r - c * I)).re)
      (-(log (1 + exp (r - c * I))).im) r := by
  have hu : |((r : ℂ) - c * I).im| < π := by simpa using hc
  have h := (((hasDerivAt_sinhMoment_zero hu).comp (r : ℂ)
    ((hasDerivAt_id' (r : ℂ)).sub_const (c * I))).real_of_complex).const_mul (2 * π)
  refine h.congr_deriv ?_
  rw [mul_one, re_I_div_two_pi_mul]
  field_simp

/-- **The leading term at the shape of an ideal tetrahedron** with angles `π - c`, `ω`, `c - ω`. -/
theorem two_pi_mul_re_sinhMoment_saddle (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) :
    2 * π * (sinhMoment 0 (logRatio c ω - c * I)).re =
      ω * logRatio c ω + lobachevsky (π - c) + lobachevsky ω + lobachevsky (c - ω) := by
  have hcpos : 0 < c := h0.trans h1
  have hcabs : |c| < π := by rwa [abs_of_pos hcpos]
  set G : ℝ → ℝ := fun x => 2 * π * (sinhMoment 0 (logRatio c x - c * I)).re -
    (x * logRatio c x + lobachevsky x + lobachevsky (c - x)) with hG
  have hd : ∀ x ∈ Set.Ioo 0 c, HasDerivAt G 0 x := fun x hx => by
    obtain ⟨hs, hs'⟩ := sin_pos_of_mem hx.1 hx.2 hc
    have hr := hasDerivAt_logRatio hx.1 hx.2 hc
    have hS := (hasDerivAt_re_sinhMoment hcabs (logRatio c x)).comp x hr
    rw [im_log_one_add_exp_logRatio hx.1 hx.2 hc] at hS
    have hl' := (Hyperbolic.hasDerivAt_lobachevsky_log hs'.ne').comp x
      ((hasDerivAt_id' x).const_sub c)
    refine (hS.sub ((((hasDerivAt_id' x).mul hr).add
      (Hyperbolic.hasDerivAt_lobachevsky_log hs.ne')).add hl')).congr_deriv ?_
    rw [Real.log_mul two_ne_zero hs.ne', Real.log_mul two_ne_zero hs'.ne', logRatio]
    ring
  have hmid : c / 2 ∈ Set.Ioo 0 c := ⟨by linarith, by linarith⟩
  have hconst : G ω = G (c / 2) := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
    ⟨h0, h1⟩ hmid
  have hr0 : logRatio c (c / 2) = 0 := by
    rw [logRatio, show c - c / 2 = c / 2 by ring, sub_self]
  have hval : 2 * π * (sinhMoment 0 ((0 : ℝ) - c * I)).re = 2 * lobachevsky ((π - c) / 2) := by
    have e : -exp ((0 : ℝ) - c * I) = exp (((π - c : ℝ) : ℂ) * I) := by
      rw [show ((π - c : ℝ) : ℂ) * I = π * I + ((0 : ℝ) - c * I) by push_cast; ring, exp_add,
        exp_pi_mul_I, neg_one_mul]
    rw [sinhMoment_zero (by simpa using hcabs), e, neg_mul, neg_re, re_I_div_two_pi_mul,
      dilog_exp_mul_I_im]
    field_simp
  have hdup := Hyperbolic.lobachevsky_two_mul ((π - c) / 2)
  have hs : lobachevsky ((π - c) / 2 + π / 2) = -lobachevsky (c / 2) := by
    rw [show (π - c) / 2 + π / 2 = -(c / 2) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg]
  rw [hs, show 2 * ((π - c) / 2) = π - c by ring] at hdup
  simp only [hG, hr0, hval, show c - c / 2 = c / 2 by ring, mul_zero, zero_add] at hconst
  linarith

/-- **The leading term bounds the volume**: on the horizontal line at height `-c` it is at least
its supporting line at every ideal tetrahedron with angles `π - c`, `ω`, `c - ω`. -/
theorem lobachevsky_add_le_re_sinhMoment (h0 : 0 < ω) (h1 : ω < c) (hc : c < π) (r : ℝ) :
    ω * r + lobachevsky (π - c) + lobachevsky ω + lobachevsky (c - ω) ≤
      2 * π * (sinhMoment 0 (r - c * I)).re := by
  have hcpos : 0 < c := h0.trans h1
  have hcabs : |c| < π := by rwa [abs_of_pos hcpos]
  obtain ⟨hs, hs'⟩ := sin_pos_of_mem h0 h1 hc
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hcpos hc
  set M : ℝ → ℝ := fun r => 2 * π * (sinhMoment 0 (r - c * I)).re - ω * r with hM
  have hd : ∀ r : ℝ, HasDerivAt M (-(log (1 + exp (r - c * I))).im - ω) r := fun r =>
    ((hasDerivAt_re_sinhMoment hcabs r).sub ((hasDerivAt_id' r).const_mul ω)).congr_deriv (by ring)
  have hsign : ∀ r : ℝ, ∃ k : ℝ, 0 < k ∧
      k * Real.sin ((log (1 + exp (r - c * I))).im + ω) =
        Real.sin ω - Real.exp r * Real.sin (c - ω) ∧
      -π < (log (1 + exp (r - c * I))).im ∧ (log (1 + exp (r - c * I))).im < 0 := fun r => by
    set z := 1 + exp ((r : ℂ) - c * I) with hz
    have hzim : z.im = -(Real.exp r * Real.sin c) := by
      simp [hz, exp_im]
    have hzre : z.re = 1 + Real.exp r * Real.cos c := by
      simp [hz, exp_re]
    have hneg : z.im < 0 := by rw [hzim]; nlinarith [Real.exp_pos r]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hneg; simp at hneg
    refine ⟨‖z‖, norm_pos_iff.2 hz0, ?_, by rw [log_im]; exact neg_pi_lt_arg z,
      by rw [log_im]; exact arg_neg_iff.2 hneg⟩
    rw [log_im, Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc, norm_mul_sin_arg,
      norm_mul_cos_arg, hzim, hzre, Real.sin_sub]
    ring
  have hle : M (logRatio c ω) ≤ M r := by
    rcases le_total r (logRatio c ω) with hr | hr
    · refine antitoneOn_of_deriv_nonpos (convex_Iic (logRatio c ω))
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hr
        Set.self_mem_Iic hr
      rw [interior_Iic] at hx
      obtain ⟨k, hk, hk', h2, h3⟩ := hsign x
      rw [(hd x).deriv]
      have hpos : 0 < Real.sin ω - Real.exp x * Real.sin (c - ω) := by
        have := (Real.exp_lt_exp.2 hx).trans_eq (exp_logRatio h0 h1 hc)
        rw [lt_div_iff₀ hs'] at this
        linarith
      rw [← hk'] at hpos
      by_contra hcon
      exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hk.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
    · refine monotoneOn_of_deriv_nonneg (convex_Ici (logRatio c ω))
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        Set.self_mem_Ici hr hr
      rw [interior_Ici] at hx
      obtain ⟨k, hk, hk', h2, h3⟩ := hsign x
      rw [(hd x).deriv]
      have hpos : Real.sin ω - Real.exp x * Real.sin (c - ω) < 0 := by
        have := (exp_logRatio h0 h1 hc).symm.trans_lt (Real.exp_lt_exp.2 hx)
        rw [div_lt_iff₀ hs'] at this
        linarith
      rw [← hk'] at hpos
      by_contra hcon
      exact hpos.not_ge (mul_nonneg hk.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  have hval := two_pi_mul_re_sinhMoment_saddle h0 h1 hc
  simp only [hM] at hle
  linarith

end RefinedNotions.AngledVolume

end
