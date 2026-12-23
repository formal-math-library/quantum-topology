/-
The turning of the tangent of a simple closed curve of the plane (Hopf's Umlaufsatz, up to
sign), and the lift of the holonomy of a simple closed curve of the hyperbolic plane.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.ContinuousLog.Annulus
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.HolonomyLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# The tangent of a simple closed curve makes one turn

Let `c` be a simple closed regular curve of the plane, of period `1`.  Hopf's theorem says that
a continuous logarithm of its velocity changes by `2 π i` or by `- 2 π i` over one period: the
tangent makes exactly one turn.  What is proved here is the parity of the number of turns: the
exponential of half the change is `-1`.  The proof is Hopf's.  Start the curve at its lowest
point.  The secants from the starting point to the later points stay in the closed upper
half-plane and turn from the velocity to its opposite, half a turn; the secants from the later
points to the end point, which is the starting point again, stay in the closed lower half-plane
and turn half a turn more in the same sense.  The secants between two times `s ≤ t` form a
continuous family of non-zero vectors on a triangle, whose diagonal carries the velocity, and a
continuous logarithm on the triangle compares the turning of the velocity with the turning along
the two other sides.

In the form used: a continuous square root of the direction of the velocity changes sign around
the curve (`Teichmuller.Umlaufsatz.exists_neg_mul`).  For a simple closed regular curve of the
upper half-plane this says that the matrix obtained by following its direction is `-1` and not
`1` (`Teichmuller.IsTangentLift.eq_neg_one`).

## Main results

* `Teichmuller.Umlaufsatz.exists_log_deriv`: a logarithm of the velocity of a simple closed
  curve started at its lowest point, with the parity of its change.
* `Teichmuller.Umlaufsatz.exists_neg_mul`: a square root of the tangent changes sign around a
  simple closed curve.
* `Teichmuller.IsTangentLift.eq_neg_one`: the matrix that follows the direction of a simple
  closed regular curve of the upper half-plane is `-1`.
* `Teichmuller.IsHolonomyLift.eq_neg_one_of_simple_lift`: the canonical lift of the holonomy
  along a closed curve with a closed lift whose development is simple is `-1`.
-/

open Set unitInterval UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

namespace Umlaufsatz

/-- The mean slope of the curve `c` between the times `s` and `t`: the mean of its velocity over
the interval.  It is the slope `(c t - c s) / (t - s)` when `s ≠ t` and the velocity when
`s = t`. -/
noncomputable def meanSlope (c : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, deriv c (s + u * (t - s))

/-- The mean slope of a continuously differentiable curve is continuous in the two times. -/
theorem continuous_meanSlope {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) :
    Continuous fun p : ℝ × ℝ => meanSlope c p.1 p.2 := by
  have hd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  unfold meanSlope
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hd.comp (by fun_prop)

/-- The mean slope between a time and itself is the velocity. -/
theorem meanSlope_self (c : ℝ → ℂ) (s : ℝ) : meanSlope c s s = deriv c s := by
  simp [meanSlope]

/-- The mean slope times the length of the interval is the displacement. -/
theorem sub_mul_meanSlope {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (s t : ℝ) :
    ((t - s : ℝ) : ℂ) * meanSlope c s t = c t - c s := by
  have hd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have h1 : ((t - s : ℝ) : ℂ) * meanSlope c s t =
      (t - s) • ∫ u in (0 : ℝ)..1, deriv c ((t - s) * u + s) := by
    unfold meanSlope
    rw [Complex.real_smul]
    congr 2
    funext u
    congr 1
    ring
  rw [h1, intervalIntegral.smul_integral_comp_mul_add]
  have h2 : (t - s) * 0 + s = s := by ring
  have h3 : (t - s) * 1 + s = t := by ring
  rw [h2, h3]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hc.differentiable one_ne_zero).differentiableAt) (hd.intervalIntegrable _ _)

/-- The secant of a closed curve of period `1` between the times `s` and `t`: a combination of
the mean slopes from `s` to `t` and from `s + 1` to `t`.  For `0 < t - s < 1` it is a positive
multiple of the displacement `c t - c s`; for `t = s` it is the velocity, and for `t = s + 1` the
opposite of the velocity. -/
noncomputable def secant (c : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ((1 - (t - s) : ℝ) : ℂ) * meanSlope c s t - ((t - s : ℝ) : ℂ) * meanSlope c (s + 1) t

/-- The secant of a continuously differentiable curve is continuous in the two times. -/
theorem continuous_secant {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) :
    Continuous fun p : ℝ × ℝ => secant c p.1 p.2 := by
  have h1 := continuous_meanSlope hc
  have h2 : Continuous fun p : ℝ × ℝ => meanSlope c (p.1 + 1) p.2 :=
    h1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + 1, p.2))
  unfold secant
  fun_prop

/-- The secant between a time and itself is the velocity. -/
theorem secant_self (c : ℝ → ℂ) (s : ℝ) : secant c s s = deriv c s := by
  simp [secant, meanSlope_self]

/-- The velocity of a curve of period `1` has period `1`. -/
theorem deriv_periodic {c : ℝ → ℂ} (hper : Function.Periodic c 1) :
    Function.Periodic (deriv c) 1 := by
  intro s
  have h : (fun x => c (x + 1)) = c := funext hper
  have h2 := deriv_comp_add_const c 1 s
  rw [h] at h2
  exact h2.symm

/-- The secant of a curve of period `1` over a whole period is the opposite of the velocity. -/
theorem secant_add_one {c : ℝ → ℂ} (hper : Function.Periodic c 1) (s : ℝ) :
    secant c s (s + 1) = -deriv c s := by
  simp [secant, meanSlope_self, deriv_periodic hper s]

/-- The secant is a multiple of the displacement. -/
theorem secant_mul {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hper : Function.Periodic c 1) (s t : ℝ) :
    (((t - s) * (1 - (t - s)) : ℝ) : ℂ) * secant c s t =
      (((1 - (t - s)) ^ 2 + (t - s) ^ 2 : ℝ) : ℂ) * (c t - c s) := by
  have h1 := sub_mul_meanSlope hc s t
  have h2 := sub_mul_meanSlope hc (s + 1) t
  rw [hper s] at h2
  unfold secant
  push_cast at h1 h2 ⊢
  linear_combination ((1 - ((t : ℂ) - s)) ^ 2) * h1 + (((t : ℂ) - s) ^ 2) * h2

/-- For `0 < t - s < 1` the secant is a positive multiple of the displacement. -/
theorem exists_secant_eq {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hper : Function.Periodic c 1)
    {s t : ℝ} (h0 : 0 < t - s) (h1 : t - s < 1) :
    ∃ k : ℝ, 0 < k ∧ secant c s t = k * (c t - c s) := by
  have hd : 0 < (t - s) * (1 - (t - s)) := mul_pos h0 (sub_pos.2 h1)
  refine ⟨((1 - (t - s)) ^ 2 + (t - s) ^ 2) / ((t - s) * (1 - (t - s))), by positivity, ?_⟩
  have h := secant_mul hc hper s t
  have hd' : (((t - s) * (1 - (t - s)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hd', mul_comm]
  exact h

/-- On the triangle `0 ≤ s ≤ t ≤ 1` the secant of a simple closed regular curve does not
vanish. -/
theorem secant_ne_zero {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hreg : ∀ t, deriv c t ≠ 0)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) : secant c s t ≠ 0 := by
  rcases hst.eq_or_lt with rfl | hlt
  · rw [secant_self]
    exact hreg s
  by_cases h1 : t - s = 1
  · have e : t = s + 1 := by linarith
    rw [e, secant_add_one hper]
    exact neg_ne_zero.2 (hreg s)
  · have h01 : t - s < 1 := lt_of_le_of_ne (sub_le_iff_le_add.2 (le_add_of_le_of_nonneg ht hs)) h1
    obtain ⟨k, hk, e⟩ := exists_secant_eq hc hper (sub_pos.2 hlt) h01
    rw [e]
    refine mul_ne_zero (by exact_mod_cast hk.ne') (sub_ne_zero.2 fun hcs => ?_)
    by_cases ht1 : t = 1
    · have hs0 : 0 < s := by linarith
      have h0 : c 0 = c s := by
        rw [← hcs, ht1]
        simpa using (hper 0).symm
      have := hinj ⟨le_rfl, one_pos⟩ ⟨hs0.le, hlt.trans_le ht⟩ h0
      exact h01.not_ge (le_sub_iff_add_le.2 (add_le_of_le_of_nonpos ht1.ge this.ge))
    · have ht' : t < 1 := lt_of_le_of_ne ht ht1
      have := hinj ⟨hs.trans hlt.le, ht'⟩ ⟨hs, hlt.trans_le ht⟩ hcs
      exact hlt.not_ge this.le

/-- At a time where the imaginary part of a curve is least, the velocity is real. -/
theorem deriv_im_eq_zero_of_min {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c)
    (hmin : ∀ t, (c 0).im ≤ (c t).im) : (deriv c 0).im = 0 := by
  have hd : HasDerivAt c (deriv c 0) 0 :=
    (hc.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun t => (c t).im) (deriv c 0).im 0 := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hloc : IsLocalMin (fun t => (c t).im) 0 := Filter.Eventually.of_forall hmin
  exact hloc.hasDerivAt_eq_zero hd'

/-- If the imaginary part of a closed curve is least at the time `0`, the secants from this time
point upwards. -/
theorem secant_im_nonneg {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hper : Function.Periodic c 1)
    (hmin : ∀ t, (c 0).im ≤ (c t).im) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (secant c 0 t).im := by
  rcases h0.eq_or_lt with rfl | h0'
  · rw [secant_self, deriv_im_eq_zero_of_min hc hmin]
  rcases h1.eq_or_lt with rfl | h1'
  · have := secant_add_one hper 0
    rw [zero_add] at this
    rw [this, Complex.neg_im, deriv_im_eq_zero_of_min hc hmin, neg_zero]
  · obtain ⟨k, hk, e⟩ := exists_secant_eq hc hper (s := 0) (t := t) (sub_pos.2 h0')
      (sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg h1' (by norm_num)))
    rw [e, Complex.im_ofReal_mul, Complex.sub_im]
    exact mul_nonneg hk.le (sub_nonneg.2 (hmin t))

/-- If the imaginary part of a closed curve is least at the time `0`, the secants to the time
`1` point downwards. -/
theorem secant_im_nonpos {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hper : Function.Periodic c 1)
    (hmin : ∀ t, (c 0).im ≤ (c t).im) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (secant c s 1).im ≤ 0 := by
  have hc1 : c 1 = c 0 := by simpa using hper 0
  have hd1 : deriv c 1 = deriv c 0 := by simpa using deriv_periodic hper 0
  rcases h1.eq_or_lt with rfl | h1'
  · rw [secant_self, hd1, deriv_im_eq_zero_of_min hc hmin]
  rcases h0.eq_or_lt with rfl | h0'
  · have := secant_add_one hper 0
    rw [zero_add] at this
    rw [this, Complex.neg_im, deriv_im_eq_zero_of_min hc hmin, neg_zero]
  · obtain ⟨k, hk, e⟩ := exists_secant_eq hc hper (s := s) (t := 1) (sub_pos.2 h1')
      (sub_lt_self _ h0')
    rw [e, Complex.im_ofReal_mul, Complex.sub_im, hc1]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.2 (hmin s))

/-- **The turning of the tangent of a simple closed curve**, for a curve whose lowest point is
its starting point: the velocity has a continuous logarithm along the curve such that the
exponential of half the difference of its values at the two ends is `-1`.  So the tangent makes
an odd number of turns.  This is Hopf's argument: the secants of the curve from its lowest point
turn by a half turn, and so do the secants to it. -/
theorem exists_log_deriv {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hreg : ∀ t, deriv c t ≠ 0)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1))
    (hmin : ∀ t, (c 0).im ≤ (c t).im) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ t) = deriv c t) ∧
      Complex.exp ((ℓ 1 - ℓ 0) / 2) = -1 := by
  have hmm : Continuous fun p : I × I => (min (p.1 : ℝ) p.2, max (p.1 : ℝ) p.2) := by fun_prop
  have hS : Continuous fun p : I × I => secant c (min (p.1 : ℝ) p.2) (max (p.1 : ℝ) p.2) :=
    (continuous_secant hc).comp hmm
  have hi0 : Continuous fun b : I => ((0 : ℝ), (b : ℝ)) := by fun_prop
  have hi1 : Continuous fun s : I => ((s : ℝ), (1 : ℝ)) := by fun_prop
  have hS0 : ∀ p : I × I, secant c (min (p.1 : ℝ) p.2) (max (p.1 : ℝ) p.2) ≠ 0 := fun p =>
    secant_ne_zero hc hreg hper hinj (le_min p.1.2.1 p.2.2.1) min_le_max (max_le p.1.2.2 p.2.2.2)
  let G : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨_, hS0 p⟩, hS.subtype_mk _⟩
  have hne0 : ∀ b : I, secant c 0 b ≠ 0 := fun b =>
    secant_ne_zero hc hreg hper hinj le_rfl b.2.1 b.2.2
  have hne1 : ∀ b : I, secant c b 1 ≠ 0 := fun b =>
    secant_ne_zero hc hreg hper hinj b.2.1 b.2.2 le_rfl
  have hf : Continuous fun b : I => Complex.log (secant c 0 b) := by
    exact ContinuousLog.continuousOn_log_upper.comp_continuous ((continuous_secant hc).comp hi0)
      fun b => ⟨secant_im_nonneg hc hper hmin b.2.1 b.2.2, hne0 b⟩
  let f : C(I, ℂ) := ⟨_, hf⟩
  have H0 : ∀ b : I, G (0, b) = (⟨_, Complex.exp_ne_zero (f b)⟩ : {z : ℂ // z ≠ 0}) := by
    intro b
    apply Subtype.ext
    show secant c (min ((0 : I) : ℝ) b) (max ((0 : I) : ℝ) b) =
      Complex.exp (Complex.log (secant c 0 b))
    rw [Complex.exp_log (hne0 b)]
    simp [b.2.1]
  set Λ := Complex.isCoveringMap_exp.liftHomotopy G f H0 with hΛdef
  have hΛ : ∀ p : I × I, Complex.exp (Λ p) =
      secant c (min (p.1 : ℝ) p.2) (max (p.1 : ℝ) p.2) := by
    intro p
    have := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts G f H0) p
    exact congrArg Subtype.val this
  have hΛ0 : ∀ b : I, Λ (0, b) = Complex.log (secant c 0 b) := fun b =>
    Complex.isCoveringMap_exp.liftHomotopy_zero G f H0 b
  -- the velocity at the lowest point
  set a := deriv c 0 with ha
  have ha0 : a ≠ 0 := hreg 0
  have h00 : secant c 0 0 = a := secant_self c 0
  have h01 : secant c 0 1 = -a := by
    have := secant_add_one hper 0
    rwa [zero_add] at this
  have h11 : secant c 1 1 = a := by
    rw [secant_self]
    simpa using deriv_periodic hper 0
  -- the side `b = 1`
  have hd : Continuous fun s : I => Λ (s, 1) - Complex.log (-secant c s 1) := by
    refine (Λ.continuous.comp (by fun_prop)).sub ?_
    refine ContinuousLog.continuousOn_log_upper.comp_continuous
      ((continuous_secant hc).comp hi1).neg fun s => ⟨?_, neg_ne_zero.2 (hne1 s)⟩
    rw [Complex.neg_im]
    exact neg_nonneg.2 (secant_im_nonpos hc hper hmin s.2.1 s.2.2)
  have hconst := Complex.eq_of_forall_exp_eq_exp hd
    (continuous_const (y := Λ (0, 1) - Complex.log (-secant c 0 1)))
    (fun s => by
      have e : ∀ s : I, Complex.exp (Λ (s, 1) - Complex.log (-secant c s 1)) = -1 := by
        intro s
        rw [Complex.exp_sub, hΛ, Complex.exp_log (neg_ne_zero.2 (hne1 s))]
        have : min ((s, (1 : I)).1 : ℝ) (s, (1 : I)).2 = s := min_eq_left s.2.2
        have h2 : max ((s, (1 : I)).1 : ℝ) (s, (1 : I)).2 = 1 := max_eq_right s.2.2
        rw [this, h2, div_neg, div_self (hne1 s)]
      exact (e s).trans (e 0).symm) (x₀ := 0) rfl
  have h1 : Λ (1, 1) - Complex.log (-secant c 1 1) = Λ (0, 1) - Complex.log (-secant c 0 1) :=
    congrFun hconst 1
  have hΛ11 : Λ (1, 1) = 2 * Complex.log (-a) - Complex.log a := by
    have e1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h11, h01, neg_neg, hΛ0, e1, h01] at h1
    linear_combination h1
  refine ⟨fun t => Λ (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one t),
    Λ.continuous.comp (by fun_prop), fun t ht => ?_, ?_⟩
  · rw [hΛ, projIcc_of_mem zero_le_one ht]
    simp [secant_self]
  · have p1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    have p0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    simp only [p1, p0]
    rw [hΛ11, hΛ0]
    have e0 : ((0 : I) : ℝ) = 0 := rfl
    rw [e0, h00]
    have : (2 * Complex.log (-a) - Complex.log a - Complex.log a) / 2 =
        Complex.log (-a) - Complex.log a := by ring
    rw [this, Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log (neg_ne_zero.2 ha0),
      neg_div, div_self ha0]

/-- A complex number whose square is a positive real number is real and not zero. -/
theorem im_eq_zero_of_sq_eq {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : z ^ 2 = ρ) :
    z.im = 0 ∧ z.re ≠ 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [sq, Complex.mul_re, Complex.ofReal_re] at hre
  rw [sq, Complex.mul_im, Complex.ofReal_im] at him
  have h2 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h0 | h0
  · rw [h0] at hre
    nlinarith [sq_nonneg z.im]
  · refine ⟨h0, fun h1 => ?_⟩
    rw [h0, h1] at hre
    exact hρ.not_ge (hre.symm.trans_le (by norm_num))

/-- **A square root of the tangent changes sign around a simple closed curve**, for a curve
whose lowest point is its starting point.  If `V` is continuous and `V t ^ 2` times the velocity
at time `t` keeps a constant direction, then `V 1` is a negative multiple of `V 0`. -/
theorem exists_neg_mul_of_min {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hreg : ∀ t, deriv c t ≠ 0)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1))
    (hmin : ∀ t, (c 0).im ≤ (c t).im) {V : ℝ → ℂ} (hV : ContinuousOn V (Icc 0 1)) {κ₀ : ℂ}
    (hκ : κ₀ ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ V t ^ 2 * deriv c t = μ * κ₀) :
    ∃ r : ℝ, r < 0 ∧ V 1 = r * V 0 := by
  obtain ⟨ℓ, hℓ, hexp, hhalf⟩ := exists_log_deriv hc hreg hper hinj hmin
  have hYsq : ∀ t ∈ Icc (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧
      (V t * Complex.exp (ℓ t / 2)) ^ 2 = μ * κ₀ := by
    intro t ht
    obtain ⟨μ, hμ, e⟩ := h t ht
    refine ⟨μ, hμ, ?_⟩
    have e2 : Complex.exp (ℓ t / 2) ^ 2 = Complex.exp (ℓ t) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, e2, hexp t ht, e]
  obtain ⟨μ0, hμ0, e0⟩ := hYsq 0 (left_mem_Icc.2 zero_le_one)
  have hY0 : V 0 * Complex.exp (ℓ 0 / 2) ≠ 0 := by
    intro h0
    rw [h0] at e0
    have : (μ0 : ℂ) * κ₀ ≠ 0 := mul_ne_zero (by exact_mod_cast hμ0.ne') hκ
    exact this (by rw [← e0]; simp)
  have hq : ∀ t ∈ Icc (0 : ℝ) 1,
      (V t * Complex.exp (ℓ t / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).im = 0 ∧
      (V t * Complex.exp (ℓ t / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).re ≠ 0 := by
    intro t ht
    obtain ⟨μ, hμ, e⟩ := hYsq t ht
    apply im_eq_zero_of_sq_eq (div_pos hμ hμ0)
    have hμ0' : (μ0 : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    rw [div_pow, e, e0, Complex.ofReal_div, mul_div_mul_right _ _ hκ]
  have hqc : ContinuousOn
      (fun t => (V t * Complex.exp (ℓ t / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn
      ((hV.mul (Complex.continuous_exp.comp (hℓ.div_const 2)).continuousOn).div_const _)
  have hpos : 0 < (V 1 * Complex.exp (ℓ 1 / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).re := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hqc ⟨hneg, by
      show 0 ≤ (V 0 * Complex.exp (ℓ 0 / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).re
      rw [div_self hY0]
      simp⟩
    exact (hq t ht).2 e
  obtain ⟨q, hq0, hY1⟩ : ∃ q : ℝ, 0 < q ∧
      V 1 * Complex.exp (ℓ 1 / 2) = (q : ℂ) * (V 0 * Complex.exp (ℓ 0 / 2)) := by
    refine ⟨_, hpos, ?_⟩
    have hq1 : V 1 * Complex.exp (ℓ 1 / 2) / (V 0 * Complex.exp (ℓ 0 / 2)) =
        ((V 1 * Complex.exp (ℓ 1 / 2) / (V 0 * Complex.exp (ℓ 0 / 2))).re : ℂ) :=
      Complex.ext rfl (by simp [(hq 1 (right_mem_Icc.2 zero_le_one)).1])
    rw [← hq1, div_mul_cancel₀ _ hY0]
  have he : Complex.exp (ℓ 1 / 2) = -Complex.exp (ℓ 0 / 2) := by
    have : ℓ 1 / 2 = (ℓ 1 - ℓ 0) / 2 + ℓ 0 / 2 := by ring
    rw [this, Complex.exp_add, hhalf]
    ring
  rw [he] at hY1
  refine ⟨-q, neg_lt_zero.2 hq0, ?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero (ℓ 0 / 2))
  push_cast
  linear_combination -hY1

/-- Two times with the same point of a simple closed curve of period `1` differ by an
integer. -/
theorem exists_int_of_eq {c : ℝ → ℂ} (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1))
    {x y : ℝ} (h : c x = c y) : ∃ k : ℤ, y - x = k := by
  have hf : ∀ x : ℝ, c (Int.fract x) = c x := fun x => by
    have := hper.sub_int_mul_eq (x := x) ⌊x⌋
    rwa [mul_one] at this
  have := hinj ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    (by rw [hf, hf, h])
  refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
  have e1 := Int.fract_add_floor x
  have e2 := Int.fract_add_floor y
  push_cast
  linarith

/-- **A square root of the tangent changes sign around a simple closed curve.**  Let `c` be a
simple closed regular curve of the plane, of period `1`.  If `V` is continuous on `[0, 1]` and
`V t ^ 2` times the velocity at time `t` keeps a constant direction, then `V 1` is a negative
multiple of `V 0`: the tangent of the curve makes one full turn, so its square root makes half a
turn. -/
theorem exists_neg_mul {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hreg : ∀ t, deriv c t ≠ 0)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1)) {V : ℝ → ℂ}
    (hV : ContinuousOn V (Icc 0 1)) {κ₀ : ℂ} (hκ : κ₀ ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ V t ^ 2 * deriv c t = μ * κ₀) :
    ∃ r : ℝ, r < 0 ∧ V 1 = r * V 0 := by
  have hVne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0 := by
    intro t ht h0
    obtain ⟨μ, hμ, e⟩ := h t ht
    have : (μ : ℂ) * κ₀ ≠ 0 := mul_ne_zero (by exact_mod_cast hμ.ne') hκ
    exact this (by rw [← e, h0]; simp)
  obtain ⟨μ0, hμ0, e0⟩ := h 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨μ1, hμ1, e1⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  have hd1 : deriv c 1 = deriv c 0 := by simpa using deriv_periodic hper 0
  rw [hd1] at e1
  have hV0 : V 0 ≠ 0 := hVne 0 (left_mem_Icc.2 zero_le_one)
  have hsq : (V 1 / V 0) ^ 2 = ((μ1 / μ0 : ℝ) : ℂ) := by
    have hμ0' : (μ0 : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    rw [div_pow, Complex.ofReal_div, div_eq_div_iff (pow_ne_zero 2 hV0) hμ0']
    apply mul_left_cancel₀ (hreg 0)
    linear_combination (μ0 : ℂ) * e1 - (μ1 : ℂ) * e0
  obtain ⟨him, hre⟩ := im_eq_zero_of_sq_eq (div_pos hμ1 hμ0) hsq
  have hr₀ : V 1 = ((V 1 / V 0).re : ℂ) * V 0 := by
    have : V 1 / V 0 = ((V 1 / V 0).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [← this, div_mul_cancel₀ _ hV0]
  -- the lowest point of the curve
  obtain ⟨t₁, -, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (Complex.continuous_im.comp hc.continuous).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ : ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t, (c t₀).im ≤ (c t).im := by
    obtain ⟨t₀, ht₀, e⟩ := hper.exists_mem_Ico₀ one_pos t₁
    refine ⟨t₀, ht₀, fun t => ?_⟩
    obtain ⟨u, hu, eu⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [← e, eu]
    exact isMinOn_iff.1 hmin₁ u ⟨hu.1, hu.2.le⟩
  -- the curve and the function, started at the lowest point
  have hcm : ContDiff ℝ 1 fun t => c (t + t₀) := hc.comp (contDiff_id.add contDiff_const)
  have hdm : ∀ t, deriv (fun t => c (t + t₀)) t = deriv c (t + t₀) := fun t =>
    deriv_comp_add_const c t₀ t
  have hperm : Function.Periodic (fun t => c (t + t₀)) 1 := fun t => by
    show c (t + 1 + t₀) = c (t + t₀)
    rw [add_right_comm]
    exact hper _
  have hinjm : InjOn (fun t => c (t + t₀)) (Ico 0 1) := by
    intro s hs t ht est
    obtain ⟨k, hk⟩ := exists_int_of_eq hper hinj est
    have hk' : (k : ℝ) = t - s := by linarith
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := by
        rw [hk', abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hk0] at hk'
    simp only [Int.cast_zero] at hk'
    linarith
  have hminm : ∀ t, (c (0 + t₀)).im ≤ (c (t + t₀)).im := fun t => by
    rw [zero_add]
    exact hmin _
  have hVm : ContinuousOn
      (fun t => if t < 1 - t₀ then V (t + t₀) else ((V 1 / V 0).re : ℂ) * V (t + t₀ - 1))
      (Icc 0 1) := by
    have hset : {a : ℝ | ¬ a < 1 - t₀} = Ici (1 - t₀) := by
      ext a
      simp
    apply ContinuousOn.if
    · intro t ht
      have ht' : t = 1 - t₀ := by
        have := ht.2
        rw [show {a : ℝ | a < 1 - t₀} = Iio (1 - t₀) from rfl, frontier_Iio] at this
        exact this
      rw [ht']
      have e1 : 1 - t₀ + t₀ = 1 := by ring
      rw [e1, sub_self]
      exact hr₀
    · rw [show {a : ℝ | a < 1 - t₀} = Iio (1 - t₀) from rfl, closure_Iio]
      exact hV.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1.1, ht₀.1], by have := ht.2; simp only [mem_Iic] at this; linarith⟩
    · rw [hset, closure_Ici]
      exact continuousOn_const.mul (hV.comp (by fun_prop) fun t ht =>
        ⟨by have := ht.2; simp only [mem_Ici] at this; linarith, by linarith [ht.1.2, ht₀.2]⟩)
  have hcond : ∀ t ∈ Icc (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧
      (if t < 1 - t₀ then V (t + t₀) else ((V 1 / V 0).re : ℂ) * V (t + t₀ - 1)) ^ 2 *
        deriv (fun t => c (t + t₀)) t = μ * κ₀ := by
    intro t ht
    rw [hdm]
    by_cases hlt : t < 1 - t₀
    · rw [if_pos hlt]
      exact h (t + t₀) ⟨by linarith [ht.1, ht₀.1], by linarith⟩
    · rw [if_neg hlt]
      obtain ⟨μ, hμ, eμ⟩ := h (t + t₀ - 1) ⟨by linarith, by linarith [ht.2, ht₀.2]⟩
      have hd : deriv c (t + t₀) = deriv c (t + t₀ - 1) := by
        have := deriv_periodic hper (t + t₀ - 1)
        rwa [sub_add_cancel] at this
      refine ⟨(V 1 / V 0).re ^ 2 * μ, by positivity, ?_⟩
      rw [hd, mul_pow, mul_assoc, eμ]
      push_cast
      ring
  obtain ⟨r, hr, er⟩ := exists_neg_mul_of_min hcm (fun t => by rw [hdm]; exact hreg _) hperm hinjm
    hminm hVm hκ hcond
  rw [if_neg (by linarith [ht₀.1]), if_pos (by linarith [ht₀.2]), zero_add] at er
  have e1 : (1 : ℝ) + t₀ - 1 = t₀ := by ring
  rw [e1] at er
  have hrr : (((V 1 / V 0).re : ℝ) : ℂ) = (r : ℂ) :=
    mul_right_cancel₀ (hVne t₀ ⟨ht₀.1, ht₀.2.le⟩) er
  exact ⟨(V 1 / V 0).re, by rw [Complex.ofReal_inj.1 hrr]; exact hr, hr₀⟩


end Umlaufsatz

/-- **The matrix of a simple closed curve is `-1`.**  Following the direction of a simple closed
regular curve of the upper half-plane, from time `0` to time `1`, ends at the matrix `-1`: the
transformation is the identity, and its lift is `-1` because the tangent of the curve makes one
full turn. -/
theorem IsTangentLift.eq_neg_one {c : ℝ → ℍ} {M : SL(2, ℝ)}
    (hc : ContDiff ℝ 1 fun t => (c t : ℂ)) (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1)) (h : IsTangentLift c M) :
    M = -1 := by
  have hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0 := (hc.differentiable one_ne_zero) 0
  obtain ⟨g, hg, hg0, hg1, H⟩ := h
  simp only [deriv_sl2_smul_eq_iff _ c hd] at H
  have hperC : Function.Periodic (fun t => (c t : ℂ)) 1 := fun t => by
    show ((c (t + 1) : ℍ) : ℂ) = c t
    rw [hper t]
  have hinjC : InjOn (fun t => (c t : ℂ)) (Ico 0 1) := fun s hs t ht e =>
    hinj hs ht (UpperHalfPlane.ext e)
  have hmat : Continuous fun t => (g t : Matrix (Fin 2) (Fin 2) ℝ) := continuous_subtype_val.comp hg
  have hVc : Continuous fun t : ℝ => ((g t 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((g t 1 1 : ℝ) : ℂ) :=
    ((Complex.continuous_ofReal.comp (hmat.matrix_elem 1 0)).mul continuous_const).add
      (Complex.continuous_ofReal.comp (hmat.matrix_elem 1 1))
  have hcond : ∀ t ∈ Icc (0 : ℝ) 1, ∃ μ : ℝ, 0 < μ ∧
      (((g t 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((g t 1 1 : ℝ) : ℂ)) ^ 2 *
        deriv (fun s => (c s : ℂ)) t = μ * deriv (fun s => (c s : ℂ)) 0 := by
    intro t ht
    obtain ⟨-, μ, hμ, e⟩ := H t ht
    have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    refine ⟨1 / μ, by positivity, ?_⟩
    rw [e]
    push_cast
    field_simp
  obtain ⟨r, hr, er⟩ :=
    Umlaufsatz.exists_neg_mul hc hreg hperC hinjC hVc.continuousOn (hreg 0) hcond
  rw [hg0, hg1] at er
  have hone : (((1 : SL(2, ℝ)) 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + (((1 : SL(2, ℝ)) 1 1 : ℝ) : ℂ) = 1 := by
    simp
  rw [hone, mul_one] at er
  have him := congrArg Complex.im er
  have hre := congrArg Complex.re er
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.add_re, Complex.mul_re, sub_zero, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at him hre
  have hM10 : M 1 0 = 0 := by
    rcases mul_eq_zero.1 him with h0 | h0
    · exact h0
    · exact absurd h0 (c 0).im_pos.ne'
  have hM11 : M 1 1 = r := by
    rw [hM10, zero_mul, zero_add] at hre
    exact hre
  obtain ⟨hz, μ, hμ, hv⟩ := H 1 (right_mem_Icc.2 zero_le_one)
  rw [hg1] at hz hv
  have hper1 : c 1 = c 0 := by simpa using hper 0
  have hd1 : deriv (fun s => (c s : ℂ)) 1 = deriv (fun s => (c s : ℂ)) 0 := by
    simpa using Umlaufsatz.deriv_periodic hperC 0
  rw [hd1] at hv
  have key : (μ : ℂ) * ((M 1 0 : ℝ) * (c 0 : ℂ) + (M 1 1 : ℝ)) ^ 2 = 1 := by
    have h3 : (1 : ℂ) * deriv (fun s => (c s : ℂ)) 0 =
        (μ * ((M 1 0 : ℝ) * (c 0 : ℂ) + (M 1 1 : ℝ)) ^ 2) * deriv (fun s => (c s : ℂ)) 0 := by
      rw [one_mul]
      exact hv
    exact (mul_right_cancel₀ (hreg 0) h3).symm
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  rcases sl2_eq_one_or_neg_one_of_fix M (c 0) (by rw [hz, hper1]) (1 / μ) (by positivity) (by
    push_cast
    field_simp
    linear_combination key) with h1 | h1
  · rw [h1] at hM11
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hM11
    linarith
  · exact h1

/-- **The holonomy along a curve that bounds a disc.**  Let a closed curve of a surface with a
hyperbolic structure have a closed lift to the covering space whose development is a simple
closed curve of the hyperbolic plane, as a small circle bounding an embedded disc has.  Then
the canonical lift of the holonomy along the curve is `-1`: another lift of the curve is the
image of this one under a covering transformation, and its development is the image of a
simple closed curve under a Möbius transformation. -/
theorem IsHolonomyLift.eq_neg_one_of_simple_lift {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {π : X → S} {dev : X → ℍ} {γ : ℝ → S} {M : SL(2, ℝ)}
    (hM : IsHolonomyLift π dev γ M) {κ : ℝ → X} (hκ : Continuous κ) (hπ : ∀ t, π (κ t) = γ t)
    (hper : Function.Periodic κ 1) (hinj : InjOn (fun t => dev (κ t)) (Ico 0 1)) : M = -1 := by
  obtain ⟨hdev, -, κ', hκ', hπ', hsm, hreg, hT⟩ := hM
  obtain ⟨φ, g, hφ0, hφπ, hφdev⟩ := hdev.2.2.2 (κ 0) (κ' 0) (by rw [hπ 0, hπ' 0])
  have hlift : (fun t => φ (κ t)) = κ' :=
    hdev.1.eq_of_comp_eq (φ.continuous.comp hκ) hκ' (funext fun t => by simp [hφπ, hπ, hπ']) 0
      hφ0
  have e : ∀ t, dev (κ' t) = g • dev (κ t) := fun t => by rw [← hlift, hφdev]
  refine IsTangentLift.eq_neg_one hsm hreg (fun t => ?_) ?_ hT
  · show dev (κ' (t + 1)) = dev (κ' t)
    rw [e, e, hper t]
  · intro s hs t ht est
    have est' : dev (κ' s) = dev (κ' t) := est
    rw [e, e] at est'
    exact hinj hs ht (MulAction.injective g est')

end Teichmuller
