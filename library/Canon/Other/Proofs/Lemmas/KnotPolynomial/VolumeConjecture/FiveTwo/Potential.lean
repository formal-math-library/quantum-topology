import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.QuantumDilogarithm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv

/-!
# The potential of the knot `5₂`

The function of two complex variables whose value at its saddle governs the growth of Kashaev's
invariant of `5₂`. Its real part is convex along imaginary directions and concave along real ones
on `0 < Re t < 1/2 < Re u < 1`, and on real arguments it is a combination of Lobachevsky's
function.

## Main results

* `Canon.FiveTwo.re_potential_real`
* `Canon.FiveTwo.re_potential_vert_le`
* `Canon.FiveTwo.re_potential_vert_le_chord`
* `Canon.FiveTwo.re_potential_le_of_critical`
-/

noncomputable section

open Complex Set

namespace Canon.FiveTwo

open QuantumDilog

/-- The logarithm of `1 - exp (2 π i t)`. -/
def logTerm (t : ℂ) : ℂ := log (1 - exp (2 * Real.pi * I * t))

/-- The derivative of `logTerm`. -/
def logTermDeriv (t : ℂ) : ℂ :=
  -(exp (2 * Real.pi * I * t) * (2 * Real.pi * I)) / (1 - exp (2 * Real.pi * I * t))

/-- The potential, normalised by the value of the dilogarithm at `1/2`. -/
def potential (t u : ℂ) : ℂ :=
  -2 * (dilog u - dilog (1 / 2)) - (dilog (1 - t) - dilog (1 / 2)) -
    2 * Real.pi * I * t * (u - 1)

/-- The derivative of the potential in the first variable. -/
def potentialFst (t u : ℂ) : ℂ := -logTerm (1 - t) - 2 * Real.pi * I * (u - 1)

/-- The derivative of the potential in the second variable. -/
def potentialSnd (t u : ℂ) : ℂ := 2 * logTerm u - 2 * Real.pi * I * t

/-- The real part of `logTermDeriv (x + y i)`. -/
def curvature (x y : ℝ) : ℝ :=
  Real.pi * Real.sin (2 * Real.pi * x) / (Real.cosh (2 * Real.pi * y) - Real.cos (2 * Real.pi * x))

theorem hasDerivAt_dilog {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    HasDerivAt dilog (-logTerm t) t := by
  refine (hasDerivAt_sechIntegral dilogWeight_props.1 dilogWeight_props.2 ht ht').congr_deriv ?_
  rw [logTerm, ← logIntegral_eq ht ht', sechIntegral, sechIntegral, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have := contour_ne_zero s
  simp only [dilogWeight, logWeight]
  field_simp
  ring

theorem hasDerivAt_logTerm {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    HasDerivAt logTerm (logTermDeriv t) t := by
  have h : HasDerivAt (fun u => 1 - exp (2 * Real.pi * I * u))
      (-(exp (2 * Real.pi * I * t) * (2 * Real.pi * I))) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 * Real.pi * I)).cexp).const_sub 1
  exact h.clog (one_sub_exp_mem_slitPlane t ht ht')

theorem cos_two_pi_mul_lt_one {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Real.cos (2 * Real.pi * x) < 1 := by
  have h : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [mul_assoc, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

theorem curvature_den_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) (y : ℝ) :
    0 < Real.cosh (2 * Real.pi * y) - Real.cos (2 * Real.pi * x) := by
  linarith [Real.one_le_cosh (2 * Real.pi * y), cos_two_pi_mul_lt_one hx hx']

theorem re_logTermDeriv {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    (logTermDeriv t).re = curvature t.re t.im := by
  have hd := curvature_den_pos ht ht' t.im
  have he : exp (2 * Real.pi * I * t) = (Real.exp (-(2 * Real.pi * t.im)) : ℝ) *
      ((Real.cos (2 * Real.pi * t.re) : ℝ) + (Real.sin (2 * Real.pi * t.re) : ℝ) * I) := by
    conv_lhs => rw [← re_add_im t]
    push_cast
    rw [← exp_mul_I, ← exp_add]
    congr 1
    linear_combination (2 * Real.pi * t.im : ℂ) * I_mul_I
  have hr := Real.exp_pos (-(2 * Real.pi * t.im))
  rw [curvature, logTermDeriv, he, Real.cosh_eq]
  rw [Real.cosh_eq] at hd
  have hinv : Real.exp (2 * Real.pi * t.im) = (Real.exp (-(2 * Real.pi * t.im)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv] at hd ⊢
  generalize Real.exp (-(2 * Real.pi * t.im)) = r at hd hr ⊢
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t.re)
  generalize Real.sin (2 * Real.pi * t.re) = s at hsc ⊢
  generalize Real.cos (2 * Real.pi * t.re) = c at hd hsc ⊢
  have e : normSq (1 - (r : ℂ) * ((c : ℂ) + (s : ℂ) * I)) = r * (r⁻¹ + r - 2 * c) := by
    simp [normSq_apply]
    field_simp
    linear_combination r ^ 2 * hsc
  have hd' : r⁻¹ + r - 2 * c ≠ 0 := by linarith
  rw [Complex.div_re, e]
  simp
  field_simp
  ring

theorem curvature_one_sub (x y : ℝ) : curvature (1 - x) y = -curvature x y := by
  rw [curvature, curvature, show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub, mul_neg, neg_div]

theorem curvature_neg (x y : ℝ) : curvature x (-y) = curvature x y := by
  rw [curvature, curvature, mul_neg, Real.cosh_neg]

theorem sin_two_pi_mul_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) :
    0 < Real.sin (2 * Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The curvature is positive for `0 < x < 1/2`. -/
theorem curvature_nonneg {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) (y : ℝ) : 0 ≤ curvature x y :=
  div_nonneg (mul_nonneg Real.pi_pos.le (sin_two_pi_mul_pos hx hx').le)
    (curvature_den_pos hx (by linarith) y).le

/-- The curvature is at most `1 / x`. -/
theorem curvature_le {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) (y : ℝ) : curvature x y ≤ 1 / x := by
  have hd := curvature_den_pos hx (by linarith) y
  rw [curvature, div_le_div_iff₀ hd hx, one_mul]
  have hp : Real.pi * x < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have ht := Real.le_tan (by positivity : 0 ≤ Real.pi * x) hp
  have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi * x)
    ⟨by linarith [Real.pi_pos, mul_pos Real.pi_pos hx], hp⟩
  have hs : 0 ≤ Real.sin (Real.pi * x) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  have h1 := Real.one_le_cosh (2 * Real.pi * y)
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul, Real.cos_two_mul']
  nlinarith [mul_le_mul_of_nonneg_left ht hs, Real.sin_sq_add_cos_sq (Real.pi * x)]

/-- A lower bound of the curvature on a horizontal strip. -/
theorem le_curvature {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) {y Y : ℝ} (hy : |y| ≤ Y) :
    Real.pi * Real.sin (2 * Real.pi * x) /
      (Real.cosh (2 * Real.pi * Y) - Real.cos (2 * Real.pi * x)) ≤ curvature x y := by
  refine div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (sin_two_pi_mul_pos hx hx').le)
    (curvature_den_pos hx (by linarith) y) (sub_le_sub_right (Real.cosh_le_cosh.2 ?_) _)
  rw [abs_mul, abs_mul (2 * Real.pi) Y, abs_of_nonneg ((abs_nonneg y).trans hy)]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- A function with second derivative at most `K` on `[0, 1]` lies below its quadratic majorant. -/
theorem le_add_of_deriv2_le {f f' f'' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s) (hK : ∀ s ∈ Icc (0 : ℝ) 1, f'' s ≤ K) :
    f 1 ≤ f 0 + f' 0 + K / 2 := by
  have h1 : AntitoneOn (fun s => f' s - K * s) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => f'' s - K) (convex_Icc _ _)
      (fun s hs => ((hf' s hs).continuousAt.sub (by fun_prop)).continuousWithinAt) (fun s hs => ?_)
      fun s hs => sub_nonpos.2 (hK s (interior_subset hs))
    exact ((hf' s (interior_subset hs)).sub
      (by simpa using (hasDerivAt_id s).const_mul K)).hasDerivWithinAt
  have h2 : AntitoneOn (fun s => f s - f' 0 * s - K * s ^ 2 / 2) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
        f' s - f' 0 - K * s) (convex_Icc _ _)
      (fun s hs => (((hf s hs).continuousAt.sub (by fun_prop)).sub (by
          fun_prop)).continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · refine ((((hf s (interior_subset hs)).sub ((hasDerivAt_id s).const_mul (f' 0))).sub
        ((((hasDerivAt_id s).pow 2).const_mul K).div_const 2)).congr_deriv ?_).hasDerivWithinAt
      simp
      ring
    · have := h1 (left_mem_Icc.2 zero_le_one) (interior_subset hs) (interior_subset hs).1
      simp at this
      linarith
  have := h2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp at this
  linarith

variable {p q h k : ℂ} {s : ℝ}

/-- The derivative of the real part of the potential along a line. -/
theorem hasDerivAt_re_potential (hp : 0 < (p + s * h).re) (hp' : (p + s * h).re < 1)
    (hq : 0 < (q + s * k).re) (hq' : (q + s * k).re < 1) :
    HasDerivAt (fun s : ℝ => (potential (p + s * h) (q + s * k)).re)
      (potentialFst (p + s * h) (q + s * k) * h + potentialSnd (p + s * h) (q + s * k) * k).re s :=
          by
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const k).const_add q
  have h1 : HasDerivAt (fun z : ℂ => dilog (1 - (p + z * h))) (-logTerm (1 - (p + s * h)) * -h) s :=
    (hasDerivAt_dilog (t := 1 - (p + s * h)) (by simp at hp' ⊢; linarith)
      (by simp at hp ⊢; linarith)).comp (s : ℂ) (hP.const_sub 1)
  have h2 : HasDerivAt (fun z : ℂ => dilog (q + z * k)) (-logTerm (q + s * k) * k) s :=
    (hasDerivAt_dilog hq hq').comp (s : ℂ) hQ
  have := (((h2.sub_const (dilog (1 / 2))).const_mul (-2 : ℂ)).sub
    (h1.sub_const (dilog (1 / 2)))).sub
      ((hP.const_mul (2 * Real.pi * I)).mul (hQ.sub_const 1))
  refine (this.congr_deriv ?_).real_of_complex
  simp only [potentialFst, potentialSnd]
  ring

/-- The second derivative of the real part of the potential along a line. -/
theorem hasDerivAt_re_potential_deriv (hp : 0 < (p + s * h).re) (hp' : (p + s * h).re < 1)
    (hq : 0 < (q + s * k).re) (hq' : (q + s * k).re < 1) :
    HasDerivAt (fun s : ℝ =>
        (potentialFst (p + s * h) (q + s * k) * h + potentialSnd (p + s * h) (q + s * k) * k).re)
      (logTermDeriv (1 - (p + s * h)) * h ^ 2 + 2 * logTermDeriv (q + s * k) * k ^ 2 -
        4 * Real.pi * I * (h * k)).re s := by
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const k).const_add q
  have h1 : HasDerivAt (fun z : ℂ => logTerm (1 - (p + z * h)))
      (logTermDeriv (1 - (p + s * h)) * -h) s :=
    HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm (t := 1 - (p + s * h))
      (by simp at hp' ⊢; linarith) (by simp at hp ⊢; linarith)) (hP.const_sub 1)
  have h2 : HasDerivAt (fun z : ℂ => logTerm (q + z * k)) (logTermDeriv (q + s * k) * k) s :=
    HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm hq hq') hQ
  have := ((h1.neg.sub ((hQ.sub_const 1).const_mul (2 * Real.pi * I))).mul_const h).add
    (((h2.const_mul (2 : ℂ)).sub (hP.const_mul (2 * Real.pi * I))).mul_const k)
  refine (this.congr_deriv ?_).real_of_complex
  ring

/-- The second derivative along an imaginary direction. -/
theorem re_deriv2_imag {x u y₁ y₂ : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1)
    (a b : ℝ) :
    (logTermDeriv (1 - ((x : ℂ) + a * I)) * (y₁ * I) ^ 2 +
        2 * logTermDeriv ((u : ℂ) + b * I) * (y₂ * I) ^ 2 -
        4 * Real.pi * I * ((y₁ * I) * (y₂ * I))).re =
      curvature x a * y₁ ^ 2 + 2 * curvature (1 - u) b * y₂ ^ 2 := by
  have h1 := re_logTermDeriv (t := 1 - ((x : ℂ) + a * I)) (by simp; linarith) (by simp; linarith)
  have h2 := re_logTermDeriv (t := (u : ℂ) + b * I) (by simpa using hu) (by simpa using hu')
  simp [sq] at h1 h2 ⊢
  rw [h1, h2, curvature_one_sub, curvature_neg, curvature_one_sub u b]
  ring

/-- The second derivative along a real direction. -/
theorem re_deriv2_real {p q : ℂ} (hp : 0 < p.re) (hp' : p.re < 1) (hq : 0 < q.re) (hq' : q.re < 1)
    (a b : ℝ) :
    (logTermDeriv (1 - p) * (a : ℂ) ^ 2 + 2 * logTermDeriv q * (b : ℂ) ^ 2 -
        4 * Real.pi * I * ((a : ℂ) * b)).re =
      -(curvature p.re p.im * a ^ 2 + 2 * curvature (1 - q.re) q.im * b ^ 2) := by
  have h1 := re_logTermDeriv (t := 1 - p) (by simp; linarith) (by simp; linarith)
  have h2 := re_logTermDeriv hq hq'
  simp [sq] at h1 h2 ⊢
  rw [h1, h2, curvature_one_sub, curvature_neg, curvature_one_sub q.re]
  ring

/-- For real argument the logarithm is `log (2 sin π x) + i π (x - 1/2)`. -/
theorem logTerm_real {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    logTerm x = (Real.log (2 * Real.sin (Real.pi * x)) : ℝ) + (Real.pi * (x - 1 / 2) : ℝ) * I := by
  have hs : 0 < 2 * Real.sin (Real.pi * x) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  have e : 1 - exp (2 * Real.pi * I * x) =
      exp ((Real.log (2 * Real.sin (Real.pi * x)) : ℝ) + (Real.pi * (x - 1 / 2) : ℝ) * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hs,
      show ((Real.pi * (x - 1 / 2) : ℝ) : ℂ) * I = Real.pi * x * I - Real.pi / 2 * I by
        push_cast; ring,
      exp_sub, exp_pi_div_two_mul_I,
      show 2 * (Real.pi : ℂ) * I * x = Real.pi * x * I + Real.pi * x * I by ring, exp_add]
    push_cast
    rw [sin, neg_mul, exp_neg]
    have := exp_ne_zero ((Real.pi : ℂ) * x * I)
    field_simp
  rw [logTerm, e, log_exp]
  · simp
    nlinarith [Real.pi_pos]
  · simp
    nlinarith [Real.pi_pos]

/-- On real arguments the real part of the dilogarithm is Lobachevsky's function. -/
theorem re_dilog_real {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (dilog x).re - (dilog (1 / 2)).re = lobachevsky (Real.pi * x) / Real.pi := by
  set F : ℝ → ℝ := fun y => (dilog y).re - lobachevsky (Real.pi * y) / Real.pi
  have hder : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 y := fun y hy => by
    have hs : 0 < Real.sin (Real.pi * y) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])
    have h1 := (hasDerivAt_dilog (t := (y : ℂ)) (by simpa using hy.1)
      (by simpa using hy.2)).real_of_complex
    have h2 := ((hasDerivAt_lobachevsky_of_sin_ne_zero hs.ne').comp y
      ((hasDerivAt_id y).const_mul Real.pi)).div_const Real.pi
    refine (h1.sub h2).congr_deriv ?_
    rw [logTerm_real hy.1 hy.2, abs_of_pos (by linarith : 0 < 2 * Real.sin (Real.pi * y))]
    simp
    field_simp
    ring
  have hc : F x = F (1 / 2) := by
    refine (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt) (fun y hy => ?_) ⟨hx, hx'⟩
      ⟨by norm_num, by norm_num⟩
    rw [fderivWithin_of_isOpen isOpen_Ioo hy, (hder y hy).hasFDerivAt.fderiv]
    ext
    simp
  have h0 : lobachevsky (Real.pi * (1 / 2)) = 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, lobachevsky,
      integral_log_abs_two_mul_sin_pi_div_two, neg_zero]
  simp only [F, h0, zero_div, sub_zero] at hc
  norm_num at hc
  linarith

/-- The real part of the potential at real arguments. -/
theorem re_potential_real {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1) :
    (potential x u).re =
      (lobachevsky (Real.pi * x) + 2 * lobachevsky (Real.pi * (1 - u))) / Real.pi := by
  have h1 := re_dilog_real hu hu'
  have h2 := re_dilog_real (sub_pos.2 hx') (sub_lt_self 1 hx)
  rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, lobachevsky_pi_sub] at h2
  rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, lobachevsky_pi_sub]
  push_cast at h2
  simp [potential] at h1 h2 ⊢
  linear_combination -2 * h1 - h2

/-- The derivative in imaginary directions at a real point. -/
theorem re_deriv_imag_real {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1)
    (y₁ y₂ : ℝ) :
    (potentialFst x u * (y₁ * I) + potentialSnd x u * (y₂ * I)).re =
      Real.pi * (1 / 2 - x + 2 * (u - 1)) * y₁ + 2 * Real.pi * (x - u + 1 / 2) * y₂ := by
  have h := logTerm_real (sub_pos.2 hx') (sub_lt_self 1 hx)
  push_cast at h
  simp [potentialFst, potentialSnd, h, logTerm_real hu hu']
  ring

variable {x u y₁ y₂ : ℝ}

/-- The vertical line through a real point. -/
theorem vert_re (x y s : ℝ) : ((x : ℂ) + s * ((y : ℂ) * I)) = (x : ℂ) + ((s * y : ℝ) : ℂ) * I := by
  push_cast
  ring

/-- A quadratic upper bound along imaginary directions from a real point. -/
theorem re_potential_vert_le (hx : 0 < x) (hx' : x < 1 / 2) (hu : 1 / 2 < u) (hu' : u < 1)
    (y₁ y₂ : ℝ) :
    (potential (x + y₁ * I) (u + y₂ * I)).re ≤ (potential x u).re +
      (Real.pi * (1 / 2 - x + 2 * (u - 1)) * y₁ + 2 * Real.pi * (x - u + 1 / 2) * y₂) +
      (y₁ ^ 2 / x + 2 * y₂ ^ 2 / (1 - u)) / 2 := by
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => (potential (x + s * (y₁ * I)) (u + s * (y₂ * I))).re)
    (K := y₁ ^ 2 / x + 2 * y₂ ^ 2 / (1 - u))
    (fun s _ => hasDerivAt_re_potential (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith))
    (fun s _ => hasDerivAt_re_potential_deriv (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith))
    fun s _ => ?_
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at h
    rwa [re_deriv_imag_real hx (by linarith) (by linarith) hu'] at h
  rw [vert_re x, vert_re u, re_deriv2_imag hx (by linarith) (by linarith) hu']
  refine add_le_add ?_ ?_
  · rw [div_eq_mul_inv, mul_comm (y₁ ^ 2), ← one_div]
    exact mul_le_mul_of_nonneg_right (curvature_le hx hx' _) (sq_nonneg _)
  · rw [mul_assoc, mul_div_assoc, div_eq_mul_inv, mul_comm (y₂ ^ 2), ← one_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (curvature_le (by linarith) (by linarith) _) (sq_nonneg _)) zero_le_two

/-- A quadratic lower bound along imaginary directions from a real point. -/
theorem le_re_potential_vert (hx : 0 < x) (hx' : x < 1 / 2) (hu : 1 / 2 < u) (hu' : u < 1)
    {Y k₁ k₂ : ℝ} (hy₁ : |y₁| ≤ Y) (hy₂ : |y₂| ≤ Y)
    (hk₁ : ∀ y, |y| ≤ Y → k₁ ≤ curvature x y) (hk₂ : ∀ y, |y| ≤ Y → k₂ ≤ curvature (1 - u) y) :
    (potential x u).re +
      (Real.pi * (1 / 2 - x + 2 * (u - 1)) * y₁ + 2 * Real.pi * (x - u + 1 / 2) * y₂) +
      (k₁ * y₁ ^ 2 + 2 * k₂ * y₂ ^ 2) / 2 ≤ (potential (x + y₁ * I) (u + y₂ * I)).re := by
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => -(potential (x + s * (y₁ * I)) (u + s * (y₂ * I))).re)
    (K := -(k₁ * y₁ ^ 2 + 2 * k₂ * y₂ ^ 2))
    (fun s _ => (hasDerivAt_re_potential (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)).neg)
    (fun s _ => (hasDerivAt_re_potential_deriv (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)).neg)
    fun s hs => ?_
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at h
    rw [re_deriv_imag_real hx (by linarith) (by linarith) hu'] at h
    linarith
  have hb : ∀ y, |y| ≤ Y → |s * y| ≤ Y := fun y hy => by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy
  rw [vert_re x, vert_re u, re_deriv2_imag hx (by linarith) (by linarith) hu', neg_le_neg_iff]
  have h1 := mul_le_mul_of_nonneg_right (hk₁ _ (hb _ hy₁)) (sq_nonneg y₁)
  have h2 := mul_le_mul_of_nonneg_right (hk₂ _ (hb _ hy₂)) (sq_nonneg y₂)
  linarith

/-- Along imaginary directions the real part lies below the chord from a real point. -/
theorem re_potential_vert_le_chord (hx : 0 < x) (hx' : x < 1 / 2) (hu : 1 / 2 < u) (hu' : u < 1)
    (y₁ y₂ : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (potential (x + ((s * y₁ : ℝ) : ℂ) * I) (u + ((s * y₂ : ℝ) : ℂ) * I)).re ≤
      (1 - s) * (potential x u).re + s * (potential (x + y₁ * I) (u + y₂ * I)).re := by
  set f := fun s : ℝ => (potential (x + s * (y₁ * I)) (u + s * (y₂ * I))).re with hf
  have hd := fun s : ℝ => hasDerivAt_re_potential (p := (x : ℂ)) (h := y₁ * I) (q := (u : ℂ))
    (k := y₂ * I) (s := s) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have hc : ConvexOn ℝ univ f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s _ => (hasDerivAt_re_potential_deriv (by simp; linarith) (by simp; linarith)
        (by simp; linarith) (by simp; linarith)).hasDerivWithinAt) fun s _ => ?_
    rw [vert_re x, vert_re u, re_deriv2_imag hx (by linarith) (by linarith) hu']
    have := mul_nonneg (curvature_nonneg hx hx' (s * y₁)) (sq_nonneg y₁)
    have := mul_nonneg (curvature_nonneg (x := 1 - u) (by linarith) (by linarith) (s * y₂))
      (sq_nonneg y₂)
    linarith
  have := hc.2 (mem_univ 0) (mem_univ 1) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
  simpa only [hf, vert_re x, vert_re u, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero,
    mul_zero] using this

/-- On a horizontal plane the real part has its maximum at a critical point. -/
theorem re_potential_le_of_critical {t₀ u₀ : ℂ} (h₁ : potentialFst t₀ u₀ = 0)
    (h₂ : potentialSnd t₀ u₀ = 0) {c : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (hu' : u < 1)
    (ht₀ : t₀.re ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀.re ∈ Ioo (0 : ℝ) 1)
    (hk₁ : ∀ a ∈ uIcc t₀.re x, c ≤ curvature a t₀.im)
    (hk₂ : ∀ a ∈ uIcc u₀.re u, c ≤ curvature (1 - a) u₀.im) :
    (potential (x + t₀.im * I) (u + u₀.im * I)).re ≤
      (potential t₀ u₀).re - c * ((x - t₀.re) ^ 2 + 2 * (u - u₀.re) ^ 2) / 2 := by
  set a := x - t₀.re with ha
  set b := u - u₀.re with hb
  have hmem : ∀ {z y : ℝ}, z ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      z + s * (y - z) ∈ uIcc z y ∧ 0 < z + s * (y - z) ∧ z + s * (y - z) < 1 := by
    intro z y hz hy s hs
    have hseg : z + s * (y - z) ∈ uIcc z y := by
      rcases le_total z y with h | h
      · rw [uIcc_of_le h]; constructor <;> nlinarith [hs.1, hs.2]
      · rw [uIcc_of_ge h]; constructor <;> nlinarith [hs.1, hs.2]
    have := (ordConnected_Ioo.uIcc_subset hz hy) hseg
    exact ⟨hseg, this.1, this.2⟩
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, t₀.re + s * a ∈ uIcc t₀.re x ∧ 0 < t₀.re + s * a ∧
      t₀.re + s * a < 1 := hmem ht₀ ⟨hx, hx'⟩
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, u₀.re + s * b ∈ uIcc u₀.re u ∧ 0 < u₀.re + s * b ∧
      u₀.re + s * b < 1 := hmem hu₀ ⟨hu, hu'⟩
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => (potential (t₀ + s * a) (u₀ + s * b)).re) (K := -(c * (a ^ 2 + 2 * b ^ 2)))
    (fun s hs => hasDerivAt_re_potential (by simpa using (e1 s hs).2.1)
      (by simpa using (e1 s hs).2.2) (by simpa using (e2 s hs).2.1) (by simpa using (e2 s hs).2.2))
    (fun s hs => hasDerivAt_re_potential_deriv (by simpa using (e1 s hs).2.1)
      (by simpa using (e1 s hs).2.2) (by simpa using (e2 s hs).2.1) (by simpa using (e2 s hs).2.2))
    fun s hs => ?_
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, h₁, h₂, zero_re] at h
    rw [show t₀ + (a : ℂ) = x + t₀.im * I by
        conv_lhs => rw [← re_add_im t₀]
        rw [ha]; push_cast; ring,
      show u₀ + (b : ℂ) = u + u₀.im * I by
        conv_lhs => rw [← re_add_im u₀]
        rw [hb]; push_cast; ring] at h
    linarith
  rw [re_deriv2_real (by simpa using (e1 s hs).2.1) (by simpa using (e1 s hs).2.2)
    (by simpa using (e2 s hs).2.1) (by simpa using (e2 s hs).2.2), neg_le_neg_iff]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, add_im, mul_im, zero_mul, mul_zero, sub_zero,
    add_zero]
  have := mul_le_mul_of_nonneg_right (hk₁ _ (e1 s hs).1) (sq_nonneg a)
  have := mul_le_mul_of_nonneg_right (hk₂ _ (e2 s hs).1) (sq_nonneg b)
  linarith

end Canon.FiveTwo

end
