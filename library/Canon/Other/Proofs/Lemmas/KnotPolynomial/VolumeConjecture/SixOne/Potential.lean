import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Potential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The potential of the knot `6₁`

The function of two complex variables `x` (standing for `n / N`) and `y` (standing for `k / N`)
whose value at its saddle governs the growth of the double sum of `6₁`, with the derivatives of its
real part along lines. The imaginary part of `log (1 - exp (2π i t))` lies between explicit linear
functions of `Re t`, which bounds the growth of the potential along imaginary directions.

## Main results

* `Canon.SixOne.re_potential_real`
* `Canon.SixOne.re_potentialFst`, `Canon.SixOne.re_potentialSnd`
* `Canon.SixOne.hasDerivAt_re_potential`, `Canon.SixOne.hasDerivAt_re_potential_deriv`
-/

noncomputable section

open Complex Set

namespace Canon.SixOne

open QuantumDilog
open FiveTwo (logTerm logTermDeriv curvature hasDerivAt_dilog hasDerivAt_logTerm re_logTermDeriv
  re_dilog_real logTerm_real curvature_one_sub curvature_neg cos_two_pi_mul_lt_one)

/-- The domain of the potential: the triangle `0 < Re y < Re x < 1`. -/
def domain : Set (ℂ × ℂ) := {p | 0 < p.2.re ∧ p.2.re < p.1.re ∧ p.1.re < 1}

/-- The potential, normalised by the value of the dilogarithm at `1/2`. -/
def potential (x y : ℂ) : ℂ :=
  -2 * (dilog x - dilog (1 / 2)) + (dilog (1 - x) - dilog (1 / 2)) + (dilog y - dilog (1 / 2)) +
    (dilog (x - y) - dilog (1 / 2)) - 2 * Real.pi * I * y * (x - 1)

/-- The derivative of the potential in the first variable. -/
def potentialFst (x y : ℂ) : ℂ :=
  2 * logTerm x + logTerm (1 - x) - logTerm (x - y) - 2 * Real.pi * I * y

/-- The derivative of the potential in the second variable. -/
def potentialSnd (x y : ℂ) : ℂ := -logTerm y + logTerm (x - y) - 2 * Real.pi * I * (x - 1)

/-- The quadratic form of minus the real Hessian at `(x + η i, y + ζ i)`. -/
def formQ (x y η ζ a b : ℝ) : ℝ :=
  -3 * curvature x η * a ^ 2 + curvature y ζ * b ^ 2 + curvature (x - y) (η - ζ) * (a - b) ^ 2

/-- Points of the domain and their differences have real parts strictly between `0` and `1`. -/
theorem domain.re_mem {p : ℂ × ℂ} (hp : p ∈ domain) :
    (0 < p.1.re ∧ p.1.re < 1) ∧ (0 < (1 - p.1).re ∧ (1 - p.1).re < 1) ∧
      (0 < p.2.re ∧ p.2.re < 1) ∧ 0 < (p.1 - p.2).re ∧ (p.1 - p.2).re < 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [sub_re, one_re]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The point of real part `(x, y)` and imaginary part `(η, ζ)` is in the domain. -/
theorem vert_mem_domain {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ : ℝ) :
    ((x : ℂ) + η * I, (y : ℂ) + ζ * I) ∈ domain := by
  simpa [domain] using ⟨hy, hyx, hx⟩

variable {x y η ζ : ℝ}

/-- The real part of the potential at real arguments. -/
theorem re_potential_real (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    (potential x y).re = (-3 * lobachevsky (Real.pi * x) + lobachevsky (Real.pi * y) +
      lobachevsky (Real.pi * (x - y))) / Real.pi := by
  have h1 := re_dilog_real (hy.trans hyx) hx
  have h2 := re_dilog_real (sub_pos.2 hx) (sub_lt_self 1 (hy.trans hyx))
  have h3 := re_dilog_real hy (hyx.trans hx)
  have h4 := re_dilog_real (sub_pos.2 hyx) (show x - y < 1 by linarith)
  rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, lobachevsky_pi_sub] at h2
  push_cast at h2 h4
  simp [potential] at h1 h2 h3 h4 ⊢
  linear_combination -2 * h1 + h2 + h3 + h4

/-- The real part of `log (1 - exp (2π i (a + b i)))`. -/
theorem re_logTerm {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    (logTerm (a + b * I)).re =
      Real.log (2 * (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) / 2 -
        Real.pi * b := by
  have hd := FiveTwo.curvature_den_pos ha ha' b
  have he : exp (2 * Real.pi * I * (a + b * I)) = (Real.exp (-(2 * Real.pi * b)) : ℝ) *
      ((Real.cos (2 * Real.pi * a) : ℝ) + (Real.sin (2 * Real.pi * a) : ℝ) * I) := by
    push_cast
    rw [← exp_mul_I, ← exp_add]
    congr 1
    linear_combination (2 * Real.pi * b : ℂ) * I_mul_I
  have hsq : normSq (1 - exp (2 * Real.pi * I * (a + b * I))) = Real.exp (-(2 * Real.pi * b)) *
      (2 * (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
    rw [he, Real.cosh_eq, show Real.exp (2 * Real.pi * b) = (Real.exp (-(2 * Real.pi * b)))⁻¹ by
      rw [Real.exp_neg, inv_inv]]
    have := Real.exp_ne_zero (-(2 * Real.pi * b))
    generalize Real.exp (-(2 * Real.pi * b)) = r at this ⊢
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
    generalize Real.sin (2 * Real.pi * a) = s at hsc ⊢
    generalize Real.cos (2 * Real.pi * a) = c at hsc ⊢
    simp [normSq_apply]
    field_simp
    linear_combination r ^ 2 * hsc
  rw [logTerm, log_re, norm_def, Real.log_sqrt (normSq_nonneg _), hsq,
    Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp]
  ring

/-- The argument of `1 - exp (2π i (a + b i))`. -/
def argTerm (a b : ℝ) : ℝ := (logTerm (a + b * I)).im

/-- The argument grows in `b` at the rate of the curvature. -/
theorem hasDerivAt_argTerm {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    HasDerivAt (argTerm a) (curvature a b) b := by
  have hP : HasDerivAt (fun z : ℂ => (a : ℂ) + z * I) I b := by
    simpa using ((hasDerivAt_id (b : ℂ)).mul_const I).const_add (a : ℂ)
  have h := (HasDerivAt.comp (h₂ := logTerm) (b : ℂ) (hasDerivAt_logTerm (t := (a : ℂ) + b * I)
    (by simpa using ha) (by simpa using ha')) hP).comp_ofReal
  refine (imCLM.hasFDerivAt.comp_hasDerivAt b h).congr_deriv ?_
  simp [re_logTermDeriv (t := (a : ℂ) + b * I) (by simpa using ha) (by simpa using ha')]

/-- At real argument the argument is linear. -/
theorem argTerm_zero {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    argTerm a 0 = Real.pi * (a - 1 / 2) := by
  simp [argTerm, logTerm_real ha ha']

/-- The reflection of the argument. -/
theorem argTerm_one_sub {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    argTerm (1 - a) (-b) = argTerm a b - 2 * Real.pi * (a - 1 / 2) := by
  have hd : ∀ t, HasDerivAt (fun t => argTerm (1 - a) (-t) - argTerm a t) 0 t := fun t => by
    refine (((hasDerivAt_argTerm (sub_pos.2 ha') (sub_lt_self 1 ha) (-t)).comp t
      (hasDerivAt_neg t)).sub (hasDerivAt_argTerm ha ha' t)).congr_deriv ?_
    rw [curvature_one_sub, curvature_neg]
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) b 0
  simp only [neg_zero, argTerm_zero ha ha', argTerm_zero (sub_pos.2 ha') (sub_lt_self 1 ha)] at h
  linarith

/-- Above the real axis the argument lies between `0` and its real value. -/
theorem argTerm_mem_of_nonneg {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) :
    Real.pi * min 0 (a - 1 / 2) ≤ argTerm a b ∧ argTerm a b ≤ Real.pi * max 0 (a - 1 / 2) := by
  have hd := hasDerivAt_argTerm ha ha'
  have h0 := argTerm_zero ha ha'
  have hr : Real.exp (-(2 * Real.pi * b)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have him : (1 - exp (2 * Real.pi * I * ((a : ℂ) + b * I))).im =
      -(Real.exp (-(2 * Real.pi * b)) * Real.sin (2 * Real.pi * a)) := by
    simp [exp_im]
  have hr0 := Real.exp_pos (-(2 * Real.pi * b))
  rcases le_total a (1 / 2) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hs : 0 ≤ Real.sin (2 * Real.pi * a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm : MonotoneOn (argTerm a) univ := monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t _ => div_nonneg (mul_nonneg Real.pi_pos.le hs)
        (FiveTwo.curvature_den_pos ha ha' t).le
    refine ⟨h0 ▸ hm (mem_univ _) (mem_univ _) hb, ?_⟩
    rw [mul_zero, argTerm, logTerm, log_im]
    rcases eq_or_lt_of_le hs with hs' | hs'
    · have hn : (1 - exp (2 * Real.pi * I * ((a : ℂ) + b * I))).im = 0 := by
        rw [him, ← hs']; simp
      refine (arg_eq_zero_iff_zero_le.2 (le_def.2 ⟨?_, hn.symm⟩)).le
      have hc := Real.cos_le_one (2 * Real.pi * a)
      simp [exp_re]
      nlinarith
    · exact (arg_neg_iff.2 (by rw [him]; nlinarith)).le
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have hs : Real.sin (2 * Real.pi * a) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * a - Real.pi)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [Real.sin_sub_pi] at this
      linarith
    have hm : AntitoneOn (argTerm a) univ := antitoneOn_of_hasDerivWithinAt_nonpos convex_univ
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t _ => div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hs)
        (FiveTwo.curvature_den_pos ha ha' t).le
    refine ⟨?_, h0 ▸ hm (mem_univ _) (mem_univ _) hb⟩
    rw [mul_zero, argTerm, logTerm, log_im, arg_nonneg_iff, him]
    nlinarith

/-- Below the real axis the argument lies beyond its real value, within twice as far. -/
theorem argTerm_mem_of_nonpos {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : b ≤ 0) :
    Real.pi * min (2 * a - 1) (a - 1 / 2) ≤ argTerm a b ∧
      argTerm a b ≤ Real.pi * max (2 * a - 1) (a - 1 / 2) := by
  obtain ⟨h1, h2⟩ := argTerm_mem_of_nonneg (sub_pos.2 ha') (sub_lt_self 1 ha) (neg_nonneg.2 hb)
  rw [argTerm_one_sub ha ha'] at h1 h2
  have hpi := Real.pi_pos
  rcases le_total a (1 / 2) with h | h
  · rw [min_eq_left (by linarith)] at h1 ⊢
    rw [max_eq_right (by linarith)] at h2 ⊢
    constructor <;> linarith
  · rw [min_eq_right (by linarith)] at h1 ⊢
    rw [max_eq_left (by linarith)] at h2 ⊢
    constructor <;> linarith

/-- The real part of the derivative in the first variable. -/
theorem re_potentialFst (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ : ℝ) :
    (potentialFst (x + η * I) (y + ζ * I)).re =
      3 / 2 * Real.log (2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x))) -
        Real.log (2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y)))) / 2 +
          Real.pi * ζ := by
  have e1 : (1 : ℂ) - (x + η * I) = ((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : ((x : ℂ) + η * I) - (y + ζ * I) = ((x - y : ℝ) : ℂ) + ((η - ζ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [potentialFst, e1, e2]
  simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, re_logTerm (hy.trans hyx) hx,
    re_logTerm (sub_pos.2 hx) (sub_lt_self 1 (hy.trans hyx)),
    re_logTerm (sub_pos.2 hyx) (show x - y < 1 by linarith)]
  rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring, Real.cos_two_pi_sub,
    show 2 * Real.pi * -η = -(2 * Real.pi * η) by ring, Real.cosh_neg]
  simp
  ring

/-- The real part of the derivative in the second variable. -/
theorem re_potentialSnd (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ : ℝ) :
    (potentialSnd (x + η * I) (y + ζ * I)).re =
      (Real.log (2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y)))) -
        Real.log (2 * (Real.cosh (2 * Real.pi * ζ) - Real.cos (2 * Real.pi * y)))) / 2 +
          Real.pi * (2 * ζ + η) := by
  have e2 : ((x : ℂ) + η * I) - (y + ζ * I) = ((x - y : ℝ) : ℂ) + ((η - ζ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [potentialSnd, e2]
  simp only [sub_re, add_re, neg_re, re_logTerm hy (hyx.trans hx),
    re_logTerm (sub_pos.2 hyx) (show x - y < 1 by linarith)]
  simp
  ring

variable {p q h k : ℂ} {s : ℝ}

/-- The derivative of the real part of the potential along a line. -/
theorem hasDerivAt_re_potential (hd : (p + s * h, q + s * k) ∈ domain) :
    HasDerivAt (fun s : ℝ => (potential (p + s * h) (q + s * k)).re)
      (potentialFst (p + s * h) (q + s * k) * h + potentialSnd (p + s * h) (q + s * k) * k).re
        s := by
  obtain ⟨hX, hX', hY, hZ⟩ := domain.re_mem hd
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const k).const_add q
  have h1 := HasDerivAt.comp (h₂ := dilog) (s : ℂ) (hasDerivAt_dilog hX.1 hX.2) hP
  have h2 := HasDerivAt.comp (h₂ := dilog) (s : ℂ) (hasDerivAt_dilog hX'.1 hX'.2) (hP.const_sub 1)
  have h3 := HasDerivAt.comp (h₂ := dilog) (s : ℂ) (hasDerivAt_dilog hY.1 hY.2) hQ
  have h4 := HasDerivAt.comp (h₂ := dilog) (s : ℂ) (hasDerivAt_dilog hZ.1 hZ.2) (hP.sub hQ)
  have := ((((h1.sub_const (dilog (1 / 2))).const_mul (-2 : ℂ)).add
    (h2.sub_const (dilog (1 / 2)))).add (h3.sub_const (dilog (1 / 2)))).add
      (h4.sub_const (dilog (1 / 2)))
  have := this.sub ((hQ.const_mul (2 * Real.pi * I)).mul (hP.sub_const 1))
  refine (this.congr_deriv ?_).real_of_complex
  simp only [potentialFst, potentialSnd, Pi.sub_apply]
  ring

/-- The second derivative of the real part of the potential along a line. -/
theorem hasDerivAt_re_potential_deriv (hd : (p + s * h, q + s * k) ∈ domain) :
    HasDerivAt (fun s : ℝ =>
        (potentialFst (p + s * h) (q + s * k) * h + potentialSnd (p + s * h) (q + s * k) * k).re)
      ((2 * logTermDeriv (p + s * h) - logTermDeriv (1 - (p + s * h))) * h ^ 2 -
        logTermDeriv (q + s * k) * k ^ 2 - logTermDeriv ((p + s * h) - (q + s * k)) * (h - k) ^ 2 -
          4 * Real.pi * I * (h * k)).re s := by
  obtain ⟨hX, hX', hY, hZ⟩ := domain.re_mem hd
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k s := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const k).const_add q
  have h1 := HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm hX.1 hX.2) hP
  have h2 := HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm hX'.1 hX'.2)
    (hP.const_sub 1)
  have h3 := HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm hY.1 hY.2) hQ
  have h4 := HasDerivAt.comp (h₂ := logTerm) (s : ℂ) (hasDerivAt_logTerm hZ.1 hZ.2) (hP.sub hQ)
  have := (((((h1.const_mul (2 : ℂ)).add h2).sub h4).sub
      (hQ.const_mul (2 * Real.pi * I))).mul_const h).add
    (((h3.neg.add h4).sub ((hP.sub_const 1).const_mul (2 * Real.pi * I))).mul_const k)
  refine (this.congr_deriv ?_).real_of_complex
  simp only [Pi.sub_apply]
  ring

/-- The real parts of the second derivative along real directions. -/
theorem re_deriv2_real (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ a b : ℝ) :
    ((2 * logTermDeriv (x + η * I) - logTermDeriv (1 - (x + η * I))) * (a : ℂ) ^ 2 -
        logTermDeriv (y + ζ * I) * (b : ℂ) ^ 2 -
          logTermDeriv ((x + η * I) - (y + ζ * I)) * ((a : ℂ) - b) ^ 2 -
            4 * Real.pi * I * ((a : ℂ) * b)).re = -formQ x y η ζ a b := by
  obtain ⟨hX, hX', hY, hZ⟩ := domain.re_mem (vert_mem_domain hy hyx hx η ζ)
  have h1 := re_logTermDeriv hX.1 hX.2
  have h2 := re_logTermDeriv hX'.1 hX'.2
  have h3 := re_logTermDeriv hY.1 hY.2
  have h4 := re_logTermDeriv hZ.1 hZ.2
  simp [sq] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, curvature_one_sub, curvature_neg, formQ]
  ring

/-- The real parts of the second derivative along imaginary directions. -/
theorem re_deriv2_imag (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ a b : ℝ) :
    ((2 * logTermDeriv (x + η * I) - logTermDeriv (1 - (x + η * I))) * ((a : ℂ) * I) ^ 2 -
        logTermDeriv (y + ζ * I) * ((b : ℂ) * I) ^ 2 -
          logTermDeriv ((x + η * I) - (y + ζ * I)) * ((a : ℂ) * I - b * I) ^ 2 -
            4 * Real.pi * I * (((a : ℂ) * I) * (b * I))).re = formQ x y η ζ a b := by
  obtain ⟨hX, hX', hY, hZ⟩ := domain.re_mem (vert_mem_domain hy hyx hx η ζ)
  have h1 := re_logTermDeriv hX.1 hX.2
  have h2 := re_logTermDeriv hX'.1 hX'.2
  have h3 := re_logTermDeriv hY.1 hY.2
  have h4 := re_logTermDeriv hZ.1 hZ.2
  simp [sq] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, curvature_one_sub, curvature_neg, formQ]
  ring

/-- The rate of change along the imaginary direction `(λ, μ)`, by the arguments. -/
theorem re_deriv_imag (hy : 0 < y) (hyx : y < x) (hx : x < 1) (η ζ a b : ℝ) :
    (potentialFst (x + η * I) (y + ζ * I) * (a * I) +
        potentialSnd (x + η * I) (y + ζ * I) * (b * I)).re =
      a * (-3 * argTerm x η + argTerm (x - y) (η - ζ) + Real.pi * (2 * x - 1 + 2 * y)) +
        b * (argTerm y ζ - argTerm (x - y) (η - ζ) + 2 * Real.pi * (x - 1)) := by
  have hr := argTerm_one_sub (hy.trans hyx) hx η
  have e1 : (1 : ℂ) - (x + η * I) = ((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : ((x : ℂ) + η * I) - (y + ζ * I) = ((x - y : ℝ) : ℂ) + ((η - ζ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [potentialFst, potentialSnd, e1, e2]
  simp only [argTerm] at hr ⊢
  simp at hr ⊢
  linear_combination (-a) * hr

end Canon.SixOne

end
