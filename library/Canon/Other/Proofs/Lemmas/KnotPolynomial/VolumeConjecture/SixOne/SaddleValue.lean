import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.SaddleValue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Interpolation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Bounds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BlochWigner

/-!
# The saddle value of the potential of `6₁`

At a saddle `(x, y)` the numbers `r = exp (2 π i x)` and `z = exp (2 π i y)` satisfy two polynomial
equations, and `2π` times the real part of the potential is a combination of the Bloch–Wigner
function at `r`, `z` and `r / z`.

## Main results

* `Canon.SixOne.IsSaddle.exp_equations`
* `Canon.SixOne.IsSaddle.two_pi_mul_re_potential`
-/

noncomputable section

open Complex Set

namespace Canon.SixOne

open QuantumDilog
open FiveTwo (logTerm strip one_sub_mem_strip)

/-- The real part of the dilogarithm by the Bloch–Wigner function. -/
theorem two_pi_mul_re_dilog {t : ℂ} (ht : t ∈ strip) (ht' : t.re ≠ 1 / 2) :
    2 * Real.pi * ((dilog t).re - (dilog (1 / 2)).re) =
      blochWigner (exp (2 * Real.pi * I * t)) + 2 * Real.pi * t.im * (logTerm t).im := by
  have h0 : exp (2 * Real.pi * I * t) ≠ 0 := exp_ne_zero _
  have hne : 1 - exp (2 * Real.pi * I * t) ≠ 0 :=
    slitPlane_ne_zero (one_sub_exp_mem_slitPlane t ht.1 ht.2)
  have ha : exp (2 * Real.pi * I * t) =
      ‖exp (2 * Real.pi * I * t)‖ * exp ((2 * Real.pi * t.re : ℝ) * I) := by
    rw [norm_exp, ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hb : 1 - exp (2 * Real.pi * I * t) =
      ‖1 - exp (2 * Real.pi * I * t)‖ * exp (((logTerm t).im : ℝ) * I) := by
    rw [logTerm, log_im, norm_mul_exp_arg_mul_I]
  rw [blochWigner_eq_triangleValue h0 (sub_ne_zero.1 hne).symm ha hb, triangleValue,
    FiveTwo.re_dilog ht.1 ht.2 ht',
    show Real.pi - 2 * Real.pi * t.re + (logTerm t).im =
      ((logTerm t).im - 2 * Real.pi * t.re) + Real.pi by ring, lobachevsky_add_pi, lobachevsky_neg]
  field_simp
  ring

variable {x₀ y₀ : ℂ}

/-- The arguments of the potential at a saddle lie in the strip. -/
theorem IsSaddle.mem_strips (hs : IsSaddle x₀ y₀) :
    x₀ ∈ strip ∧ y₀ ∈ strip ∧ x₀ - y₀ ∈ strip := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- The two equations satisfied by `exp (2 π i x)` and `exp (2 π i y)` at a saddle. -/
theorem IsSaddle.exp_equations (hs : IsSaddle x₀ y₀) :
    let r := exp (2 * Real.pi * I * x₀)
    let z := exp (2 * Real.pi * I * y₀)
    z * r = r ^ 2 - (1 - r) ^ 3 ∧ z * (1 - r) = r * (1 - z ^ 2) := by
  intro r z
  obtain ⟨hX, hY, hZ⟩ := hs.mem_strips
  have hexp : ∀ {t : ℂ}, t ∈ strip → exp (logTerm t) = 1 - exp (2 * Real.pi * I * t) := fun ht =>
    exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ ht.1 ht.2))
  have e1 : exp (2 * Real.pi * I * (1 - x₀)) = r⁻¹ := by
    rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, one_div]
  have e2 : exp (2 * Real.pi * I * (x₀ - y₀)) = r / z := by rw [mul_sub, exp_sub]
  have e3 : exp (2 * Real.pi * I * (x₀ - 1)) = r := by
    rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, div_one]
  have hr : r ≠ 0 := exp_ne_zero _
  have hz : z ≠ 0 := exp_ne_zero _
  have hnz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ hY.1 hY.2)
  have hnq : 1 - r / z ≠ 0 := e2 ▸ slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ hZ.1 hZ.2)
  constructor
  · have h := congrArg exp hs.fst
    rw [potentialFst, exp_sub, exp_sub, exp_add, two_mul, exp_add, exp_zero, hexp hX,
      hexp (one_sub_mem_strip hX), hexp hZ, e1, e2] at h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hnq hz)] at h
    field_simp at h
    linear_combination -h
  · have h := congrArg exp hs.snd
    rw [potentialSnd, exp_sub, exp_add, exp_neg, exp_zero, hexp hY, hexp hZ, e2, e3] at h
    rw [div_eq_one_iff_eq hr] at h
    field_simp at h
    change (z - r) / (1 - z) = r * z at h
    rw [div_eq_iff hnz] at h
    linear_combination h

/-- The middle argument is not `1/2`. -/
theorem IsSaddle.re_snd_ne_half (hs : IsSaddle x₀ y₀) : y₀.re ≠ 1 / 2 := by
  intro h
  set r := exp (2 * Real.pi * I * x₀) with hr
  set z := exp (2 * Real.pi * I * y₀) with hz
  have heq : z * (1 - r) = r * (1 - z ^ 2) := hs.exp_equations.2
  have hzim : z.im = 0 := by
    rw [hz, exp_im]
    simp [h, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring]
  have hzre : z.re < 0 := by
    rw [hz, exp_re]
    simp [h, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring, Real.exp_pos]
  have hzn : ‖z‖ < 1 := by
    rw [hz, norm_exp, Real.exp_lt_one_iff]
    simp
    nlinarith [hs.im_snd.1, Real.pi_pos]
  have hrim : r.im ≠ 0 := by
    have hsin : Real.sin (2 * Real.pi * x₀.re) < 0 := by
      rw [show 2 * Real.pi * x₀.re = (2 * Real.pi * x₀.re - Real.pi) + Real.pi by ring,
        Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.re_fst.1])
        (by nlinarith [Real.pi_pos, hs.re_fst.2])
    rw [hr, exp_im]
    simp [hsin.ne, (Real.exp_pos _).ne']
  rw [← re_add_im z, hzim] at heq
  have h1 := congrArg im heq
  simp [← ofReal_pow] at h1
  have h2 : r.im * (1 - z.re ^ 2 + z.re) = 0 := by linear_combination -h1
  have h3 := (mul_eq_zero.1 h2).resolve_left hrim
  rw [← re_add_im z, hzim] at hzn
  simp [abs_of_neg hzre] at hzn
  have hm := hs.re_fst
  have hzv : z.re = -Real.exp (-(2 * Real.pi * y₀.im)) := by
    rw [hz, exp_re]
    simp [h, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring]
  have hlow : 63 / 100 ≤ Real.exp (-(2 * Real.pi * y₀.im)) :=
    le_trans (by nlinarith [hs.im_snd.2, Real.pi_lt_d6, Real.pi_pos, hs.im_snd.1])
      (Real.add_one_le_exp _)
  nlinarith

/-- At a saddle `2π` times the real part of the potential is a combination of values of the
Bloch–Wigner function. -/
theorem IsSaddle.two_pi_mul_re_potential (hs : IsSaddle x₀ y₀) :
    2 * Real.pi * (potential x₀ y₀).re =
      -3 * blochWigner (exp (2 * Real.pi * I * x₀)) + blochWigner (exp (2 * Real.pi * I * y₀)) +
        blochWigner (exp (2 * Real.pi * I * x₀) / exp (2 * Real.pi * I * y₀)) := by
  obtain ⟨hX, hY, hZ⟩ := hs.mem_strips
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  have d1 := two_pi_mul_re_dilog hX (by linarith)
  have d2 := two_pi_mul_re_dilog (one_sub_mem_strip hX) (by simp; linarith)
  have d3 := two_pi_mul_re_dilog hY hs.re_snd_ne_half
  have d4 := two_pi_mul_re_dilog hZ (by simp; linarith)
  have hne : exp (2 * Real.pi * I * x₀) ≠ 1 := fun h =>
    slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ hX.1 hX.2) (by rw [h, sub_self])
  rw [mul_sub (2 * (Real.pi : ℂ) * I), mul_one, exp_sub, exp_two_pi_mul_I, one_div (Complex.exp _),
    blochWigner_inv (exp_ne_zero _) hne] at d2
  rw [mul_sub (2 * (Real.pi : ℂ) * I), exp_sub] at d4
  have f1 := congrArg im hs.fst
  have f2 := congrArg im hs.snd
  simp [potentialFst, potentialSnd] at f1 f2
  simp at d1 d2 d3 d4
  simp [potential]
  linear_combination -2 * d1 + d2 + d3 + d4 + (2 * Real.pi * x₀.im) * (-f1) +
    (2 * Real.pi * y₀.im) * (-f2)

end Canon.SixOne

end
