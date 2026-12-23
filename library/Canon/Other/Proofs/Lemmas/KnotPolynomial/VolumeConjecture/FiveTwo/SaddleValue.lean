import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Saddle

/-!
# The saddle value of the potential of `5₂`

Off the real axis the real part of the dilogarithm is given by Lobachevsky's function at the
angles of the triangle with vertices `0`, `1` and `exp (2 π i t)`. At a saddle all the triangles
that occur have the angles `a`, `2 a`, `π - 3 a`, where `exp (a i)` is the direction of the root of
`w ^ 3 - w + 1` in the upper half-plane, so that `2π` times the value is the volume of three
congruent ideal tetrahedra.

## Main results

* `Canon.FiveTwo.re_dilog`
* `Canon.FiveTwo.IsSaddle.two_pi_mul_re_potential`
-/

noncomputable section

open Complex

namespace Canon.FiveTwo

open QuantumDilog

/-- The law of sines in the triangle with vertices `0`, `1` and `exp (2 π i t)`. -/
theorem sin_triangle {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    Real.sin (Real.pi - 2 * Real.pi * t.re + (logTerm t).im) * Real.exp (-(2 * Real.pi * t.im)) =
        Real.sin (-(logTerm t).im) ∧
      Real.sin (-(logTerm t).im) * Real.exp (logTerm t).re =
        Real.exp (-(2 * Real.pi * t.im)) * Real.sin (2 * Real.pi * t.re) := by
  have h : 1 - exp (2 * Real.pi * I * t) ≠ 0 :=
    slitPlane_ne_zero (one_sub_exp_mem_slitPlane t ht ht')
  have e := exp_log h
  rw [← logTerm] at e
  have hr := congrArg re e
  have hi := congrArg im e
  simp [exp_re, exp_im] at hr hi
  set R := Real.exp (logTerm t).re
  set S := Real.exp (-(2 * Real.pi * t.im))
  set θ := (logTerm t).im
  set φ := 2 * Real.pi * t.re
  refine ⟨mul_right_cancel₀ (Real.exp_pos (logTerm t).re).ne' ?_, ?_⟩
  · rw [show Real.pi - φ + θ = Real.pi - (φ - θ) by ring, Real.sin_pi_sub, Real.sin_sub,
      Real.sin_neg]
    have := Real.sin_sq_add_cos_sq φ
    linear_combination (S * Real.sin φ) * hr + (1 - S * Real.cos φ) * hi
  · rw [Real.sin_neg]
    linear_combination (-1 : ℝ) * hi

/-- Off the real axis the real part of the dilogarithm is given by Lobachevsky's function at the
angles of the triangle with vertices `0`, `1` and `exp (2 π i t)`. -/
theorem re_dilog {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) (ht2 : t.re ≠ 1 / 2) :
    (dilog t).re - (dilog (1 / 2)).re =
      (lobachevsky (2 * Real.pi * t.re) + lobachevsky (-(logTerm t).im) +
          lobachevsky (Real.pi - 2 * Real.pi * t.re + (logTerm t).im) +
          2 * Real.pi * t.im * (logTerm t).im) / (2 * Real.pi) := by
  obtain ⟨x, y⟩ := t
  simp only at ht ht' ht2 ⊢
  have hπ := Real.pi_pos
  set θ : ℝ → ℝ := fun y => (logTerm (x + y * I)).im
  set F : ℝ → ℝ := fun y => (dilog (x + y * I)).re -
    (lobachevsky (2 * Real.pi * x) + lobachevsky (-θ y) +
      lobachevsky (Real.pi - 2 * Real.pi * x + θ y) + 2 * Real.pi * y * θ y) / (2 * Real.pi)
  have hder : ∀ s, HasDerivAt F 0 s := fun s => by
    have hp : HasDerivAt (fun z : ℂ => (x : ℂ) + z * I) I (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (x : ℂ)
    have hre : ((x : ℂ) + (s : ℂ) * I).re = x := by simp
    have h1 := ((hasDerivAt_dilog (t := x + s * I) (by rw [hre]; exact ht)
      (by rw [hre]; exact ht')).comp (s : ℂ) hp).real_of_complex
    have hθ : HasDerivAt θ (logTermDeriv (x + s * I) * I).im s :=
      (imCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_logTerm (t := x + s * I)
        (by rw [hre]; exact ht) (by rw [hre]; exact ht')).comp (s : ℂ) hp).comp_ofReal :)
    obtain ⟨e₁, e₂⟩ := sin_triangle (t := x + s * I) (by rw [hre]; exact ht)
      (by rw [hre]; exact ht')
    simp only [show ((x : ℂ) + (s : ℂ) * I).im = s by simp, hre] at e₁ e₂
    have hsφ : Real.sin (2 * Real.pi * x) ≠ 0 := fun h => by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      have hn' : (n : ℝ) = 2 * x := mul_right_cancel₀ hπ.ne' (by linarith)
      have h0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
      have h2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
      rw [show n = 1 by omega] at hn'
      exact ht2 (by push_cast at hn'; linarith)
    have hB : Real.sin (-θ s) ≠ 0 := fun h => by
      rw [h, zero_mul, eq_comm, mul_eq_zero] at e₂
      exact e₂.elim (Real.exp_pos _).ne' hsφ
    have hC : Real.sin (Real.pi - 2 * Real.pi * x + θ s) ≠ 0 := fun h => by
      rw [h, zero_mul] at e₁
      exact hB e₁.symm
    have dB := (hasDerivAt_lobachevsky_of_sin_ne_zero hB).comp s hθ.neg
    have dC := (hasDerivAt_lobachevsky_of_sin_ne_zero hC).comp s
      (hθ.const_add (Real.pi - 2 * Real.pi * x))
    have dy := ((hasDerivAt_id s).const_mul (2 * Real.pi)).mul hθ
    refine (h1.sub ((((hasDerivAt_const s (lobachevsky (2 * Real.pi * x))).add dB).add dC).add
      dy |>.div_const (2 * Real.pi))).congr_deriv ?_
    have key : Real.log |2 * Real.sin (-θ s)| =
        Real.log |2 * Real.sin (Real.pi - 2 * Real.pi * x + θ s)| - 2 * Real.pi * s := by
      rw [← e₁, ← mul_assoc, abs_mul, Real.log_mul (by simpa using hC) (by positivity),
        abs_of_pos (Real.exp_pos _), Real.log_exp]
      ring
    simp only [id_eq, neg_mul, zero_add, mul_one, mul_re, neg_re, I_re, I_im, mul_zero,
      zero_sub, key]
    field_simp
    ring
  have hc : F y = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) y 0
  have h0 := re_dilog_real ht ht'
  have hx : logTerm x = _ := logTerm_real ht ht'
  have hdup := lobachevsky_two_mul (Real.pi * x)
  rw [← mul_assoc] at hdup
  have hB : lobachevsky (Real.pi * (1 / 2 - x)) = -lobachevsky (Real.pi * x + Real.pi / 2) := by
    rw [← lobachevsky_pi_sub]; congr 1; ring
  simp only [F, θ, ofReal_zero, zero_mul, add_zero, hx] at hc
  simp only [add_im, ofReal_im, zero_add, mul_im, I_re, I_im, mul_zero, ofReal_re, mul_one,
      add_zero] at hc
  rw [show -(Real.pi * (x - 1 / 2)) = Real.pi * (1 / 2 - x) by ring,
    show Real.pi - 2 * Real.pi * x + Real.pi * (x - 1 / 2) = Real.pi * (1 / 2 - x) by ring,
        hB] at hc
  rw [show (⟨x, y⟩ : ℂ) = x + y * I by apply Complex.ext <;> simp]
  generalize lobachevsky (Real.pi * x + Real.pi / 2) = Λ₁ at hc hdup
  generalize lobachevsky (2 * Real.pi * x) = Λ₂ at hc hdup ⊢
  generalize lobachevsky (Real.pi - 2 * Real.pi * x + (logTerm (x + y * I)).im) = Λ₃ at hc ⊢
  field_simp at hc h0 ⊢
  linarith

variable {t₀ u₀ : ℂ}

/-- The second equation of a saddle. -/
theorem IsSaddle.logTerm_snd (h : IsSaddle t₀ u₀) : logTerm u₀ = Real.pi * I * t₀ := by
  have e := h.snd
  rw [potentialSnd] at e
  linear_combination (1 / 2 : ℂ) * e

/-- The first equation of a saddle. -/
theorem IsSaddle.logTerm_fst (h : IsSaddle t₀ u₀) :
    logTerm (1 - t₀) = -(2 * Real.pi * I * u₀) + 2 * Real.pi * I := by
  have e := h.fst
  rw [potentialFst] at e
  linear_combination (-1 : ℂ) * e

/-- At a saddle `exp (π i t)` is a root of `w ^ 3 - w + 1`. -/
theorem IsSaddle.cube_root (h : IsSaddle t₀ u₀) :
    exp (Real.pi * I * t₀) ^ 3 - exp (Real.pi * I * t₀) + 1 = 0 := by
  obtain ⟨hu, hu'⟩ := h.re_snd
  obtain ⟨ht, ht'⟩ := h.re_fst
  set w := exp (Real.pi * I * t₀) with hw
  set E := exp (2 * Real.pi * I * u₀) with hE
  have l₁ := h.logTerm_snd
  have l₂ := h.logTerm_fst
  have h₁ := congrArg exp l₁
  rw [logTerm, exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ (by linarith)
    (by linarith))), ← hw, ← hE] at h₁
  have h₂ := congrArg exp l₂
  rw [logTerm, exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ (by simp; linarith)
    (by simp; linarith))), mul_sub, mul_one, exp_sub, exp_add, exp_two_pi_mul_I, exp_neg, ← hE,
    show 2 * (Real.pi : ℂ) * I * t₀ = Real.pi * I * t₀ + Real.pi * I * t₀ by ring, exp_add,
    ← hw] at h₂
  have hw0 : w ≠ 0 := exp_ne_zero _
  have hE0 : E ≠ 0 := exp_ne_zero _
  field_simp at h₂
  linear_combination -h₂ - (w ^ 2 - 1) * h₁

/-- At a saddle `2π (1 - Re u) = π - 3π Re t`: the angles of the triangle `0`, `1`, `exp (π i t)`
are `a`, `π - 3 a` and `2 a`. -/
theorem IsSaddle.angle_eq (h : IsSaddle t₀ u₀) :
    2 * Real.pi * (1 - u₀.re) = Real.pi - 3 * (Real.pi * t₀.re) := by
  obtain ⟨hu, hu'⟩ := h.re_snd
  obtain ⟨ht, ht'⟩ := h.re_fst
  have hπ := Real.pi_pos
  have l₁ := h.logTerm_snd
  have h₁ := congrArg exp l₁
  rw [logTerm, exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ (by linarith)
    (by linarith)))] at h₁
  have hc := h.cube_root
  rw [show exp (Real.pi * I * t₀) ^ 3 = exp (3 * (Real.pi * I * t₀)) by
    rw [← exp_nat_mul]; norm_num] at hc
  have e : exp (2 * Real.pi * I * u₀) + exp (3 * (Real.pi * I * t₀)) = 0 := by
    linear_combination hc - h₁
  have e' := congrArg exp (show 2 * (Real.pi : ℂ) * I * u₀ =
    (2 * Real.pi * I * u₀ - 3 * (Real.pi * I * t₀)) + 3 * (Real.pi * I * t₀) by ring)
  rw [exp_add] at e'
  have e1 : exp (2 * Real.pi * I * u₀ - 3 * (Real.pi * I * t₀)) = exp (Real.pi * I) := by
    rw [exp_pi_mul_I]
    refine mul_right_cancel₀ (exp_ne_zero (3 * (Real.pi * I * t₀))) ?_
    linear_combination e - e'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e1
  have hn' := congrArg im hn
  simp at hn'
  have hn1 : (n : ℝ) * 2 = 2 * u₀.re - 3 * t₀.re - 1 :=
    mul_right_cancel₀ hπ.ne' (by linear_combination -hn')
  have hlo : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have hhi : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  rw [show n = 0 by omega] at hn1
  push_cast at hn1
  linear_combination Real.pi * hn1

/-- At a saddle `2π` times the real part of the potential is the volume of three ideal tetrahedra
with dihedral angles `a`, `2 a`, `π - 3 a`, where `a = π Re t`. -/
theorem IsSaddle.two_pi_mul_re_potential (h : IsSaddle t₀ u₀) :
    2 * Real.pi * (potential t₀ u₀).re =
      3 * (lobachevsky (Real.pi * t₀.re) + lobachevsky (2 * (Real.pi * t₀.re)) +
        lobachevsky (Real.pi - 3 * (Real.pi * t₀.re))) := by
  obtain ⟨hu, hu'⟩ := h.re_snd
  obtain ⟨ht, ht'⟩ := h.re_fst
  have hb := h.angle_eq
  have l₁ := h.logTerm_snd
  have l₂ := h.logTerm_fst
  have d₁ := re_dilog (t := u₀) (by linarith) (by linarith) (by linarith)
  have d₂ := re_dilog (t := 1 - t₀) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  rw [l₁] at d₁
  rw [l₂] at d₂
  simp at d₁ d₂
  have hpot : (potential t₀ u₀).re = -2 * ((dilog u₀).re - (dilog (1 / 2)).re) -
      ((dilog (1 - t₀)).re - (dilog (1 / 2)).re) +
      2 * Real.pi * (t₀.re * u₀.im + t₀.im * (u₀.re - 1)) := by
    simp [potential]
    ring
  set a := Real.pi * t₀.re with ha
  have p₁ : lobachevsky (2 * Real.pi * u₀.re) = -lobachevsky (Real.pi - 3 * a) := by
    rw [show 2 * Real.pi * u₀.re = -(Real.pi - 3 * a) + Real.pi + Real.pi by linarith,
      lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_neg]
  have p₂ : lobachevsky (Real.pi - 2 * Real.pi * u₀.re + a) = -lobachevsky (2 * a) := by
    rw [show Real.pi - 2 * Real.pi * u₀.re + a = -(2 * a) by linarith, lobachevsky_neg]
  have p₃ : lobachevsky (2 * Real.pi * (1 - t₀.re)) = -lobachevsky (2 * a) := by
    rw [show 2 * Real.pi * (1 - t₀.re) = -(2 * a) + Real.pi + Real.pi by rw [ha]; ring,
      lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_neg]
  have p₄ : lobachevsky (-(2 * Real.pi) + 2 * Real.pi * u₀.re) =
      -lobachevsky (Real.pi - 3 * a) := by
    rw [show -(2 * Real.pi) + 2 * Real.pi * u₀.re = -(Real.pi - 3 * a) by linarith,
      lobachevsky_neg]
  have p₅ : lobachevsky (Real.pi - 2 * Real.pi * (1 - t₀.re) +
      (-(2 * Real.pi * u₀.re) + 2 * Real.pi)) = -lobachevsky a := by
    rw [show Real.pi - 2 * Real.pi * (1 - t₀.re) + (-(2 * Real.pi * u₀.re) + 2 * Real.pi) = -a by
      linarith, lobachevsky_neg]
  norm_num at hpot d₁ d₂
  rw [p₁, p₂, lobachevsky_neg] at d₁
  rw [p₃, p₄, p₅] at d₂
  have hπ := Real.pi_ne_zero
  generalize lobachevsky (2 * a) = Λ₁ at d₁ d₂ ⊢
  field_simp at d₁ d₂
  linear_combination 2 * Real.pi * hpot - 2 * d₁ - d₂

end Canon.FiveTwo

end
