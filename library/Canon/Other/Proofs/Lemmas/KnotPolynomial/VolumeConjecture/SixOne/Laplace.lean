import Canon.Other.Proofs.Lemmas.Analysis.LaplacePlane
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Integral

/-!
# The integral through the saddle of `6₁`

`N` times the integral of the interpolated summand over the parallelogram at the height of the
saddle, divided by `exp (N V)` with `V` the saddle value, tends to a non-zero Gaussian integral.

## Main results

* `Canon.SixOne.exists_tendsto_rectangleIntegral`
-/

noncomputable section

open Complex Set MeasureTheory Filter Topology

namespace Canon.SixOne

open QuantumDilog
open FiveTwo (logTerm logTermDeriv tendsto_dilog_taylor strip)

/-- The quadratic term of the potential at a point. -/
def hessianForm (x y : ℂ) (a b : ℝ) : ℂ :=
  (2 * logTermDeriv x - logTermDeriv (1 - x)) * (a : ℂ) ^ 2 / 2 -
    logTermDeriv y * (b : ℂ) ^ 2 / 2 - logTermDeriv (x - y) * ((a : ℂ) - b) ^ 2 / 2 -
      2 * Real.pi * I * a * b

variable {x₀ y₀ : ℂ}

/-- The real part of the saddle lies in the box. -/
theorem IsSaddle.inBox (hs : IsSaddle x₀ y₀) : InBox x₀.re y₀.re := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The expansion of the potential at the saddle. -/
theorem tendsto_potential_taylor (hs : IsSaddle x₀ y₀) (a b : ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ) * (potential (x₀ + a * ((Real.sqrt N)⁻¹ : ℝ))
      (y₀ + b * ((Real.sqrt N)⁻¹ : ℝ)) - potential x₀ y₀)) atTop (𝓝 (hessianForm x₀ y₀ a b)) := by
  have hf := hs.fst
  have hg := hs.snd
  rw [potentialFst] at hf
  rw [potentialSnd] at hg
  obtain ⟨hy0, hz0, -, -⟩ := hs.inBox.bounds
  obtain ⟨hx0, hx1⟩ := hs.inBox.1
  have hX : x₀ ∈ strip := ⟨by linarith, by linarith⟩
  have hY : y₀ ∈ strip := ⟨by linarith, by linarith⟩
  have hZ : x₀ - y₀ ∈ strip := ⟨by simp; linarith, by simp; linarith⟩
  have h1 := tendsto_dilog_taylor hX (a : ℂ)
  have h2 := tendsto_dilog_taylor (FiveTwo.one_sub_mem_strip hX) (-(a : ℂ))
  have h3 := tendsto_dilog_taylor hY (b : ℂ)
  have h4 := tendsto_dilog_taylor hZ ((a : ℂ) - b)
  have h5 : Tendsto (fun N : ℕ => -2 * Real.pi * I * ((N : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) ^ 2) *
      a * b) atTop (𝓝 (-2 * Real.pi * I * a * b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [← ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), mul_one]
  have := ((((h1.const_mul (-2 : ℂ)).add h2).add h3).add h4).add h5
  convert this using 1
  · funext N
    set r : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
    rw [show (1 : ℂ) - x₀ + -(a : ℂ) * r = 1 - (x₀ + a * r) by ring,
      show x₀ - y₀ + ((a : ℂ) - b) * r = x₀ + a * r - (y₀ + b * r) by ring]
    simp only [potential]
    linear_combination (N : ℂ) * r * a * hf + (N : ℂ) * r * b * hg
  · rw [hessianForm]
    ring_nf

/-- The real part of the quadratic term is negative definite at the saddle. -/
theorem re_hessianForm_le (hs : IsSaddle x₀ y₀) (a b : ℝ) :
    (hessianForm x₀ y₀ a b).re ≤ -(1 / 40) * (a ^ 2 + b ^ 2) := by
  obtain ⟨hy0, hz0, -, -⟩ := hs.inBox.bounds
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  have h := re_deriv2_real (x := x₀.re) (y := y₀.re) (by linarith) (by linarith) (by linarith)
    x₀.im y₀.im a b
  rw [re_add_im, re_add_im] at h
  have hq := le_formQ_band (x := x₀.re) (y := y₀.re) ⟨by linarith, by linarith⟩ hs.im_fst hs.im_snd
    ⟨by linarith, by linarith⟩ a b
  have e : hessianForm x₀ y₀ a b = ((2 * logTermDeriv x₀ - logTermDeriv (1 - x₀)) * (a : ℂ) ^ 2 -
      logTermDeriv y₀ * (b : ℂ) ^ 2 - logTermDeriv (x₀ - y₀) * ((a : ℂ) - b) ^ 2 -
        4 * Real.pi * I * ((a : ℂ) * b)) / 2 := by
    rw [hessianForm]
    ring
  rw [e, div_ofNat_re, h]
  linarith

/-- The Gaussian integral at the saddle, in the coordinates of the parallelogram, is not zero. -/
theorem integral_exp_hessianForm_ne_zero (hs : IsSaddle x₀ y₀) (k : ℂ) :
    ∫ s : ℝ × ℝ, exp (hessianForm x₀ y₀ s.1 (s.1 / 2 + s.2) + k) ≠ 0 := by
  set P := 2 * logTermDeriv x₀ - logTermDeriv (1 - x₀)
  set R := logTermDeriv y₀
  set S := logTermDeriv (x₀ - y₀)
  have e : ∀ a b : ℝ, hessianForm x₀ y₀ a (a / 2 + b) =
      (P / 2 - R / 8 - S / 8 - Real.pi * I) * (a : ℂ) ^ 2 +
        (-R / 2 + S / 2 - 2 * Real.pi * I) * a * b + (-R / 2 - S / 2) * (b : ℂ) ^ 2 := fun a b => by
    simp only [hessianForm, P, R, S]
    push_cast
    ring
  simp only [e]
  refine integral_cexp_quadratic_form_ne_zero (κ := 1 / 80) (by norm_num) (fun a b => ?_) k
  rw [← e]
  refine (re_hessianForm_le hs a (a / 2 + b)).trans ?_
  linarith [sq_nonneg (a + 2 / 3 * b), sq_nonneg b]

/-- `N` times the integral over the shifted parallelogram is asymptotic to a non-zero multiple of
`exp (N V)`. -/
theorem exists_tendsto_rectangleIntegral (hs : IsSaddle x₀ y₀) : ∃ G : ℂ, G ≠ 0 ∧
    Tendsto (fun N : ℕ => (N : ℂ) * (rectangleIntegral N x₀.im y₀.im /
      exp (N * potential x₀ y₀))) atTop (𝓝 G) := by
  obtain ⟨C, hC⟩ := exists_expBound
  obtain ⟨η1, η2⟩ := hs.im_fst
  obtain ⟨ζ1, ζ2⟩ := hs.im_snd
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  refine ⟨_, integral_exp_hessianForm_ne_zero hs
    (-(logTerm (x₀ - y₀) / 2) - Real.pi * I * (y₀ - x₀)), ?_⟩
  have hlim := tendsto_mul_integral_rectangle
    (F := fun N x w => exp (levelExponent N (x + x₀.im * I) ((x / 2 + w : ℝ) + y₀.im * I) -
      N * potential x₀ y₀))
    (g := fun s => exp (hessianForm x₀ y₀ s.1 (s.1 / 2 + s.2) +
      (-(logTerm (x₀ - y₀) / 2) - Real.pi * I * (y₀ - x₀))))
    (a := fun N => (leftEnd N : ℝ) / N) (b := fun N => (rightEnd N : ℝ) / N)
    (c := -311 / 1000) (d := 311 / 1000) (x₀ := x₀.re) (w₀ := y₀.re - x₀.re / 2)
    (δ := 1 / 50) (K := Real.exp C) (κ := 1 / 200000) (by norm_num) (by norm_num) ?_ (by linarith)
    (by linarith) ?_ (Real.exp_pos C).le ?_ fun s => ?_
  rotate_left
  · filter_upwards [eventually_ge_atTop 2000] with N hN
    obtain ⟨-, -, ha, hb⟩ := rectEnds hN
    exact ⟨by linarith [ha.2], by linarith [hb.1]⟩
  · filter_upwards [eventually_ge_atTop 2000] with N hN
    obtain ⟨-, -, ha, hb⟩ := rectEnds hN
    simp only [sub_eq_add_neg _ ((N : ℂ) * potential x₀ y₀), Complex.exp_add]
    exact (continuousOn_exp_parallelogram hN ha.1 (by linarith [hb.2]) _ _).mul continuousOn_const
  · filter_upwards [eventually_ge_atTop 2000] with N hN x hx w hw
    obtain ⟨-, -, ha, hb⟩ := rectEnds hN
    have hbox : InBox x (x / 2 + w) := ⟨⟨ha.1.trans hx.1, by linarith [hx.2, hb.2]⟩,
      by rw [add_sub_cancel_left]; exact abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
    have hp := (re_potential_plane_le hs hbox).1
    rw [planeValue] at hp
    rw [exp_sub, norm_div, norm_exp ((N : ℂ) * _), div_le_iff₀ (Real.exp_pos _)]
    refine (hC N hN _ _ (by simpa using hbox) (by simpa using abs_le.2 ⟨by linarith, by linarith⟩)
      (by simpa using abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    have hsq : 1 / 200000 * ((x - x₀.re) ^ 2 + (w - (y₀.re - x₀.re / 2)) ^ 2) ≤
        1 / 100000 * ((x - x₀.re) ^ 2 + (x / 2 + w - y₀.re) ^ 2) := by
      linarith [sq_nonneg (3 / 2 * (x - x₀.re) + (w - (y₀.re - x₀.re / 2))),
        sq_nonneg (w - (y₀.re - x₀.re / 2)), sq_nonneg (x - x₀.re)]
    linarith [mul_le_mul_of_nonneg_left (hp.trans (sub_le_sub_left hsq _))
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have hsq : Tendsto (fun N : ℕ => ((Real.sqrt N)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hz : ∀ (z : ℂ) (v : ℝ),
        Tendsto (fun N : ℕ => z + v * ((Real.sqrt N)⁻¹ : ℝ)) atTop (𝓝 z) := fun z v => by
      simpa using (((continuous_ofReal.tendsto 0).comp hsq).const_mul (v : ℂ)).const_add z
    have h := ((tendsto_potential_taylor hs s.1 (s.1 / 2 + s.2)).add (tendsto_levelExponent_sub
      (hz x₀ s.1) (hz y₀ (s.1 / 2 + s.2)) hs.inBox)).cexp
    refine h.congr fun N => ?_
    congr 1
    have e₁ : x₀ + (s.1 : ℂ) * ((Real.sqrt N)⁻¹ : ℝ) =
        ((x₀.re + s.1 * (Real.sqrt N)⁻¹ : ℝ) : ℂ) + x₀.im * I := by
      conv_lhs => rw [← re_add_im x₀]
      push_cast
      ring
    have e₂ : y₀ + ((s.1 / 2 + s.2 : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℝ) =
        (((x₀.re + s.1 * (Real.sqrt N)⁻¹) / 2 +
          (y₀.re - x₀.re / 2 + s.2 * (Real.sqrt N)⁻¹) : ℝ) : ℂ) + y₀.im * I := by
      conv_lhs => rw [← re_add_im y₀]
      push_cast
      ring
    rw [← e₁, ← e₂]
    ring
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
  simp only [rectangleIntegral]
  rw [div_eq_mul_inv _ (Complex.exp _), ← exp_neg, ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_mul_const]
  simp only [← exp_add, sub_eq_add_neg]

end Canon.SixOne

end
