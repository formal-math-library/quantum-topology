import Canon.Models.Trefoil.R3.Statement

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.Curve

open TrefoilR3

/-- The first complex coordinate `x₀ + i x₁` of a point of the sphere. -/
def cA (x : 𝕊³) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩

/-- The second complex coordinate `x₂ + i x₃` of a point of the sphere. -/
def cB (x : 𝕊³) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

/-- The involution `v ↦ i conj v` of the plane. -/
def kap (v : ℂ) : ℂ := Complex.I * (starRingEnd ℂ) v

/-- The Möbius ratio `(ζ − √3)/(ζ + √3)` at `ζ = 2 + z³`. -/
def M (z : Circle) : ℂ :=
  ((2 + (z : ℂ) ^ 3) - ((√3 : ℝ) : ℂ)) / ((2 + (z : ℂ) ^ 3) + ((√3 : ℝ) : ℂ))

/-- The Möbius ratio divided by its modulus `2 − √3`. -/
def u (z : Circle) : ℂ := M z / ((m0 : ℝ) : ℂ)

/-- The third coordinate of inverse stereographic projection. -/
theorem coord_two (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 2 = (‖x‖ ^ 2 + 1)⁻¹ * (2 * x 2) := rfl

/-- The fourth coordinate of inverse stereographic projection. -/
theorem coord_three (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 3 = (‖x‖ ^ 2 + 1)⁻¹ * (‖x‖ ^ 2 - 1) := rfl

/-- The smooth trefoil scaled by `1/√3` has squared norm `4 (2 + Re z³)/3 − 1`. -/
theorem norm_sq_add_one (z : Circle) :
    ‖(√3)⁻¹ • trefoilR3 z‖ ^ 2 + 1 = 4 * (2 + ((z ^ 3 : Circle) : ℂ).re) / 3 := by
  set pr := ((z ^ 2 : Circle) : ℂ).re
  set pi := ((z ^ 2 : Circle) : ℂ).im
  set qr := ((z ^ 3 : Circle) : ℂ).re
  set qi := ((z ^ 3 : Circle) : ℂ).im
  have hp : pr ^ 2 + pi ^ 2 = 1 := by
    have := Circle.normSq_coe (z ^ 2)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hq : qr ^ 2 + qi ^ 2 = 1 := by
    have := Circle.normSq_coe (z ^ 3)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have h3 : ((√3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, sqrt3_sq]; norm_num
  have hn : ‖(√3)⁻¹ • trefoilR3 z‖ ^ 2
      = ((√3)⁻¹) ^ 2 * ((2 + qr) ^ 2 * (pr ^ 2 + pi ^ 2) + qi ^ 2) := by
    rw [norm_sq_three]
    show ((√3)⁻¹ * ((2 + qr) * pr)) ^ 2 + ((√3)⁻¹ * ((2 + qr) * pi)) ^ 2
      + ((√3)⁻¹ * qi) ^ 2 = _
    ring
  rw [hn, h3, hp]
  linear_combination (1 / 3 : ℝ) * hq

/-- (T1) The first coordinate of the scaled trefoil on the sphere is `(√3/2) z²`. -/
theorem cA_curve (z : Circle) :
    cA (sig ((√3)⁻¹ • trefoilR3 z)) = ((√3 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 := by
  have hn := norm_sq_add_one z
  set qr := ((z ^ 3 : Circle) : ℂ).re
  have hqr : -1 ≤ qr :=
    (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))).1
  have hρ : (2 + qr) ≠ 0 := by linarith
  have hr0 : √3 ≠ 0 := by positivity
  have hr := sqrt3_sq
  rw [← Circle.coe_pow]
  apply Complex.ext
  · show (‖(√3)⁻¹ • trefoilR3 z‖ ^ 2 + 1)⁻¹
        * (2 * ((√3)⁻¹ * ((2 + qr) * ((z ^ 2 : Circle) : ℂ).re))) = _
    rw [hn]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    linear_combination -4 * ((z ^ 2 : Circle) : ℂ).re * hr
  · show (‖(√3)⁻¹ • trefoilR3 z‖ ^ 2 + 1)⁻¹
        * (2 * ((√3)⁻¹ * ((2 + qr) * ((z ^ 2 : Circle) : ℂ).im))) = _
    rw [hn]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    linear_combination -4 * ((z ^ 2 : Circle) : ℂ).im * hr

/-- (T2) The second coordinate of the scaled trefoil on the sphere is `(1/2) i conj u`. -/
theorem cB_curve (z : Circle) :
    cB (sig ((√3)⁻¹ • trefoilR3 z)) = ((1 / 2 : ℝ) : ℂ) * kap (u z) := by
  have hn := norm_sq_add_one z
  have hx2 : ((√3)⁻¹ • trefoilR3 z) 2 = (√3)⁻¹ * ((z ^ 3 : Circle) : ℂ).im := rfl
  simp only [cB, kap, u, M]
  rw [← Circle.coe_pow]
  set q := ((z ^ 3 : Circle) : ℂ) with hqdef
  set qr := q.re
  set qi := q.im
  have hq : qr ^ 2 + qi ^ 2 = 1 := by
    have := Circle.normSq_coe (z ^ 3)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hqr : -1 ≤ qr :=
    (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))).1
  have hρ : (2 * (2 + qr)) ≠ 0 := by intro h; linarith
  have hρ' : (2 + qr) ≠ 0 := by intro h; linarith
  have hr := sqrt3_sq
  have hr1 := one_lt_sqrt3_lt_two.1
  have hr0 : √3 ≠ 0 := by positivity
  have hm0 : m0 = 2 - √3 := rfl
  have hy2 : (sig ((√3)⁻¹ • trefoilR3 z) : EuclideanSpace ℝ (Fin 4)) 2
      * (2 * (2 + qr)) = √3 * qi := by
    rw [coord_two, hn, hx2]
    field_simp
    linear_combination -4 * qi * hr
  have hy3 : (sig ((√3)⁻¹ • trefoilR3 z) : EuclideanSpace ℝ (Fin 4)) 3
      * (2 * (2 + qr)) = 2 * (2 + qr) - 3 := by
    have hn' : ‖(√3)⁻¹ • trefoilR3 z‖ ^ 2 - 1 = 4 * (2 + qr) / 3 - 2 := by
      linarith
    rw [coord_three, hn', hn]
    field_simp
    ring
  set y2 := (sig ((√3)⁻¹ • trefoilR3 z) : EuclideanSpace ℝ (Fin 4)) 2
  set y3 := (sig ((√3)⁻¹ • trefoilR3 z) : EuclideanSpace ℝ (Fin 4)) 3
  simp only [map_div₀, map_sub, map_add, Complex.conj_ofReal, map_ofNat]
  have hD : (2 + (starRingEnd ℂ) q + ((√3 : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.conj_re, Complex.ofReal_re,
      Complex.zero_re] at this
    linarith
  have hm : ((m0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pin_m0.1.ne'
  have key : (⟨y2, y3⟩ : ℂ) * (2 * ((2 + (starRingEnd ℂ) q + ((√3 : ℝ) : ℂ)) * ((m0 : ℝ) : ℂ)))
      = Complex.I * (2 + (starRingEnd ℂ) q - ((√3 : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      rw [hm0]
      apply mul_left_cancel₀ hρ
      linear_combination 2 * (2 - √3) * (2 + qr + √3) * hy2 + 2 * (2 - √3) * qi * hy3
        + (4 - 2 * √3 - 2 * (2 + qr)) * qi * hr
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      rw [hm0]
      apply mul_left_cancel₀ hρ
      linear_combination 2 * (2 - √3) * (2 + qr + √3) * hy3 - 2 * (2 - √3) * qi * hy2
        - 2 * (2 - √3) * √3 * hq + (-2 * (2 + qr) ^ 2 + 4 * (2 + qr)) * hr
  push_cast
  field_simp
  linear_combination key

/-- Every point `z³` of the circle is `e^{is}` for some real `s`. -/
theorem exists_exp_eq (z : Circle) : ∃ s : ℝ, Complex.exp (s * Complex.I) = (z : ℂ) ^ 3 := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (z ^ 3)
  exact ⟨s, by rw [← Circle.coe_exp, hs, Circle.coe_pow]⟩

/-- (T3) The Möbius ratio divided by `2 − √3` has modulus one. -/
theorem norm_u (z) : ‖u z‖ = 1 := by
  obtain ⟨s, hs⟩ := exists_exp_eq z
  have h := pin_mobius_norm s
  rw [hs] at h
  have hm := pin_m0.1
  rw [u, norm_div, M, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_self hm.ne']

/-- (T3) The Blaschke factor of modulus `2 − √3` carries `u z` to `z³`. -/
theorem blaschke_u (z) : (u z - m0) / (1 - m0 * u z) = (z : ℂ) ^ 3 := by
  obtain ⟨s, hs⟩ := exists_exp_eq z
  have h := pin_blaschke s
  rw [hs] at h
  exact h

end TrefoilR3.Curve
