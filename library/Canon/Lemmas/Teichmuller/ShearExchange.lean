/-
The diagonal exchange of an ideal quadrilateral of the upper half-plane.
-/
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# The diagonal exchange of an ideal quadrilateral

For `t > 0` the standard ideal triangle, with vertices `-1`, `0`, `∞`, and the ideal triangle
with vertices `0`, `t`, `∞` make up an ideal quadrilateral of the upper half-plane, of which
their common side is a diagonal.  The other diagonal is the half-circle from `-1` to `t`, with
centre `(t - 1) / 2` and radius `(t + 1) / 2`.  It cuts the quadrilateral into the ideal triangle
with vertices `-1`, `0`, `t`, inside the half-circle, and the ideal triangle with vertices `-1`,
`t`, `∞`, outside it.

This file gives the Möbius transformations that carry these two triangles onto the standard
ideal triangle, and compares them, side by side of the quadrilateral, with those of the two
triangles that the first diagonal cuts.  They are used to test the shear parameters on the
exchange of a diagonal.

## Main definitions

* `Teichmuller.exchangeInner t`: the transformation `z ↦ (z - t) / (t (z + 1))`, which carries
  the points `-1`, `0`, `t`, `∞` to `∞`, `-1`, `0`, `1 / t`.
* `Teichmuller.exchangeOuter t`: the transformation `z ↦ -(t + 1) / (z + 1)`, which carries the
  points `-1`, `t`, `∞` to `∞`, `-1`, `0`.

## Main statements

* `Teichmuller.exchangeInner_smul_mem_standardTriangle_iff`,
  `Teichmuller.exchangeInner_smul_mem_shearedTriangle_iff`: the images of the two new triangles
  under `Teichmuller.exchangeInner t` are the standard triangle and the triangle with vertices
  `0`, `1 / t`, `∞`.
* `Teichmuller.exchangeOuter_smul_mem_iff`: the triangle that `Teichmuller.exchangeOuter t`
  carries onto the standard one.
* `Teichmuller.mem_shearedTriangle_mul_iff`: the multiplication by `c > 0` carries the triangle
  with vertices `0`, `s`, `∞` onto the one with vertices `0`, `c s`, `∞`.
* `Teichmuller.exchangeOuter_smul_coe_right`, `Teichmuller.exchangeOuter_smul_coe_left`,
  `Teichmuller.exchangeInner_smul_coe_right`, `Teichmuller.exchangeInner_smul_coe_left`: along
  each side of the quadrilateral, the normal form of the new triangle is that of the old one
  multiplied by `1 + t` or by `(1 + 1 / t)⁻¹`.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

namespace Teichmuller

/-! ### The other diagonal -/

/-- The Möbius transformation `z ↦ (z - t) / (t (z + 1))`, for `t > 0`: it carries the points
`-1`, `0`, `t`, `∞` of the circle at infinity to `∞`, `-1`, `0`, `1 / t`. -/
noncomputable def exchangeInner (t : ℝ) : SL(2, ℝ) :=
  trans (1 / t) * dil (Real.log ((t + 1) / t) / 2) * standardRotation

/-- The transformation `z ↦ (z - t) / (t (z + 1))`, in coordinates. -/
theorem exchangeInner_smul_coe {t : ℝ} (ht : 0 < t) (z : ℍ) :
    ((exchangeInner t • z : ℍ) : ℂ) = ((z : ℂ) - t) / (t * ((z : ℂ) + 1)) := by
  have e : Real.exp (2 * (Real.log ((t + 1) / t) / 2)) = (t + 1) / t := by
    rw [show 2 * (Real.log ((t + 1) / t) / 2) = Real.log ((t + 1) / t) by ring,
      Real.exp_log (by positivity)]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  rw [exchangeInner, mul_smul, mul_smul, trans_smul_coe, dil_smul_coe, standardRotation_smul_coe, e]
  push_cast
  field_simp
  ring

/-- The real part of the image of a point under `z ↦ (z - t) / (t (z + 1))`. -/
theorem exchangeInner_smul_re {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (exchangeInner t • z).re =
      (z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t) / (t * ((z.re + 1) ^ 2 + z.im ^ 2)) := by
  have hD : 0 < (z.re + 1) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)
  have hns : Complex.normSq ((t : ℂ) * ((z : ℂ) + 1)) = t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp
    ring
  have h := congrArg Complex.re (exchangeInner_smul_coe ht z)
  rw [coe_re, Complex.div_re, hns] at h
  rw [h]
  simp
  field_simp
  ring

/-- The squared modulus of the image of a point under `z ↦ (z - t) / (t (z + 1))`. -/
theorem exchangeInner_smul_normSq {t : ℝ} (ht : 0 < t) (z : ℍ) :
    Complex.normSq ((exchangeInner t • z : ℍ) : ℂ) =
      ((z.re - t) ^ 2 + z.im ^ 2) / (t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2)) := by
  have hns : Complex.normSq ((t : ℂ) * ((z : ℂ) + 1)) = t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp
    ring
  have hn : Complex.normSq ((z : ℂ) - t) = (z.re - t) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [exchangeInner_smul_coe ht, Complex.normSq_div, hns, hn]

/-- The half-circle from `-1` to `t` of the upper half-plane, in coordinates: the points inside
it, and the points outside it. -/
theorem norm_sub_div_two_le_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (‖(z : ℂ) - (t - 1) / 2‖ ≤ (t + 1) / 2 ↔ z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t ≤ 0) ∧
      ((t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖ ↔ 0 ≤ z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t) := by
  have hsq : ‖(z : ℂ) - (t - 1) / 2‖ ^ 2 =
      z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t + ((t + 1) / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  constructor
  · rw [← abs_of_nonneg (norm_nonneg ((z : ℂ) - (t - 1) / 2)),
      ← abs_of_pos (by positivity : 0 < (t + 1) / 2), ← sq_le_sq, hsq]
    constructor <;> intro h <;> linarith
  · rw [← abs_of_nonneg (norm_nonneg ((z : ℂ) - (t - 1) / 2)),
      ← abs_of_pos (by positivity : 0 < (t + 1) / 2), ← sq_le_sq, hsq]
    constructor <;> intro h <;> linarith

/-- The transformation `z ↦ (z - t) / (t (z + 1))` carries the ideal triangle with vertices `-1`,
`0`, `t`, and no other point, into the standard ideal triangle: this triangle is the part of the
ideal quadrilateral with vertices `-1`, `0`, `t`, `∞` inside the half-circle from `-1` to `t`. -/
theorem exchangeInner_smul_mem_standardTriangle_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    exchangeInner t • z ∈ standardTriangle ↔
      z ∈ standardTriangle ∪ shearedTriangle t ∧ ‖(z : ℂ) - (t - 1) / 2‖ ≤ (t + 1) / 2 := by
  have hD : 0 < (z.re + 1) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)
  have hD0 : 0 < t * ((z.re + 1) ^ 2 + z.im ^ 2) := mul_pos ht hD
  have h1 : -1 ≤ (exchangeInner t • z).re ↔ 0 ≤ z.re ^ 2 + z.im ^ 2 + z.re := by
    rw [exchangeInner_smul_re ht, le_div_iff₀ hD0]
    constructor <;> intro h <;> nlinarith
  have h2 : (exchangeInner t • z).re ≤ 0 ↔ z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t ≤ 0 := by
    rw [exchangeInner_smul_re ht, div_le_iff₀ hD0, zero_mul]
  have h3 : 0 ≤ Complex.normSq ((exchangeInner t • z : ℍ) : ℂ) + (exchangeInner t • z).re ↔
      t * z.re ≤ z.re ^ 2 + z.im ^ 2 := by
    have e : ((z.re - t) ^ 2 + z.im ^ 2) / (t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2)) +
        (z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t) / (t * ((z.re + 1) ^ 2 + z.im ^ 2)) =
        (1 + t) * (z.re ^ 2 + z.im ^ 2 - t * z.re) / (t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2)) := by
      field_simp
      ring
    rw [exchangeInner_smul_normSq ht, exchangeInner_smul_re ht, e, le_div_iff₀ (by positivity),
      zero_mul]
    constructor <;> intro h <;> nlinarith
  have hst : z ∈ standardTriangle ↔ -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.re ^ 2 + z.im ^ 2 + z.re := by
    rw [mem_standardTriangle_iff, Complex.normSq_apply, coe_re, coe_im]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by nlinarith⟩
  have hsh : z ∈ shearedTriangle t ↔ 0 ≤ z.re ∧ z.re ≤ t ∧ t * z.re ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [mem_shearedTriangle_iff ht, Complex.normSq_apply, coe_re, coe_im]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by nlinarith⟩
  rw [mem_standardTriangle_iff, h1, h2, h3, Set.mem_union, hst, hsh,
    (norm_sub_div_two_le_iff ht z).1]
  constructor
  · rintro ⟨a, b, c⟩
    have hx1 : -1 ≤ z.re := by nlinarith
    have hx2 : z.re ≤ t := by nlinarith
    refine ⟨?_, b⟩
    rcases le_total z.re 0 with h0 | h0
    · exact Or.inl ⟨hx1, h0, a⟩
    · exact Or.inr ⟨h0, hx2, c⟩
  · rintro ⟨⟨a, b, c⟩ | ⟨a, b, c⟩, d⟩
    · exact ⟨c, d, by nlinarith⟩
    · exact ⟨by nlinarith, d, c⟩

/-- The transformation `z ↦ (z - t) / (t (z + 1))` carries the ideal triangle with vertices `-1`,
`t`, `∞`, and no other point, into the ideal triangle with vertices `0`, `1 / t`, `∞`: this
triangle is the part of the ideal quadrilateral with vertices `-1`, `0`, `t`, `∞` outside the
half-circle from `-1` to `t`. -/
theorem exchangeInner_smul_mem_shearedTriangle_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    exchangeInner t • z ∈ shearedTriangle t⁻¹ ↔
      z ∈ standardTriangle ∪ shearedTriangle t ∧ (t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖ := by
  have hD : 0 < (z.re + 1) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)
  have hD0 : 0 < t * ((z.re + 1) ^ 2 + z.im ^ 2) := mul_pos ht hD
  have h4 : 0 ≤ (exchangeInner t • z).re ↔ 0 ≤ z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t := by
    rw [exchangeInner_smul_re ht, le_div_iff₀ hD0, zero_mul]
  have h5 : (exchangeInner t • z).re ≤ t⁻¹ ↔ -1 ≤ z.re := by
    rw [exchangeInner_smul_re ht, div_le_iff₀ hD0]
    have e : t⁻¹ * (t * ((z.re + 1) ^ 2 + z.im ^ 2)) = (z.re + 1) ^ 2 + z.im ^ 2 := by
      field_simp
    rw [e]
    constructor <;> intro h <;> nlinarith
  have h6 : t⁻¹ * (exchangeInner t • z).re ≤ Complex.normSq ((exchangeInner t • z : ℍ) : ℂ) ↔
      z.re ≤ t := by
    have e : ((z.re - t) ^ 2 + z.im ^ 2) / (t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2)) -
        t⁻¹ * ((z.re ^ 2 + z.im ^ 2 + (1 - t) * z.re - t) / (t * ((z.re + 1) ^ 2 + z.im ^ 2))) =
        (1 + t) * (t - z.re) / (t ^ 2 * ((z.re + 1) ^ 2 + z.im ^ 2)) := by
      field_simp
      ring
    rw [← sub_nonneg, exchangeInner_smul_normSq ht, exchangeInner_smul_re ht, e,
      le_div_iff₀ (by positivity), zero_mul]
    constructor <;> intro h <;> nlinarith
  have hst : z ∈ standardTriangle ↔ -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.re ^ 2 + z.im ^ 2 + z.re := by
    rw [mem_standardTriangle_iff, Complex.normSq_apply, coe_re, coe_im]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by nlinarith⟩
  have hsh : z ∈ shearedTriangle t ↔ 0 ≤ z.re ∧ z.re ≤ t ∧ t * z.re ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [mem_shearedTriangle_iff ht, Complex.normSq_apply, coe_re, coe_im]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by nlinarith⟩
  rw [mem_shearedTriangle_iff (inv_pos.2 ht), h4, h5, h6, Set.mem_union, hst, hsh,
    (norm_sub_div_two_le_iff ht z).2]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨?_, a⟩
    rcases le_total z.re 0 with h0 | h0
    · exact Or.inl ⟨b, h0, by nlinarith⟩
    · exact Or.inr ⟨h0, c, by nlinarith⟩
  · rintro ⟨⟨a, b, c⟩ | ⟨a, b, c⟩, d⟩
    · exact ⟨d, a, by linarith⟩
    · exact ⟨d, by linarith, b⟩

/-- The Möbius transformation `z ↦ -(t + 1) / (z + 1)`, for `t > 0`: it carries the ideal
triangle with vertices `-1`, `t`, `∞` onto the standard one, the vertices going to `∞`, `-1`,
`0`. -/
noncomputable def exchangeOuter (t : ℝ) : SL(2, ℝ) :=
  shearAffine t⁻¹ * exchangeInner t

/-- The transformation `z ↦ -(t + 1) / (z + 1)`, in coordinates. -/
theorem exchangeOuter_smul_coe {t : ℝ} (ht : 0 < t) (z : ℍ) :
    ((exchangeOuter t • z : ℍ) : ℂ) = -((t : ℂ) + 1) / ((z : ℂ) + 1) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  rw [exchangeOuter, mul_smul, shearAffine_smul_coe (inv_pos.2 ht), exchangeInner_smul_coe ht]
  push_cast
  field_simp
  ring

/-- The transformation `z ↦ -(t + 1) / (z + 1)` carries the ideal triangle with vertices `-1`,
`t`, `∞`, and no other point, into the standard ideal triangle. -/
theorem exchangeOuter_smul_mem_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    exchangeOuter t • z ∈ standardTriangle ↔
      z ∈ standardTriangle ∪ shearedTriangle t ∧ (t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖ := by
  rw [exchangeOuter, mul_smul, shearAffine_smul_mem_iff (inv_pos.2 ht),
    exchangeInner_smul_mem_shearedTriangle_iff ht]

/-! ### The sides of the quadrilateral -/

/-- The multiplication by `c > 0` carries the ideal triangle with vertices `0`, `s`, `∞` onto the
ideal triangle with vertices `0`, `c s`, `∞`. -/
theorem mem_shearedTriangle_mul_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) {w w' : ℍ}
    (h : (w' : ℂ) = c * (w : ℂ)) : w' ∈ shearedTriangle (c * s) ↔ w ∈ shearedTriangle s := by
  have hre : w'.re = c * w.re := by
    have := congrArg Complex.re h
    simpa using this
  have hn : Complex.normSq (w' : ℂ) = c ^ 2 * Complex.normSq (w : ℂ) := by
    rw [h, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  rw [mem_shearedTriangle_iff (mul_pos hc hs), mem_shearedTriangle_iff hs, hre, hn]
  have h1 : 0 ≤ c * w.re ↔ 0 ≤ w.re := by
    constructor <;> intro h0 <;> nlinarith
  have h2 : c * w.re ≤ c * s ↔ w.re ≤ s := by
    constructor <;> intro h0 <;> nlinarith
  have h3 : c * s * (c * w.re) ≤ c ^ 2 * Complex.normSq (w : ℂ) ↔
      s * w.re ≤ Complex.normSq (w : ℂ) := by
    have e : c ^ 2 * Complex.normSq (w : ℂ) - c * s * (c * w.re) =
        c ^ 2 * (Complex.normSq (w : ℂ) - s * w.re) := by
      ring
    rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  rw [h1, h2, h3]

/-- The square of the rotation of the standard triangle is `z ↦ -(z + 1) / z`. -/
theorem standardRotation_smul_smul_coe (z : ℍ) :
    ((standardRotation • standardRotation • z : ℍ) : ℂ) = -((z : ℂ) + 1) / (z : ℂ) := by
  have hz := UpperHalfPlane.ne_zero z
  have hz1 : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  have e : -1 / ((z : ℂ) + 1) + 1 = (z : ℂ) / ((z : ℂ) + 1) := by
    field_simp
    ring
  rw [standardRotation_smul_coe, standardRotation_smul_coe, e]
  field_simp

/-- The side from `t` to `∞`.  The transformation `z ↦ (z - t) / (t + 1)`, which puts the
triangle with vertices `-1`, `t`, `∞` in normal form with this side on the half-line from `0` to
`∞`, is `(1 + 1 / t)⁻¹` times the transformation `z ↦ z / t - 1`, which does so for the triangle
with vertices `0`, `t`, `∞`. -/
theorem exchangeOuter_smul_coe_right {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (((standardRotation * standardRotation * exchangeOuter t) • z : ℍ) : ℂ) =
      ((1 + t⁻¹)⁻¹ : ℝ) * ((shearAffine t • z : ℍ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht1 : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : t + 1 ≠ 0)
  have hz1 : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  rw [mul_smul, mul_smul, standardRotation_smul_smul_coe, exchangeOuter_smul_coe ht,
    shearAffine_smul_coe ht]
  push_cast
  field_simp
  ring

/-- The side from `∞` to `-1`.  The transformation `z ↦ -(t + 1) / (z + 1)`, which puts the
triangle with vertices `-1`, `t`, `∞` in normal form with this side on the half-line from `0` to
`∞`, is `1 + t` times the rotation `z ↦ -1 / (z + 1)`, which does so for the standard
triangle. -/
theorem exchangeOuter_smul_coe_left {t : ℝ} (ht : 0 < t) (z : ℍ) :
    ((exchangeOuter t • z : ℍ) : ℂ) = ((1 + t : ℝ) : ℂ) * ((standardRotation • z : ℍ) : ℂ) := by
  rw [exchangeOuter_smul_coe ht, standardRotation_smul_coe]
  push_cast
  ring

/-- The side from `0` to `t`.  The transformation `z ↦ (1 + t) z / (t - z)`, which puts the
triangle with vertices `-1`, `0`, `t` in normal form with this side on the half-line from `0` to
`∞`, is `1 + t` times the transformation `z ↦ z / (t - z)`, which does so for the triangle with
vertices `0`, `t`, `∞`. -/
theorem exchangeInner_smul_coe_right {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (((standardRotation * standardRotation * exchangeInner t) • z : ℍ) : ℂ) =
      ((1 + t : ℝ) : ℂ) *
        (((standardRotation * standardRotation * shearAffine t) • z : ℍ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz1 : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  have hzt : (z : ℂ) - t ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  rw [mul_smul, mul_smul, mul_smul, mul_smul, standardRotation_smul_smul_coe,
    standardRotation_smul_smul_coe, exchangeInner_smul_coe ht, shearAffine_smul_coe ht]
  push_cast
  field_simp
  ring

/-- The side from `-1` to `0`.  The transformation `z ↦ -t (z + 1) / ((t + 1) z)`, which puts
the triangle with vertices `-1`, `0`, `t` in normal form with this side on the half-line from `0`
to `∞`, is `(1 + 1 / t)⁻¹` times the rotation `z ↦ -(z + 1) / z`, which does so for the standard
triangle. -/
theorem exchangeInner_smul_coe_left {t : ℝ} (ht : 0 < t) (z : ℍ) :
    (((standardRotation * exchangeInner t) • z : ℍ) : ℂ) =
      ((1 + t⁻¹)⁻¹ : ℝ) * (((standardRotation * standardRotation) • z : ℍ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht1 : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : t + 1 ≠ 0)
  have hz := UpperHalfPlane.ne_zero z
  have hz1 : (z : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact z.im_pos.ne' this
  have e : ((z : ℂ) - t) / (t * ((z : ℂ) + 1)) + 1 =
      (z : ℂ) * ((t : ℂ) + 1) / (t * ((z : ℂ) + 1)) := by
    field_simp
    ring
  rw [mul_smul, mul_smul, standardRotation_smul_smul_coe, standardRotation_smul_coe,
    exchangeInner_smul_coe ht, e]
  push_cast
  field_simp

end Teichmuller
