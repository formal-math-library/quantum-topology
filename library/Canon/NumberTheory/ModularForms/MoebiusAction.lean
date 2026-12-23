/-
The Möbius action of `SL(2, ℝ)` on the upper half-plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Möbius action of `SL(2, ℝ)` on the upper half-plane

The upper half-plane `ℍ` is Mathlib's `UpperHalfPlane`, the complex numbers of positive imaginary
part, and `SL(2, ℝ)` is `Matrix.SpecialLinearGroup (Fin 2) ℝ`.

## Main definition

* `UpperHalfPlane.sl2Moebius γ z`: the point `(a z + b) / (c z + d)` of `ℍ`, for
  `γ = (a b; c d)` in `SL(2, ℝ)` and `z` in `ℍ`.
-/

open scoped MatrixGroups

namespace UpperHalfPlane

/-- For real numbers `a, b, c, d` with `a d - b c > 0` and a complex number `z` of positive
imaginary part, the quotient `(a z + b) / (c z + d)` has positive imaginary part: it equals
`(a d - b c) Im z / |c z + d|²`, and `c z + d` does not vanish. -/
theorem im_linearFraction_pos {a b c d : ℝ} (h : 0 < a * d - b * c) (z : UpperHalfPlane) :
    0 < (((a : ℂ) * (z : ℂ) + b) / ((c : ℂ) * (z : ℂ) + d)).im := by
  have hy : 0 < (z : ℂ).im := z.im_pos
  have hq : 0 < Complex.normSq ((c : ℂ) * (z : ℂ) + d) := by
    rw [Complex.normSq_pos]
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
      Complex.zero_re] at him hre
    have hc : c = 0 := by
      rcases mul_eq_zero.mp him with hc | hc
      · exact hc
      · exact absurd hc hy.ne'
    subst hc
    have hd : d = 0 := by simpa using hre
    subst hd
    simp at h
  have key : (((a : ℂ) * (z : ℂ) + b) / ((c : ℂ) * (z : ℂ) + d)).im =
      (a * d - b * c) * (z : ℂ).im / Complex.normSq ((c : ℂ) * (z : ℂ) + d) := by
    rw [Complex.div_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_re, Complex.mul_re, sub_zero]
    field_simp
    ring
  rw [key]
  positivity

/-- The Möbius action of `SL(2, ℝ)` on the upper half-plane `ℍ = {z ∈ ℂ : Im z > 0}`: a real
matrix `γ = (a b; c d)` of determinant `1` sends a point `z` of `ℍ` to the point
`γ z = (a z + b) / (c z + d)`, where `a = γ 0 0`, `b = γ 0 1`, `c = γ 1 0` and `d = γ 1 1`.
The denominator `c z + d` does not vanish on `ℍ`, and the value is again a point of `ℍ`, because
its imaginary part is `Im z / |c z + d|²`.

See more: zagier-elliptic-modular-forms-123 p.3
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.25.
See more: Steiner, Near counterexamples to Weil's converse theorem, arXiv:1606.06923, §1; Michor, Topics
in Differential Geometry -/
noncomputable def sl2Moebius (γ : SL(2, ℝ)) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨((γ.1 0 0 : ℝ) * (z : ℂ) + (γ.1 0 1 : ℝ)) / ((γ.1 1 0 : ℝ) * (z : ℂ) + (γ.1 1 1 : ℝ)),
    im_linearFraction_pos
      (by have h := γ.det_coe; rw [Matrix.det_fin_two] at h; linarith) z⟩

end UpperHalfPlane
