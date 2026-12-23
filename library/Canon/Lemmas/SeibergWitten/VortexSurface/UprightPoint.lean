/-
Normal fields that belong to one-forms, at a point of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvePoint

/-!
# Products with normal fields in upright coordinates

The zeros of a normal section are a holomorphic curve, a part of the first complex line in suitable
coordinates. Let the first coordinate be the position in the plane of the time and of a unit vector
`v`, up to a factor. Then the products of normal vectors with the two-form `a ∧ v`, turned by a
right angle, are the values of the one-form `a`.

## Main results

* `SeibergWitten.VortexSurface.imQ_mul_imQ_cross`: the part of a vector that is orthogonal to `v`.
* `SeibergWitten.VortexSurface.IsCurvePoint.sqrt_mul_inner_cross`: products with normal vectors.
-/

open Complex SeibergWitten.LargeField
open scoped Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products of vectors that are orthogonal to a unit vector. -/
private theorem inner_mul_inner_sub {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {q x y : ℍ[ℝ]} (hq : q.re = 0)
    (hx : x.re = 0) (hy : y.re = 0) (hxv : ⟪imQ v, x⟫ = 0) (hyv : ⟪imQ v, y⟫ = 0) :
    ‖q‖ ^ 2 * ⟪x, y⟫ - ⟪q, y⟫ * ⟪x, q⟫ - ⟪imQ v * q, y⟫ * ⟪x, imQ v * q⟫ =
      ⟪imQ v, q⟫ ^ 2 * ⟪x, y⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hq, hx, hy, dotProduct,
    Fin.sum_univ_three] at hv hxv hyv ⊢
  generalize q.imI = a at *
  generalize q.imJ = b at *
  generalize q.imK = c at *
  generalize x.imI = x₁ at *
  generalize x.imJ = x₂ at *
  generalize x.imK = x₃ at *
  generalize y.imI = y₁ at *
  generalize y.imJ = y₂ at *
  generalize y.imK = y₃ at *
  generalize v 0 = v₁ at *
  generalize v 1 = v₂ at *
  generalize v 2 = v₃ at *
  linear_combination ((x₁ * a + x₂ * b + x₃ * c) * (a * y₁ + b * y₂ + c * y₃) -
      (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) * (a * a + b * b + c * c)) * hv +
    ((v₁ * y₁ + v₂ * y₂ + v₃ * y₃) * (a * a + b * b + c * c) -
      (v₁ * a + v₂ * b + v₃ * c) * (a * y₁ + b * y₂ + c * y₃)) * hxv -
    (x₁ * a + x₂ * b + x₃ * c) * (a * v₁ + b * v₂ + c * v₃) * hyv

/-- The part of a vector that is orthogonal to a unit vector. -/
theorem imQ_mul_imQ_cross {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (a : Fin 3 → ℝ) :
    imQ v * imQ (a ⨯₃ v) = imQ a - (a ⬝ᵥ v) • imQ v := by
  simp only [dotProduct, Fin.sum_univ_three] at hv
  ext <;> simp [cross_apply, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · ring
  · linear_combination a 0 * hv
  · linear_combination a 1 * hv
  · linear_combination a 2 * hv

namespace IsCurvePoint

variable {v n : Fin 3 → ℝ} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {M : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {K l : ℝ}
  (h : IsCurvePoint v n D M K) (hl : l ≠ 0) (h1 : ∀ a, (M a).re = l * a.1.im)
  (h2 : ∀ a, ⟪imQ v, M a⟫ = -(l * a.1.re))
include h hl h1 h2

/-- The curve is holomorphic in upright coordinates. -/
private theorem apply_I : M (I, 0) = imQ v * M (1, 0) := by
  obtain ⟨c, hc⟩ := h.surjective (imQ v * M (1, 0))
  have h3 : c.2 = 0 := h.injective_chartNormal (by
    rw [← h.apply_eq, hc, h.apply_imQ_mul, h.apply_tangent, mul_zero, neg_zero, map_zero])
  have h4 : c.1 = I := by
    have h5 := h1 c
    have h6 := h2 c
    have h9 (x : ℍ[ℝ]) : ⟪(1 : ℍ[ℝ]), x⟫ = x.re := by simp [Quaternion.inner_def]
    have h10 := inner_imQ_mul v 1 (M (1, 0))
    have h11 := inner_imQ_mul v 1 (imQ v * M (1, 0))
    rw [mul_one, h9, h2 (1, 0)] at h10
    rw [mul_one, ← mul_assoc, imQ_mul_self_of_dotProduct_self h.dotProduct_self, neg_one_mul, h9,
      Quaternion.re_neg, neg_neg, h1 (1, 0)] at h11
    rw [hc] at h5 h6
    rw [h11] at h6
    refine Complex.ext (mul_left_cancel₀ hl ?_) (mul_left_cancel₀ hl ?_)
    · rw [I_re, ← neg_inj, ← h6, one_im, mul_zero, neg_zero]
    · rw [I_im, ← h5, ← neg_inj, ← h10, one_re]
  rw [← hc]
  exact congrArg M (Prod.ext h4.symm h3.symm)

/-- **Products with the normal vector of a one-form** in upright coordinates. -/
theorem sqrt_mul_inner_cross (a : Fin 3 → ℝ) (b : ℂ) :
    √(‖M (1, 0)‖ ^ 2 * ‖M (I, 0)‖ ^ 2 - ⟪M (1, 0), M (I, 0)⟫ ^ 2) *
      ⟪D (imQ v * imQ (a ⨯₃ v)), D (M (0, b))⟫ = l ^ 2 * ⟪imQ a, M (0, b)⟫ := by
  have hv := h.dotProduct_self
  have hI := apply_I h hl h1 h2
  set q := M (1, 0) with hq
  set y := M (0, b) with hy
  obtain ⟨c, hc, hcb⟩ := h.exists_chartNormal_eq (h.imQ_mul y)
  have h3 : c.2 = b := h.injective_chartNormal (hcb.trans (h.apply_eq (0, b)))
  have h4 : D.adjoint (D y) = y + c.1.re • q + c.1.im • (imQ v * q) := by
    rw [← hc, ← hI, hq, hy, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine congrArg M (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [h3]
  have h5 : ⟪q, imQ v * q⟫ = 0 := by
    have h6 := inner_imQ_mul v q q
    rw [real_inner_comm] at h6
    linarith
  have h6 : ‖imQ v * q‖ = ‖q‖ := by rw [norm_mul, norm_imQ hv, one_mul]
  have h7 : ⟪q, D.adjoint (D y)⟫ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, h.apply_tangent, inner_zero_left]
  have h8 : ⟪imQ v * q, D.adjoint (D y)⟫ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, h.apply_imQ_mul, h.apply_tangent, mul_zero,
      neg_zero, inner_zero_left]
  rw [h4, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at h7 h8
  rw [real_inner_self_eq_norm_sq, h5, mul_zero, add_zero] at h7
  rw [real_inner_comm q, h5, mul_zero, add_zero, real_inner_self_eq_norm_sq, h6] at h8
  have hyv : ⟪imQ v, y⟫ = 0 := by simpa using h2 (0, b)
  have h9 := inner_mul_inner_sub hv (q := q) (x := imQ v * imQ (a ⨯₃ v)) (by simpa using h1 (1, 0))
    (by simp [imQ_mul_imQ_cross hv, imQ_re]) (by simpa using h1 (0, b)) (by
      rw [imQ_mul_imQ_cross hv, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_imQ hv]
      simp [Quaternion.inner_def, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring) hyv
  rw [h2 (1, 0), one_re, mul_one, neg_sq] at h9
  rw [hI, h6, h5, zero_pow two_ne_zero, sub_zero, ← sq, Real.sqrt_sq (by positivity),
    ← ContinuousLinearMap.adjoint_inner_right, h4, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  have h10 : ⟪imQ v * imQ (a ⨯₃ v), y⟫ = ⟪imQ a, y⟫ := by
    rw [imQ_mul_imQ_cross hv, inner_sub_left, real_inner_smul_left, hyv, mul_zero, sub_zero]
  rw [← h10]
  linear_combination h9 + ⟪imQ v * imQ (a ⨯₃ v), q⟫ * h7 +
    ⟪imQ v * imQ (a ⨯₃ v), imQ v * q⟫ * h8

end IsCurvePoint

end SeibergWitten.VortexSurface
