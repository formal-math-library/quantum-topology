/-
The tangent space at a point of a holomorphic curve, in coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalAlgebra

/-!
# Normal and conormal vectors of a curve in coordinates

The zeros of a normal section are a holomorphic curve. Let it be a part of the plane in coordinates
of the product. At a point of the curve the derivative of the section along the second coordinate
gives the normal vectors, and we find the conormal spinors from it.

## Main definitions

* `SeibergWitten.VortexSurface.IsCurvePoint`: coordinates at a point of a curve.
* `SeibergWitten.VortexSurface.chartNormal`, `SeibergWitten.VortexSurface.chartConormal`: the normal
  vectors and the conormal spinors.

## Main results

* `SeibergWitten.VortexSurface.IsCurvePoint.exists_chartConormal_eq`,
  `SeibergWitten.VortexSurface.IsCurvePoint.inner_chartConormal`: the conormal spinors.
* `SeibergWitten.VortexSurface.IsCurvePoint.sqrt_bounds`: the area of the tangent plane.
-/

open Complex Module SeibergWitten.LargeField
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- At a point of the curve where a section is zero, `D` is the derivative of the section, and `M`
is the differential of coordinates in which the curve is a part of the first complex line. -/
structure IsCurvePoint (v n : Fin 3 → ℝ) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (M : ℂ × ℂ →L[ℝ] ℍ[ℝ]) (K : ℝ) :
    Prop where
  dotProduct_self : v ⬝ᵥ v = 1
  dotProduct_direction : n ⬝ᵥ n = 1
  imQ_mul (h : ℍ[ℝ]) : imQ v * D h = D h * imQ n
  apply_imQ_mul (h : ℍ[ℝ]) : D (imQ v * h) = -(imQ v * D h)
  apply_adjoint (w : ℍ[ℝ]) (hw : imQ v * w = w * imQ n) : D (D.adjoint w) = w
  apply_tangent (a : ℂ) : D (M (a, 0)) = 0
  norm_le (a : ℂ × ℂ) : ‖a‖ ≤ K * ‖M a‖ ∧ ‖M a‖ ≤ K * ‖a‖

/-- The derivative of the section along the second coordinate. -/
def chartNormal (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (M : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : ℂ →L[ℝ] ℍ[ℝ] :=
  D.comp (M.comp (.inr ℝ ℂ ℂ))

/-- The conormal spinors, in terms of the normal vectors. -/
def chartConormal (v : Fin 3 → ℝ) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (M : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : ℂ →L[ℝ] ℍ[ℝ] :=
  (‖M (1, 0)‖ ^ 2)⁻¹ • (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (M (1, 0)) * imQ v)).comp
    (chartNormal D M)

private theorem inner_star_mul_left (x y z : ℍ[ℝ]) : ⟪y, star x * z⟫ = ⟪x * y, z⟫ := by
  simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- Products of vectors that are orthogonal for the complex structure. -/
private theorem imQ_mul_mul_star {v : Fin 3 → ℝ} {a b : ℍ[ℝ]} (h1 : ⟪a, b⟫ = 0)
    (h2 : ⟪a, imQ v * b⟫ = 0) : imQ v * (a * star b) = -(a * star b * imQ v) := by
  have h3 : star (a * star b) = -(a * star b) := Quaternion.star_eq_neg.2 h1
  have h4 : star (imQ v * (a * star b)) = a * star b * imQ v := by
    rw [star_mul, h3, star_imQ, neg_mul_neg]
  have h5 := Quaternion.self_add_star' (imQ v * (a * star b))
  have h6 : (a * star b * imQ v).re = 0 := by
    rw [Quaternion.inner_def, star_mul, star_imQ, mul_neg, mul_neg, Quaternion.re_neg,
      ← mul_assoc, neg_eq_zero] at h2
    exact h2
  have h7 : (imQ v * (a * star b)).re = 0 := by rw [← Quaternion.re_star, h4, h6]
  rw [h4, h7, mul_zero, Quaternion.coe_zero] at h5
  exact eq_neg_of_add_eq_zero_left h5

namespace IsCurvePoint

variable {v n : Fin 3 → ℝ} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {M : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {K : ℝ}
  (h : IsCurvePoint v n D M K)
include h

theorem norm_apply_one : ‖M (1, 0)‖ ≤ K ∧ 1 ≤ K * ‖M (1, 0)‖ := by
  have h1 := h.norm_le (1, 0)
  rw [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at h1
  exact ⟨h1.2, h1.1⟩

theorem apply_one_ne_zero : M (1, 0) ≠ 0 := fun h0 => by
  have h1 := h.norm_apply_one.2
  rw [h0, norm_zero, mul_zero] at h1
  linarith

theorem apply_eq (a : ℂ × ℂ) : D (M a) = chartNormal D M a.2 := by
  have h1 : a = (a.1, 0) + (0, a.2) := by simp
  conv_lhs => rw [h1, map_add, map_add, h.apply_tangent, zero_add]
  rfl

theorem mul_chartConormal (b : ℂ) :
    M (1, 0) * chartConormal v D M b = imQ v * chartNormal D M b := by
  have h1 : M (1, 0) * star (M (1, 0)) = ((‖M (1, 0)‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : chartConormal v D M b =
      (‖M (1, 0)‖ ^ 2)⁻¹ • (star (M (1, 0)) * imQ v * chartNormal D M b) := rfl
  rw [h2, mul_smul_comm, mul_assoc, ← mul_assoc, h1, Quaternion.coe_mul_eq_smul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h.apply_one_ne_zero)), one_smul]

theorem surjective : Function.Surjective M := by
  have h1 : Function.Injective (M : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ]) := (injective_iff_map_eq_zero _).2
    fun a ha => by
      have h2 := (h.norm_le a).1
      rwa [show M a = 0 from ha, norm_zero, mul_zero, norm_le_zero_iff] at h2
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1
  rw [Quaternion.finrank_eq_four, finrank_prod, Complex.finrank_real_complex]

theorem exists_chartNormal_eq {w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) :
    ∃ a : ℂ × ℂ, M a = D.adjoint w ∧ chartNormal D M a.2 = w := by
  obtain ⟨a, ha⟩ := h.surjective (D.adjoint w)
  exact ⟨a, ha, by rw [← h.apply_eq, ha, h.apply_adjoint w hw]⟩

theorem injective_chartNormal : Function.Injective (chartNormal D M) := by
  let k : ℂ →ₗ[ℝ] lineSpace v n :=
    LinearMap.codRestrict (lineSpace v n) (chartNormal D M : ℂ →ₗ[ℝ] ℍ[ℝ]) fun b => h.imQ_mul _
  have h1 : Function.Injective k := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 fun w => ?_
    · rw [finrank_lineSpace h.dotProduct_self h.dotProduct_direction, Complex.finrank_real_complex]
    · obtain ⟨a, -, ha⟩ := h.exists_chartNormal_eq w.2
      exact ⟨a.2, Subtype.ext ha⟩
  exact fun a b hab => h1 (Subtype.ext hab)

theorem norm_adjoint {w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) : ‖D.adjoint w‖ = ‖w‖ := by
  have h1 : ‖D.adjoint w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, h.apply_adjoint w hw,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The normal vectors have the size of their coordinates. -/
theorem norm_chartNormal (b : ℂ) :
    ‖b‖ ≤ K * ‖chartNormal D M b‖ ∧ ‖chartNormal D M b‖ ≤ K * ‖b‖ := by
  have hw : imQ v * chartNormal D M b = chartNormal D M b * imQ n := h.imQ_mul _
  obtain ⟨a, ha, hab⟩ := h.exists_chartNormal_eq hw
  have h1 := h.norm_adjoint hw
  constructor
  · have h2 := h.injective_chartNormal hab
    rw [← h1, ← ha, ← h2]
    exact (norm_snd_le a).trans (h.norm_le a).1
  · have h2 : ‖chartNormal D M b‖ ^ 2 ≤ ‖chartNormal D M b‖ * ‖M (0, b)‖ := by
      calc ‖chartNormal D M b‖ ^ 2 = ⟪D.adjoint (chartNormal D M b), M (0, b)⟫ := by
            rw [ContinuousLinearMap.adjoint_inner_left, ← real_inner_self_eq_norm_sq]
            rfl
        _ ≤ ‖D.adjoint (chartNormal D M b)‖ * ‖M (0, b)‖ := real_inner_le_norm _ _
        _ = _ := by rw [h1]
    have h3 : ‖M (0, b)‖ ≤ K * ‖b‖ := by
      have h4 := (h.norm_le (0, b)).2
      rwa [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg b)] at h4
    refine le_trans ?_ h3
    rcases (norm_nonneg (chartNormal D M b)).eq_or_lt with h4 | h4
    · rw [← h4]
      exact norm_nonneg _
    · rw [sq] at h2
      exact le_of_mul_le_mul_left h2 h4

private theorem imQ_mul_adjoint_mul_star (a : ℍ[ℝ]) : imQ v * (D.adjoint a * star (M (1, 0))) =
    -(D.adjoint a * star (M (1, 0)) * imQ v) := by
  refine imQ_mul_mul_star ?_ ?_
  · rw [ContinuousLinearMap.adjoint_inner_left, h.apply_tangent, inner_zero_right]
  · rw [ContinuousLinearMap.adjoint_inner_left, h.apply_imQ_mul, h.apply_tangent, mul_zero,
      neg_zero, inner_zero_right]

omit h in
private theorem adjoint_mul_eq (a w : ℍ[ℝ]) : D.adjoint a * star (M (1, 0)) * (M (1, 0) * w) =
    ‖M (1, 0)‖ ^ 2 • (D.adjoint a * w) := by
  rw [mul_assoc, ← mul_assoc (star (M (1, 0))), Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, Quaternion.coe_mul_eq_smul, mul_smul_comm, sq]

/-- **Conormal spinors** are values of `chartConormal`. -/
theorem exists_chartConormal_eq {w : ℍ[ℝ]} (hw : ∀ a b : ℍ[ℝ], imQ v * a = a * imQ n →
    imQ v * b = b * imQ n → ⟪w, star (D.adjoint a) * b⟫ = 0) : ∃ b, chartConormal v D M b = w := by
  have hv := h.dotProduct_self
  have hn := h.dotProduct_direction
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℍ[ℝ], imQ v * a = a * imQ n ∧ a ≠ 0 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v n
    exact ⟨_, imQ_mul_alphaPart hv hn, hq⟩
  have hq := h.imQ_mul_adjoint_mul_star a
  have h1 := adjoint_mul_eq (D := D) (M := M) a w
  have hq0 : D.adjoint a * star (M (1, 0)) ≠ 0 := by
    refine mul_ne_zero (norm_ne_zero_iff.1 ?_) (star_ne_zero.2 h.apply_one_ne_zero)
    rw [h.norm_adjoint ha]
    exact norm_ne_zero_iff.2 ha0
  generalize D.adjoint a * star (M (1, 0)) = q at hq h1 hq0
  have h2 : alphaPart v n (D.adjoint a * w) = 0 := by
    have h3 := hw a (alphaPart v n (D.adjoint a * w)) ha (imQ_mul_alphaPart hv hn)
    rw [inner_star_mul_left] at h3
    have h4 := congrArg (⟪·, alphaPart v n (D.adjoint a * w)⟫)
      (alphaPart_add_betaPart v n (D.adjoint a * w))
    simp only [inner_add_left, h3, real_inner_comm (alphaPart v n _) (betaPart v n _),
      inner_alphaPart_betaPart hv hn, add_zero] at h4
    exact inner_self_eq_zero.1 h4
  have h3 : imQ v * (M (1, 0) * w) = M (1, 0) * w * imQ n := by
    have h4 := imQ_mul_betaPart (φ := D.adjoint a * w) hv hn
    rw [← alphaPart_add_betaPart v n (D.adjoint a * w), h2, zero_add] at h1
    refine mul_left_cancel₀ hq0 ?_
    rw [← mul_assoc, ← mul_assoc q, h1, ← neg_neg (q * imQ v), ← hq, neg_mul, mul_assoc, h1,
      mul_smul_comm, h4, smul_mul_assoc, smul_neg, neg_neg]
  obtain ⟨b, -, hb⟩ := h.exists_chartNormal_eq (w := -(imQ v * (M (1, 0) * w))) (by
    rw [mul_neg, h3, neg_mul, ← mul_assoc, h3])
  refine ⟨b.2, mul_left_cancel₀ h.apply_one_ne_zero ?_⟩
  rw [h.mul_chartConormal, hb, mul_neg, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv,
    neg_one_mul, neg_neg]

/-- The values of `chartConormal` are conormal. -/
theorem inner_chartConormal (c : ℂ) (a : ℍ[ℝ]) {b : ℍ[ℝ]} (hb : imQ v * b = b * imQ n) :
    ⟪chartConormal v D M c, star (D.adjoint a) * b⟫ = 0 := by
  have hv := h.dotProduct_self
  have hq := h.imQ_mul_adjoint_mul_star a
  have h1 := adjoint_mul_eq (D := D) (M := M) a (chartConormal v D M c)
  rw [h.mul_chartConormal] at h1
  have h2 : imQ v * (‖M (1, 0)‖ ^ 2 • (D.adjoint a * chartConormal v D M c)) =
      -(‖M (1, 0)‖ ^ 2 • (D.adjoint a * chartConormal v D M c) * imQ n) := by
    have h3 : imQ v * chartNormal D M c = chartNormal D M c * imQ n := h.imQ_mul _
    rw [← h1, ← mul_assoc, hq, neg_mul, mul_assoc _ (imQ v), h3, ← mul_assoc (imQ v), h3]
    simp only [mul_assoc]
  have h3 := inner_imQ_mul v (‖M (1, 0)‖ ^ 2 • (D.adjoint a * chartConormal v D M c)) (imQ v * b)
  rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul, inner_neg_right, neg_neg, h2,
    hb, inner_neg_left, inner_mul_imQ_mul_imQ h.dotProduct_direction, real_inner_smul_left] at h3
  rw [inner_star_mul_left]
  have h4 : 0 < ‖M (1, 0)‖ ^ 2 := pow_pos (norm_pos_iff.2 h.apply_one_ne_zero) 2
  nlinarith

theorem inner_chartConormal_star (b : ℂ) (w : ℍ[ℝ]) :
    ⟪chartConormal v D M b, star (M (1, 0)) * w⟫ = ⟪imQ v * chartNormal D M b, w⟫ := by
  rw [inner_star_mul_left, h.mul_chartConormal]

/-- The conormal spinors have the size of their coordinates. -/
theorem norm_chartConormal (b : ℂ) :
    ‖b‖ ≤ K ^ 2 * ‖chartConormal v D M b‖ ∧ ‖chartConormal v D M b‖ ≤ K ^ 2 * ‖b‖ := by
  obtain ⟨h1, h2⟩ := h.norm_apply_one
  have h3 := congrArg norm (h.mul_chartConormal b)
  rw [norm_mul, norm_mul, norm_imQ h.dotProduct_self, one_mul] at h3
  obtain ⟨h4, h5⟩ := h.norm_chartNormal b
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have h6 := norm_nonneg (chartConormal v D M b)
  constructor
  · calc ‖b‖ ≤ K * (‖M (1, 0)‖ * ‖chartConormal v D M b‖) := by rwa [h3]
      _ ≤ K * (K * ‖chartConormal v D M b‖) := by gcongr
      _ = _ := by ring
  · calc ‖chartConormal v D M b‖ ≤ K * ‖M (1, 0)‖ * ‖chartConormal v D M b‖ :=
          le_mul_of_one_le_left h6 h2
      _ = K * ‖chartNormal D M b‖ := by rw [← h3]; ring
      _ ≤ K * (K * ‖b‖) := by gcongr
      _ = _ := by ring

/-- **The area of the tangent plane** in the coordinates. -/
theorem sqrt_bounds :
    1 ≤ K ^ 2 * √(‖M (1, 0)‖ ^ 2 * ‖M (I, 0)‖ ^ 2 - ⟪M (1, 0), M (I, 0)⟫ ^ 2) ∧
      √(‖M (1, 0)‖ ^ 2 * ‖M (I, 0)‖ ^ 2 - ⟪M (1, 0), M (I, 0)⟫ ^ 2) ≤ K ^ 2 := by
  obtain ⟨h1, h2⟩ := h.norm_apply_one
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have h3 := norm_pos_iff.2 h.apply_one_ne_zero
  constructor
  · set c := ⟪M (1, 0), M (I, 0)⟫ / ‖M (1, 0)‖ ^ 2 with hc
    have h4 : ‖M (1, 0)‖ ^ 2 * ‖M (I, 0)‖ ^ 2 - ⟪M (1, 0), M (I, 0)⟫ ^ 2 =
        (‖M (1, 0)‖ * ‖M (I, 0) - c • M (1, 0)‖) ^ 2 := by
      rw [mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        real_inner_comm (M (1, 0)) (M (I, 0)), mul_pow, Real.norm_eq_abs, sq_abs, hc]
      field_simp
      ring
    have h5 : M (I, 0) - c • M (1, 0) = M (I - c, 0) := by
      rw [← map_smul, ← map_sub]
      simp
    have h6 : 1 ≤ K * ‖M (I - c, 0)‖ := by
      have h7 := (h.norm_le (I - c, 0)).1
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h7
      refine le_trans ?_ h7
      have h8 := Complex.abs_im_le_norm (I - c)
      simpa using h8
    rw [h4, Real.sqrt_sq (by positivity), h5]
    nlinarith [mul_le_mul h2 h6 zero_le_one (zero_le_one.trans h2)]
  · have h4 := (h.norm_le (I, 0)).2
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_I, mul_one] at h4
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by positivity) (by positivity)
    nlinarith [sq_nonneg ⟪M (1, 0), M (I, 0)⟫]

end IsCurvePoint

end SeibergWitten.VortexSurface
