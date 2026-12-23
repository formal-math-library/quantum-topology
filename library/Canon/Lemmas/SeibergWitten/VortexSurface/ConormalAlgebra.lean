/-
The algebra of the linearised equation of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Conormal spinors

At a zero of a section of the line bundle `v σ = σ n` with complex linear derivative, the symbol of
the Dirac operator takes linear maps of a certain type to conormal spinors.

## Main results

* `SeibergWitten.VortexSurface.inner_sum_star_unit_mul_eq_zero`: conormal spinors.
* `SeibergWitten.VortexSurface.apply_imQ_mul`: the derivatives of sections with small Dirac operator
  are complex linear.
-/

open Matrix MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem inner_mul_mul_right (x y a : ℍ[ℝ]) : ⟪x * a, y * a⟫ = ‖a‖ ^ 2 * ⟪x, y⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- Orthonormal bases that are complex for left multiplication by a unit vector. -/
private theorem exists_orthonormalBasis {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {a : ℍ[ℝ]}
    (ha : ‖a‖ = 1) : ∃ (b : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ]) (c : ℍ[ℝ]), imQ v * c = -(c * imQ v) ∧
      b = ![a, imQ v * a, c * a, imQ v * (c * a)] := by
  have hv' : -v ⬝ᵥ -v = 1 := by simpa
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v (-v)
  set c := ‖alphaPart v (-v) q‖⁻¹ • alphaPart v (-v) q
  have hc1 : ‖c‖ = 1 := norm_smul_inv_norm hq
  have hc : imQ v * c = -(c * imQ v) := by
    rw [mul_smul_comm, imQ_mul_alphaPart hv hv', smul_mul_assoc, ← smul_neg]
    congr 1
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have hv1 := norm_imQ hv
  have hv2 := imQ_mul_self_of_dotProduct_self hv
  have h1 : ⟪(1 : ℍ[ℝ]), imQ v⟫ = 0 := by simp [Quaternion.inner_def, imQ_re]
  have hI := congrArg (·.imI) hc
  have hJ := congrArg (·.imJ) hc
  have hK := congrArg (·.imK) hc
  have hR := congrArg (·.re) hc
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK] at hI hJ hK hR
  have hv3 := hv
  simp only [dotProduct, Fin.sum_univ_three] at hv3
  have h2 : ⟪(1 : ℍ[ℝ]), c⟫ = 0 := by
    simp only [Quaternion.inner_def, one_mul, Quaternion.re_star]
    linear_combination -c.re * hv3 + 1 / 2 * (v 0 * hI + v 1 * hJ + v 2 * hK)
  have h3 : ⟪imQ v, c⟫ = 0 := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination -1 / 2 * hR
  have h4 (x y : ℍ[ℝ]) : ⟪imQ v * x, y⟫ = -⟪x, imQ v * y⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h5 (x y : ℍ[ℝ]) : ⟪imQ v * x, imQ v * y⟫ = ⟪x, y⟫ := by
    rw [h4, ← mul_assoc, hv2, neg_one_mul, inner_neg_right, neg_neg]
  have h6 : ⟪imQ v * c, 1⟫ = 0 := by rw [h4, mul_one, real_inner_comm, h3, neg_zero]
  have h7 : ⟪imQ v * c, c⟫ = 0 := by
    have h8 := inner_mul_mul_right (imQ v) 1 c
    rwa [one_mul, real_inner_comm _ (imQ v), h1, mul_zero] at h8
  have h : Orthonormal ℝ ![a, imQ v * a, c * a, imQ v * (c * a)] := by
    have h8 : ![a, imQ v * a, c * a, imQ v * (c * a)] = fun i => ![1, imQ v, c, imQ v * c] i * a :=
      funext fun i => by fin_cases i <;> simp [mul_assoc]
    have h9 : ⟪imQ v * c, imQ v⟫ = 0 := by
      have h10 := h5 c 1
      rwa [mul_one, real_inner_comm _ c, h2] at h10
    rw [h8, orthonormal_iff_ite]
    intro i j
    rw [inner_mul_mul_right, ha, one_pow, one_mul]
    have h14 (x y : ℍ[ℝ]) (h : ⟪x, y⟫ = 0) : ⟪y, x⟫ = 0 := by rwa [real_inner_comm]
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, h6, h7, h9, hv1, hc1, h14 _ _ h1, h14 _ _ h2, h14 _ _ h3, h14 _ _ h6,
        h14 _ _ h7, h14 _ _ h9]
  refine ⟨OrthonormalBasis.mk h ?_, c, hc, OrthonormalBasis.coe_mk _ _⟩
  exact (h.linearIndependent.span_eq_top_of_card_eq_finrank (by
    simp [Quaternion.finrank_eq_four])).ge

variable {v n : Fin 3 → ℝ} {a b : ℍ[ℝ]}

/-- The line bundle has complex rank one. -/
theorem eq_inner_smul_add (hn : n ⬝ᵥ n = 1) (ha : imQ v * a = a * imQ n)
    (hb : imQ v * b = b * imQ n) (h1 : ‖a‖ = 1) :
    b = ⟪a, b⟫ • a + ⟪imQ v * a, b⟫ • (imQ v * a) := by
  have h := spinorSMul_spinorQuotient hn ha hb h1
  rw [spinorSMul, spinorQuotient, neg_smul, sub_neg_eq_add, mul_add, mul_smul_comm, ← ha,
    Quaternion.mul_coe_eq_smul] at h
  exact h.symm

private theorem inner_eq_zero (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (ha : imQ v * a = a * imQ n)
    (hb : imQ v * b = -(b * imQ n)) : ⟪a, b⟫ = 0 := by
  have h1 : ⟪imQ v * a, imQ v * b⟫ = ⟪a, b⟫ := by
    rw [inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul,
      inner_neg_right, neg_neg]
  rw [ha, hb, inner_neg_right, inner_mul_imQ_mul_imQ hn] at h1
  linarith

/-- **Conormal values**: the symbol of the Dirac operator takes `L` to a conormal spinor, if `L` has
values in the line bundle on tangent vectors of the curve, and is a rotation on normal vectors. -/
theorem inner_sum_star_unit_mul_eq_zero {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {A L N : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hA : ∀ h, imQ v * A h = A h * imQ n)
    (hAv : ∀ h, A (imQ v * h) = -(imQ v * A h)) (hN : ∀ a h, ⟪N a, h⟫ = ⟪a, A h⟫)
    (hN1 : ∀ a, imQ v * a = a * imQ n → ‖N a‖ = ‖a‖)
    (hL : ∀ h, A h = 0 → imQ v * L h = L h * imQ n)
    (hL0 : ∀ a, imQ v * a = a * imQ n → ⟪L (N a), a⟫ = 0) {a b : ℍ[ℝ]}
    (ha : imQ v * a = a * imQ n) (hb : imQ v * b = b * imQ n) :
    ⟪∑ k, star (unit k) * L (unit k), star (N a) * b⟫ = 0 := by
  have hv2 := imQ_mul_self_of_dotProduct_self hv
  have hstar (x y z : ℍ[ℝ]) : ⟪star x * y, z⟫ = ⟪y, x * z⟫ := by
    simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  have hva {x : ℍ[ℝ]} (hx : imQ v * x = x * imQ n) : imQ v * (imQ v * x) = imQ v * x * imQ n := by
    rw [mul_assoc, ← hx]
  have hNv (x : ℍ[ℝ]) : N (imQ v * x) = -(imQ v * N x) := ext_inner_right ℝ fun h => by
    rw [hN, inner_neg_left, inner_imQ_mul, inner_imQ_mul, neg_neg, hN, hAv, inner_neg_right]
  -- one may assume that `a` has length one
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  wlog h1 : ‖a‖ = 1 generalizing a
  · have h2 := this (a := ‖a‖⁻¹ • a) (by rw [mul_smul_comm, ha, smul_mul_assoc])
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 ha0)) ha0) (norm_smul_inv_norm ha0)
    rw [map_smul, Quaternion.star_smul, smul_mul_assoc, real_inner_smul_right] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 ha0))
  obtain ⟨f, c, hc, hf⟩ := exists_orthonormalBasis hv ((hN1 a ha).trans h1)
  have h2 (g : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ]) : ∑ k, ⟪L (g k), g k * (star (N a) * b)⟫ =
      LinearMap.trace ℝ ℍ[ℝ] (LinearMap.mulRight ℝ (star (star (N a) * b)) ∘ₗ L.toLinearMap) := by
    rw [LinearMap.trace_eq_sum_inner _ g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe]
    rw [real_inner_comm, Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have h3 (x : ℍ[ℝ]) : x * N a * (star (N a) * b) = x * b := by
    rw [← mul_assoc, mul_assoc x, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hN1 a ha, h1]
    simp
  have h4 : ∑ k, ⟪L (unit k), unit k * (star (N a) * b)⟫ =
      ⟪L (N a), b⟫ + ⟪L (imQ v * N a), imQ v * b⟫ + ⟪L (c * N a), c * b⟫ +
        ⟪L (imQ v * (c * N a)), imQ v * (c * b)⟫ := by
    have h5 := h3 1
    rw [one_mul, one_mul] at h5
    have h6 : imQ v * (c * N a) * (star (N a) * b) = imQ v * (c * b) := by
      rw [← mul_assoc (imQ v) c, h3, mul_assoc]
    simp only [← unitBasis_apply]
    rw [h2, ← h2 f, hf, Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    rw [h5, h3, h3, h6]
  simp only [sum_inner, hstar]
  have h5 : A (c * N a) = 0 := by
    have h02 : ⟪N a, c * N a⟫ = 0 := by
      simpa [hf] using f.orthonormal.2 (show (0 : Fin 4) ≠ 2 by decide)
    have h12 : ⟪imQ v * N a, c * N a⟫ = 0 := by
      simpa [hf] using f.orthonormal.2 (show (1 : Fin 4) ≠ 2 by decide)
    rw [eq_inner_smul_add hn ha (hA _) h1, ← hN, ← hN, hNv, inner_neg_left, h02, h12]
    simp
  have h6 : A (imQ v * (c * N a)) = 0 := by rw [hAv, h5, mul_zero, neg_zero]
  have h7 : imQ v * (c * b) = -(c * b * imQ n) := by
    rw [← mul_assoc, hc, neg_mul, mul_assoc, hb, mul_assoc]
  have h8 : imQ v * (imQ v * (c * b)) = -(imQ v * (c * b) * imQ n) := by
    rw [mul_assoc (imQ v) (c * b), ← mul_neg, ← h7]
  rw [h4, inner_eq_zero hv hn (hL _ h5) h7, inner_eq_zero hv hn (hL _ h6) h8]
  have h9 := hL0 a ha
  have h10 := hL0 _ (hva ha)
  have h11 := hL0 (a + imQ v * a) (by rw [mul_add, add_mul, hva ha, ha])
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, h9, h10] at h11
  rw [hNv, map_neg, inner_neg_left] at h10 h11
  have h12 : imQ v * (imQ v * a) = -a := by rw [← mul_assoc, hv2, neg_one_mul]
  rw [eq_inner_smul_add hn ha hb h1, mul_add, mul_smul_comm, mul_smul_comm, h12]
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, h9]
  linear_combination ⟪imQ v * a, b⟫ * h11 - ⟪a, b⟫ * h10

/-- Maps to the line bundle are complex linear if the symbol of the Dirac operator kills them. -/
theorem apply_imQ_mul {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {A : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hA : ∀ h, imQ v * A h = A h * imQ n) (h0 : ∑ k, star (unit k) * A (unit k) = 0) (h : ℍ[ℝ]) :
    A (imQ v * h) = -(imQ v * A h) := by
  obtain ⟨a, ha, ha1⟩ : ∃ a : ℍ[ℝ], imQ v * a = a * imQ n ∧ ‖a‖ = 1 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v n
    exact ⟨‖alphaPart v n q‖⁻¹ • alphaPart v n q, by
      rw [mul_smul_comm, imQ_mul_alphaPart hv hn, smul_mul_assoc], norm_smul_inv_norm hq⟩
  have hv2 := imQ_mul_self_of_dotProduct_self hv
  set M := A.adjoint
  have h1 (x : ℍ[ℝ]) : A x = ⟪M a, x⟫ • a + ⟪M (imQ v * a), x⟫ • (imQ v * a) := by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact eq_inner_smul_add hn ha (hA x) ha1
  have h2 (x : ℍ[ℝ]) : ∑ k, ⟪x, unit k⟫ • star (unit k) = star x := by
    conv_rhs => rw [← sum_inner_unit_smul x, star_sum]
    simp only [Quaternion.star_smul, real_inner_comm]
  have h3 : star (M a) * a + star (M (imQ v * a)) * (imQ v * a) = 0 := by
    rw [← h0, ← h2 (M a), ← h2 (M (imQ v * a))]
    simp only [h1, mul_add, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_add_distrib]
  have h4 : M a = imQ v * M (imQ v * a) := by
    have h5 : a * star a = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ha1]
      simp
    have h6 := congrArg (fun x => star (x * star a)) h3
    simp only [add_mul, mul_assoc, h5, mul_one, zero_mul, star_zero, star_add, star_mul, star_star,
      star_imQ] at h6
    rwa [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h6
  have h5 : imQ v * M a = -M (imQ v * a) := by rw [h4, ← mul_assoc, hv2, neg_one_mul]
  have h6 : imQ v * M (imQ v * a) = M a := h4.symm
  have h7 (x : ℍ[ℝ]) : ⟪x, imQ v * h⟫ = -⟪imQ v * x, h⟫ := by rw [inner_imQ_mul, neg_neg]
  rw [h1, h1 h, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (imQ v) (imQ v), hv2, h7, h7,
    h5, h6, inner_neg_left, neg_one_mul]
  module

end SeibergWitten.VortexSurface
