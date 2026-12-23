import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Knot
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# The polynomial of a Seifert matrix

If the skew-symmetric part `S - Sᵀ` of an integer matrix is unimodular, its determinant is one and
the size is even. The determinant of `t^(1/2) S - t^(-1/2) Sᵀ` is then a Laurent polynomial in `t`
that is symmetric and has value one at `t = 1`, and it spans the ideal of the
transposed matrix `S - T⁻¹ Sᵀ` of a presentation by sheets.
-/

noncomputable section

open Matrix Submodule LaurentPolynomial
open scoped LaurentPolynomial

namespace Canon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real skew-symmetric matrix has a non-negative determinant. -/
theorem det_nonneg_of_transpose_eq_neg {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) : 0 ≤ A.det := by
  have hne : ∀ u : ℝ, (1 + u • A).det ≠ 0 := fun u h => by
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h
    have hskew : v ⬝ᵥ A *ᵥ v = 0 := by
      have h1 : v ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ v) := by
        conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, dotProduct_comm,
          dotProduct_neg]
      linarith
    have h2 : v ⬝ᵥ (1 + u • A) *ᵥ v = 0 := by rw [hv0, dotProduct_zero]
    rw [add_mulVec, one_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hskew, smul_zero,
      add_zero] at h2
    exact hv (dotProduct_self_eq_zero.1 h2)
  have hc : Continuous fun u : ℝ => (1 + u • A).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hpos : ∀ u : ℝ, 0 < (1 + u • A).det := fun u => by
    by_contra h
    obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := u) (b := 0) hc.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc ((1 + u • A).det) ((1 + (0 : ℝ) • A).det) by
        rw [zero_smul, add_zero, det_one]
        exact Set.mem_uIcc_of_le (not_lt.1 h) zero_le_one)
    exact hne w hw
  have hc' : Continuous fun x : ℝ => (A + x • (1 : Matrix ι ι ℝ)).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hx : ∀ x : ℝ, 0 < x → 0 ≤ (A + x • (1 : Matrix ι ι ℝ)).det := fun x hx => by
    rw [show A + x • (1 : Matrix ι ι ℝ) = x • (1 + x⁻¹ • A) by
      rw [smul_add, smul_inv_smul₀ hx.ne', add_comm], det_smul]
    exact mul_nonneg (pow_nonneg hx.le _) (hpos _).le
  have hlim := hc'.tendsto 0
  rw [zero_smul, add_zero] at hlim
  exact ge_of_tendsto (hlim.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun x h => hx x h)

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}

/-- The determinant of a unimodular skew-symmetric part is one. -/
theorem det_sub_transpose_eq_one (h : IsUnit (S - Sᵀ).det) : (S - Sᵀ).det = 1 := by
  have hskew : ((S - Sᵀ).map (Int.cast : ℤ → ℝ))ᵀ = -((S - Sᵀ).map (Int.cast : ℤ → ℝ)) := by
    ext i j
    simp
  have h0 := det_nonneg_of_transpose_eq_neg hskew
  rw [show ((S - Sᵀ).map (Int.cast : ℤ → ℝ)).det = ((S - Sᵀ).det : ℝ) from
    ((Int.castRingHom ℝ).map_det _).symm] at h0
  rcases Int.isUnit_iff.1 h with h1 | h1
  · exact h1
  · rw [h1] at h0
    norm_num at h0

/-- A unimodular skew-symmetric part forces an even size. -/
theorem even_of_isUnit_det_sub_transpose (h : IsUnit (S - Sᵀ).det) : Even n := by
  have h1 := det_sub_transpose_eq_one h
  have h2 : (S - Sᵀ)ᵀ.det = (-(S - Sᵀ)).det := by
    congr 1
    rw [transpose_sub, transpose_transpose, neg_sub]
  rw [det_transpose, det_neg, Fintype.card_fin, h1, mul_one] at h2
  exact neg_one_pow_eq_one_iff_even (by norm_num) |>.1 h2.symm

/-- The matrix `t S - Sᵀ` over the Laurent polynomials. -/
abbrev seifertPencil (S : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹] :=
  (T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) - Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])

/-- Doubling the exponents is the substitution `t = T²`. -/
lemma mapDomain_two_mul_eq_sqVar (p : ℤ[T;T⁻¹]) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p = sqVar p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, hp, hq]
  | C_mul_T m a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T,
      single_eq_C_mul_T, map_mul, sqVar_T, eq_intCast, map_intCast]

/-- The polynomial of a Seifert matrix with unimodular skew part: symmetric, one at `t = 1`, a
unit multiple of `det (t S - Sᵀ)`, and `det (t^(1/2) S - t^(-1/2) Sᵀ)` at `t = T²`. -/
theorem exists_normalized_seifertPolynomial (h : IsUnit (S - Sᵀ).det) :
    ∃ Δ : ℤ[T;T⁻¹], invert Δ = Δ ∧ eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1 ∧
      Ideal.span {Δ} = Ideal.span {(seifertPencil S).det} ∧
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
        ((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
          (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])).det := by
  obtain ⟨k, hk⟩ := even_of_isUnit_det_sub_transpose h
  set D := ((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
      (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])).det with hD
  set Δ := T (-(k : ℤ)) * (seifertPencil S).det with hΔ
  have hmap : sqVar Δ = D := by
    have e : sqVar.mapMatrix (seifertPencil S) = (T 1 : ℤ[T;T⁻¹]) •
        ((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
          (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, transpose_apply, map_sub, map_mul, sqVar_T, eq_intCast, map_intCast]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
      norm_num
    rw [hΔ, map_mul, sqVar.map_det, e, det_smul, Fintype.card_fin, ← hD, sqVar_T, T_pow,
      ← mul_assoc, ← T_add, hk, show 2 * -(k : ℤ) + ((k + k : ℕ) : ℤ) * 1 = 0 by push_cast; ring,
      T_zero, one_mul]
  have hinvD : invert D = D := by
    rw [hD, AlgEquiv.map_det]
    have e : invert.mapMatrix ((T 1 : ℤ[T;T⁻¹]) •
          S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) - (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])) =
        (-((T 1 : ℤ[T;T⁻¹]) • S.map ⇑(C : ℤ →+* ℤ[T;T⁻¹]) -
          (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map ⇑(C : ℤ →+* ℤ[T;T⁻¹])))ᵀ := by
      ext i j
      simp [invert_T]
    rw [e, det_transpose, det_neg, Fintype.card_fin, Even.neg_one_pow ⟨k, hk⟩, one_mul]
  refine ⟨Δ, sqVar_injective ?_, ?_, ?_, ?_⟩
  · rw [← invert_sqVar, hmap, hinvD]
  · have e : (eval₂ (RingHom.id ℤ) (1 : ℤˣ)).mapMatrix (seifertPencil S) = S - Sᵀ := by
      ext i j
      simp
    rw [hΔ, map_mul, RingHom.map_det, e, det_sub_transpose_eq_one h]
    simp
  · exact Ideal.span_singleton_mul_left_unit (isUnit_T _) _
  · rw [mapDomain_two_mul_eq_sqVar, hmap]

/-- The transposed matrix `S - T⁻¹ Sᵀ` of a presentation by sheets spans the ideal of
`det (t S - Sᵀ)`. -/
theorem span_det_sheetMatrix_eq (S : Matrix (Fin n) (Fin n) ℤ) :
    Ideal.span {(of fun i j ↦ C (S j i) - T (-1) * C (S i j) :
        Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]).det} = Ideal.span {(seifertPencil S).det} := by
  have e : (of fun i j ↦ C (S j i) - T (-1) * C (S i j) : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) =
      ((T (-1) : ℤ[T;T⁻¹]) • seifertPencil S)ᵀ := by
    ext1 i j
    simp only [transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul,
      of_apply, mul_sub, ← mul_assoc, ← T_add]
    simp
  rw [e, det_transpose, det_smul]
  exact Ideal.span_singleton_mul_left_unit ((isUnit_T _).pow _) _

end Canon

end
