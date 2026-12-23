/-
The phase of two Lagrangian subspaces at a corner.
-/
import Canon.Lemmas.Walker.Turning.Pseudounitary

/-!
# The phase of two graphs

A pseudo-unitary matrix moves the graphs of the identity matrix and of an involution `U` to those of
two unitary matrices `W` and `V`.  The phases of its blocks differ by that of `1 - W⁻¹ V`, which
depends on the two graphs alone.

## Main results

* `ComparisonTheorems.Walker.IsPseudounitary.phase_sub_phase`
-/

open Complex Set Matrix
open scoped ComplexConjugate ComplexOrder Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two continuous lifts of functions to the circle that differ by a constant differ by a
constant. -/
lemma sub_eq_sub_of_exp {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {f g : S → ℝ}
    (hf : Continuous f) (hg : Continuous g) (u : Circle)
    (h : ∀ s, Circle.exp (f s) = Circle.exp (g s) * u) (s t : S) : f s - g s = f t - g t := by
  have h1 : f = fun x => g x + (f s - g s) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq hf (by fun_prop) (funext fun x => ?_) s (by ring)
    rw [Function.comp_apply, Function.comp_apply, Circle.exp_add, Circle.exp_sub, h, h,
      mul_div_cancel_left]
  have h2 := congrFun h1 t
  linarith

omit [DecidableEq n] in
/-- The complex conjugate of a value of a quadratic form. -/
lemma conj_star_dotProduct_mulVec (Q : Matrix n n ℂ) (y : n → ℂ) :
    conj (star y ⬝ᵥ Q *ᵥ y) = star y ⬝ᵥ Qᴴ *ᵥ y := by
  rw [← star_def, ← star_dotProduct, star_mulVec, dotProduct_mulVec]

section Path

variable {M N B J P K : Matrix n n ℂ} {t : ℝ} (hMN : Mᴴ * N = 1) (hJ : Jᴴ = J)
  (hJP : J * P = 0) (hPP : P * P = P) (hP : (2 : ℂ) • P = (2 : ℂ) • 1 - J)
include hMN hJP hPP

/-- The two determinants differ by that of `K`. -/
lemma det_add_mul_det (hK : K = M - (t : ℂ) • (B * J)) (hK' : K.det ≠ 0) :
    (N * (J * K⁻¹) + M * (P * Nᴴ)).det * K.det = (N * J + M * P).det := by
  have hNM : Nᴴ * M = 1 := by simpa [conjTranspose_mul] using congrArg conjTranspose hMN
  have h1 : (N * (J * K⁻¹) + M * (P * Nᴴ)) * K =
      (N * J + M * P) * (1 - ((t : ℂ) • P) * (Nᴴ * (B * J))) := by
    have h2 : N * (J * K⁻¹) * K = N * J := by
      rw [mul_assoc, mul_assoc, nonsing_inv_mul _ hK'.isUnit, mul_one]
    have h3 : (N * J + M * P) * P = M * P := by
      rw [add_mul, mul_assoc, hJP, mul_zero, zero_add, mul_assoc, hPP]
    have h4 : M * (P * Nᴴ) * K = M * P - (t : ℂ) • (M * P * (Nᴴ * (B * J))) := by
      rw [hK, mul_sub, mul_smul_comm]
      congr 1
      · rw [mul_assoc, mul_assoc P, hNM, mul_one]
      · simp only [mul_assoc]
    rw [add_mul, h2, h4, mul_sub, mul_one, ← mul_assoc (N * J + M * P), mul_smul_comm, h3,
      smul_mul_assoc, add_sub_assoc]
  have h2 : Nᴴ * (B * J) * ((t : ℂ) • P) = 0 := by
    rw [mul_smul_comm, mul_assoc, mul_assoc, hJP, mul_zero, mul_zero, smul_zero]
  rw [← det_mul, h1, det_mul, det_one_sub_mul_comm, h2, sub_zero, det_one, mul_one]

omit hPP in
include hJ hP in
/-- The determinant of the sum does not vanish. -/
lemma det_add_ne_zero : (N * J + M * P).det ≠ 0 := by
  have hNM : Nᴴ * M = 1 := by simpa [conjTranspose_mul] using congrArg conjTranspose hMN
  intro h0
  obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h2 : (N * J)ᴴ * (N * J + M * P) = (N * J)ᴴ * (N * J) := by
    rw [mul_add, conjTranspose_mul, hJ, mul_assoc J Nᴴ (M * P), ← mul_assoc Nᴴ, hNM, one_mul, hJP,
      add_zero]
  have h3 : (N * J) *ᵥ v = 0 := by
    refine eq_zero_of_normSqVec_le (le_of_eq ?_)
    have h4 := normSqVec_mulVec (N * J) v
    rw [← h2, ← mulVec_mulVec v ((N * J)ᴴ), h1, mulVec_zero, dotProduct_zero] at h4
    exact_mod_cast h4
  have h4 : J *ᵥ v = 0 := by
    rw [← one_mulVec (J *ᵥ v), ← hMN, ← mulVec_mulVec, mulVec_mulVec v N J, h3, mulVec_zero]
  have h5 : P *ᵥ v = 0 := by
    rw [add_mulVec, h3, zero_add] at h1
    rw [← one_mulVec (P *ᵥ v), ← hNM, ← mulVec_mulVec, mulVec_mulVec v M P, h1, mulVec_zero]
  have h6 := congrArg (· *ᵥ v) hP
  simp only [smul_mulVec, sub_mulVec, one_mulVec, h4, h5, smul_zero, sub_zero] at h6
  exact hv ((smul_eq_zero.1 h6.symm).resolve_left two_ne_zero)

include hJ hP in
/-- The matrices `N J K⁻¹`, where `J` is twice a projection and `K = M - t B J`, have no negative
eigenvalue. -/
lemma isContinued_of_mul_eq_one (ht : t ∈ Icc (0 : ℝ) 1)
    (hBN : Bᴴ * N + Nᴴ * B = 1 - Nᴴ * N) (hJJ : J * J = (2 : ℂ) • J)
    (hK : K = M - (t : ℂ) • (B * J)) (hK' : K.det ≠ 0) :
    IsContinued (N * (J * K⁻¹)) (M * (P * Nᴴ)) := by
  have hNM : Nᴴ * M = 1 := by simpa [conjTranspose_mul] using congrArg conjTranspose hMN
  have hKP : K * P = M * P := by
    rw [hK, sub_mul, smul_mul_assoc, mul_assoc, hJP, mul_zero, smul_zero, sub_zero]
  refine ⟨?_, ?_, fun r hr h0 => ?_, fun h0 => ?_⟩
  · have h1 : K⁻¹ * (M * P) = P := by
      rw [← hKP, ← mul_assoc, nonsing_inv_mul _ hK'.isUnit, one_mul]
    calc N * (J * K⁻¹) * (M * (P * Nᴴ)) = N * (J * (K⁻¹ * (M * P))) * Nᴴ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h1, hJP, mul_zero, zero_mul]
  · calc M * (P * Nᴴ) * (M * (P * Nᴴ)) = M * (P * (Nᴴ * M) * P * Nᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hNM, mul_one, hPP]
  · have hr1 : (0 : ℝ) < 1 - r := sub_pos.2 hr.2
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h2 : Kᴴ * (N * J) + (Kᴴ * (N * J))ᴴ =
        ((1 - t : ℝ) : ℂ) • (Jᴴ * J) + (t : ℂ) • ((N * J)ᴴ * (N * J)) := by
      have h3 : Kᴴ * (N * J) = J - (t : ℂ) • (J * (Bᴴ * N) * J) := by
        rw [hK, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hJ, star_def, conj_ofReal,
          sub_mul, ← mul_assoc, hMN, one_mul, smul_mul_assoc]
        simp only [mul_assoc]
      have h4 : (Kᴴ * (N * J))ᴴ = J - (t : ℂ) • (J * (Nᴴ * B) * J) := by
        rw [h3, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_mul, hJ, star_def, conj_ofReal, conjTranspose_conjTranspose, ← mul_assoc J]
      have h5 : J * (Bᴴ * N) * J + J * (Nᴴ * B) * J = J * J - (N * J)ᴴ * (N * J) := by
        rw [← add_mul, ← mul_add, hBN, mul_sub, sub_mul, mul_one, conjTranspose_mul, hJ]
        simp only [mul_assoc]
      rw [h4, h3, sub_add_sub_comm, ← smul_add, h5, hJ, hJJ]
      push_cast
      module
    have h3 : (((1 - r : ℝ) : ℂ) • (Kᴴ * K) + (r : ℂ) • (Kᴴ * (N * J))) *ᵥ (K⁻¹ *ᵥ v) = 0 := by
      have h4 : ((1 - r : ℝ) : ℂ) • (Kᴴ * K) + (r : ℂ) • (Kᴴ * (N * J)) =
          Kᴴ * (((1 - (r : ℂ)) • 1 + (r : ℂ) • (N * (J * K⁻¹))) * K) := by
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc N, mul_assoc J,
          nonsing_inv_mul _ hK'.isUnit, mul_one, mul_add, mul_smul_comm, mul_smul_comm]
        push_cast
        rfl
      rw [h4, mulVec_mulVec, mul_assoc, mul_assoc, mul_nonsing_inv _ hK'.isUnit, mul_one,
        ← mulVec_mulVec, h1, mulVec_zero]
    have h4 : star (K⁻¹ *ᵥ v) ⬝ᵥ
        ((((1 - r : ℝ) : ℂ) • (Kᴴ * K) + (r : ℂ) • (Kᴴ * (N * J))) *ᵥ (K⁻¹ *ᵥ v)) = 0 := by
      rw [h3, dotProduct_zero]
    have h5 := congrArg conj h4
    rw [conj_star_dotProduct_mulVec, map_zero, conjTranspose_add, conjTranspose_smul,
      conjTranspose_smul, star_def, conj_ofReal, conj_ofReal, conjTranspose_mul Kᴴ K,
      conjTranspose_conjTranspose] at h5
    have h6 : star (K⁻¹ *ᵥ v) ⬝ᵥ (((2 * (1 - r) : ℝ) : ℂ) • (Kᴴ * K) + (r : ℂ) •
        (((1 - t : ℝ) : ℂ) • (Jᴴ * J) + (t : ℂ) • ((N * J)ᴴ * (N * J)))) *ᵥ (K⁻¹ *ᵥ v) = 0 := by
      rw [← h2, ← add_zero (0 : ℂ)]
      nth_rewrite 1 [← h4]
      rw [← h5, ← dotProduct_add, ← add_mulVec]
      congr 2
      push_cast
      module
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, ← normSqVec_mulVec,
      smul_eq_mul] at h6
    have h7 : K *ᵥ (K⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hK'.isUnit, one_mulVec]
    rw [h7] at h6
    have h8 : 2 * (1 - r) * normSqVec v + r * ((1 - t) * normSqVec (J *ᵥ (K⁻¹ *ᵥ v)) +
        t * normSqVec ((N * J) *ᵥ (K⁻¹ *ᵥ v))) = 0 := by exact_mod_cast h6
    have h9 := mul_nonneg hr.1 (add_nonneg
      (mul_nonneg (sub_nonneg.2 ht.2) (normSqVec_nonneg (J *ᵥ (K⁻¹ *ᵥ v))))
      (mul_nonneg ht.1 (normSqVec_nonneg ((N * J) *ᵥ (K⁻¹ *ᵥ v)))))
    refine hv (eq_zero_of_normSqVec_le (le_of_mul_le_mul_left (a := 2 * (1 - r)) ?_ (by linarith)))
    linarith
  · have h1 := det_add_mul_det hMN hJP hPP hK hK'
    rw [h0, zero_mul] at h1
    exact det_add_ne_zero hMN hJ hJP hP h1.symm

end Path

namespace IsPseudounitary

variable {A B C D : Matrix n n ℂ} (h : IsPseudounitary A B C D) (hM : A + B = C + D)
include h hM

/-- The sum of the upper blocks is inverse to a difference of blocks. -/
lemma sum_mul_sub : (A + B)ᴴ * (D - B) = 1 := by
  have h1 : A - C = D - B := by rw [sub_eq_sub_iff_add_eq_add, hM, add_comm]
  have h2 : Bᴴ * A = Dᴴ * C := by
    simpa [conjTranspose_mul] using congrArg conjTranspose h.mixed
  rw [← h1, mul_sub]
  nth_rewrite 2 [hM]
  rw [conjTranspose_add, conjTranspose_add, add_mul, add_mul, h.plus, h2]
  abel

omit hM in
/-- The hermitian part of a product of blocks. -/
lemma mul_sub_add : Bᴴ * (D - B) + (D - B)ᴴ * B = 1 - (D - B)ᴴ * (D - B) := by
  rw [conjTranspose_sub, mul_sub, sub_mul, sub_mul, mul_sub, mul_sub, h.minus]
  abel

section Path

variable {U : Matrix n n ℂ} (hU : U * U = 1) (hU' : Uᴴ = U)

omit h hM in
include hU hU' in
/-- The points of the segment from `1` to an involution are contractions. -/
lemma normSqVec_segment_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : n → ℂ) :
    normSqVec ((1 - (t : ℂ) • (1 - U))ᴴ *ᵥ v) ≤ normSqVec v := by
  have h1 : (1 - (t : ℂ) • (1 - U))ᴴ = 1 - (t : ℂ) • (1 - U) := by
    simp [conjTranspose_smul, hU']
  have h2 : (1 - U)ᴴ * (1 - U) = (2 : ℂ) • (1 - U) := by
    rw [conjTranspose_sub, conjTranspose_one, hU', sub_mul, mul_sub, mul_sub, hU, two_smul]
    simp
    abel
  have h3 : (1 - (t : ℂ) • (1 - U))ᴴ * (1 - (t : ℂ) • (1 - U)) =
      1 - ((t * (1 - t) : ℝ) : ℂ) • ((1 - U)ᴴ * (1 - U)) := by
    have h4 : (1 - U)ᴴ = 1 - U := by rw [conjTranspose_sub, conjTranspose_one, hU']
    rw [h4] at h2 ⊢
    rw [h1, mul_sub, mul_one, sub_mul, one_mul, smul_mul_smul_comm, h2]
    push_cast
    module
  have h4 : (normSqVec ((1 - (t : ℂ) • (1 - U)) *ᵥ v) : ℂ) =
      normSqVec v - (t * (1 - t) : ℝ) * normSqVec ((1 - U) *ᵥ v) := by
    rw [normSqVec_mulVec, h3, sub_mulVec, one_mulVec, dotProduct_sub, star_dotProduct_self,
      smul_mulVec, dotProduct_smul, ← normSqVec_mulVec, smul_eq_mul]
  have h5 : normSqVec ((1 - (t : ℂ) • (1 - U)) *ᵥ v) =
      normSqVec v - (t * (1 - t)) * normSqVec ((1 - U) *ᵥ v) := by exact_mod_cast h4
  rw [h1, h5]
  have h6 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (normSqVec_nonneg ((1 - U) *ᵥ v))
  linarith

include hU hU' in
/-- A pseudo-unitary matrix that keeps the graph of `1` and moves the graph of the involution `U`
to that of `R`. -/
theorem phase_sub_phase_of_sum {R : Matrix n n ℂ} (hR : R * (A + B * U) = C + D * U) :
    phase (1 + D⁻¹ * (C * U)) - phase (1 + D⁻¹ * C) = phase (1 - R) := by
  have hMN := h.sum_mul_sub hM
  have hNM : (D - B)ᴴ * (A + B) = 1 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose hMN
  have hJ : (1 - U)ᴴ = 1 - U := by rw [conjTranspose_sub, conjTranspose_one, hU']
  have hJJ : (1 - U) * (1 - U) = (2 : ℂ) • (1 - U) := by
    rw [sub_mul, mul_sub, mul_sub, hU, two_smul]
    simp
    abel
  have hPP : ((1 / 2 : ℂ) • (1 + U)) * ((1 / 2 : ℂ) • (1 + U)) = (1 / 2 : ℂ) • (1 + U) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hU]
    simp only [one_mul, mul_one]
    module
  have hJP : (1 - U) * ((1 / 2 : ℂ) • (1 + U)) = 0 := by
    rw [mul_smul_comm, sub_mul, mul_add, mul_add, hU]
    simp [add_comm]
  have hP : (2 : ℂ) • ((1 / 2 : ℂ) • (1 + U)) = (2 : ℂ) • 1 - (1 - U) := by module
  let K : unitInterval → Matrix n n ℂ := fun t => A + B * (1 - ((t : ℝ) : ℂ) • (1 - U))
  have hK (t : unitInterval) : K t = (A + B) - ((t : ℝ) : ℂ) • (B * (1 - U)) := by
    change A + B * (1 - ((t : ℝ) : ℂ) • (1 - U)) = _
    rw [mul_sub, mul_one, mul_smul_comm, add_sub_assoc]
  have hK' (t : unitInterval) : (K t).det ≠ 0 :=
    h.swap.det_add_ne_zero (normSqVec_segment_le hU hU' t.2)
  have hKc : Continuous K := by fun_prop
  have hKi : Continuous fun t => (K t)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hKc.matrix_det.inv₀ hK').smul hKc.matrix_adjugate
  have h1 (t : unitInterval) := isContinued_of_mul_eq_one hMN hJ hJP hPP hP t.2
    (h.mul_sub_add) hJJ (hK t) (hK' t)
  have h2 (t : unitInterval) :=
    h.isContinued (M := 1 - ((t : ℝ) : ℂ) • (1 - U)) (normSqVec_segment_le hU hU' t.2)
  have hf : Continuous fun t => phase ((D - B) * ((1 - U) * (K t)⁻¹)) :=
    continuous_phase (by fun_prop) continuous_const h1
  have hg : Continuous fun t : unitInterval =>
      phase (1 + D⁻¹ * (C * (1 - ((t : ℝ) : ℂ) • (1 - U)))) :=
    continuous_phase (by fun_prop) continuous_const h2
  have h3 (t : unitInterval) : Circle.exp (phase ((D - B) * ((1 - U) * (K t)⁻¹))) =
      Circle.exp (phase (1 + D⁻¹ * (C * (1 - ((t : ℝ) : ℂ) • (1 - U))))) *
        unitDirection (((D - B) * (1 - U) + (A + B) * ((1 / 2 : ℂ) • (1 + U))).det / A.det) := by
    have e1 := (h2 t).det_add_ne_zero
    rw [← (h1 t).unitDirection_det, ← (h2 t).unitDirection_det]
    rw [add_zero] at e1 ⊢
    have e2 := det_add_mul_det hMN hJP hPP (hK t) (hK' t)
    have e3 := h.det_add_mul (1 - ((t : ℝ) : ℂ) • (1 - U))
    have e4 : (1 - ((t : ℝ) : ℂ) • (1 - U))ᴴ = 1 - ((t : ℝ) : ℂ) • (1 - U) := by
      simp [conjTranspose_smul, hU']
    have e5 : (D + C * (1 - ((t : ℝ) : ℂ) • (1 - U))).det =
        D.det * (1 + D⁻¹ * (C * (1 - ((t : ℝ) : ℂ) • (1 - U)))).det := by
      rw [← det_mul, mul_add, mul_one, ← mul_assoc, mul_nonsing_inv _ h.det_ne_zero.isUnit, one_mul]
    have e6 : conj D.det ≠ 0 := by simpa using h.det_ne_zero
    have e7 : (K t).det = A.det * conj (1 + D⁻¹ * (C * (1 - ((t : ℝ) : ℂ) • (1 - U)))).det := by
      refine mul_right_cancel₀ e6 ?_
      rw [e4, e5, map_mul] at e3
      linear_combination e3
    have e8 : ((D - B) * ((1 - U) * (K t)⁻¹) + (A + B) * ((1 / 2 : ℂ) • (1 + U) * (D - B)ᴴ)).det *
        conj (1 + D⁻¹ * (C * (1 - ((t : ℝ) : ℂ) • (1 - U)))).det =
        ((D - B) * (1 - U) + (A + B) * ((1 / 2 : ℂ) • (1 + U))).det / A.det := by
      rw [eq_div_iff h.swap.det_ne_zero, ← e2, e7]
      ring
    rw [← e8, unitDirection_mul (h1 t).det_add_ne_zero (by simpa using e1), unitDirection_conj e1]
    simp
  have h4 := sub_eq_sub_of_exp hf hg _ h3 1 0
  have h5 : K 0 = A + B := by rw [hK]; simp
  have h6 : K 1 = A + B * U := by simp [K]
  have h7 : (A + B)⁻¹ = (D - B)ᴴ := inv_eq_left_inv hNM
  have h8 : phase ((D - B) * ((1 - U) * (D - B)ᴴ)) = 0 := by
    have h9 : (D - B) * ((1 - U) * (D - B)ᴴ) =
        (1 / 2 : ℝ) • (((D - B) * (1 - U)) * ((D - B) * (1 - U))ᴴ) := by
      rw [conjTranspose_mul, hJ, mul_assoc, ← mul_assoc (1 - U), hJJ, smul_mul_assoc, mul_smul_comm]
      module
    rw [h9]
    exact phase_eq_zero ((posSemidef_self_mul_conjTranspose _).smul (by norm_num))
  have h10 : (D - B) * ((1 - U) * (A + B * U)⁻¹) = 1 - R := by
    have h11 : (1 - R) * (A + B * U) = (D - B) * (1 - U) := by
      rw [sub_mul, hR, one_mul, mul_sub, mul_one, sub_mul]
      have h12 : A - C = D - B := by rw [sub_eq_sub_iff_add_eq_add, hM, add_comm]
      rw [← h12]
      abel
    rw [← mul_assoc, ← h11, mul_assoc, mul_nonsing_inv _ (by rw [← h6]; exact (hK' 1).isUnit),
      mul_one]
  rw [h5, h6, h7, h8, h10] at h4
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, ofReal_one, ofReal_zero, one_smul,
    zero_smul, sub_zero, sub_sub_cancel, mul_one] at h4
  linarith

omit hM in
include hU hU' in
/-- A pseudo-unitary matrix moves the graph of `1` to that of `W` and the graph of the involution
`U` to that of `V`.  The phases of its blocks differ by that of `1 - W⁻¹ V`. -/
theorem phase_sub_phase {V W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ)
    (hV : V * (A + B * U) = C + D * U) (hWM : W * (A + B) = C + D) :
    phase (1 + D⁻¹ * (C * U)) - phase (1 + D⁻¹ * C) = phase (1 - Wᴴ * V) := by
  have h1 : Wᴴ * W = 1 := mem_unitaryGroup_iff'.1 hW
  have h2 : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have h3 (X : Matrix n n ℂ) : (Wᴴ * D)⁻¹ * (Wᴴ * X) = D⁻¹ * X := by
    rw [Matrix.mul_inv_rev, inv_eq_right_inv h1, mul_assoc, ← mul_assoc W, h2, one_mul]
  have h4 : IsPseudounitary A B (Wᴴ * C) (Wᴴ * D) := by
    have h5 (X Y : Matrix n n ℂ) : (Wᴴ * X)ᴴ * (Wᴴ * Y) = Xᴴ * Y := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc W, h2, one_mul]
    exact ⟨by rw [h5, h.plus], by rw [h5, h.minus], by rw [h5, h.mixed]⟩
  have h5 := h4.phase_sub_phase_of_sum (by rw [← mul_add, ← hWM, ← mul_assoc, h1, one_mul]) hU hU'
    (R := Wᴴ * V) (by rw [mul_assoc, hV, mul_add, mul_assoc])
  rwa [mul_assoc Wᴴ C, h3, h3] at h5

end Path

end IsPseudounitary

end ComparisonTheorems.Walker
