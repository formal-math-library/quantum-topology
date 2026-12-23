import Canon.AlgebraicGeometry.Shimura.Connected.Sanity

noncomputable section

open ConnectedShimuraSanity
open scoped Matrix Quaternion TensorProduct
open NT.Witnesses.AlgebraicGeometry.Shimura.Variety

namespace NT.Witnesses.AlgebraicGeometry.Shimura.Connected

section Lift

variable {K : Type} [Field K] [CharZero K]

/-- `J⁻¹ xᵀ J`, the inverse of `x ∈ SO(q)`. -/
def soInv (x : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0 0, x 2 0 / 2, x 1 0 / 2; 2 * x 0 2, x 2 2, x 1 2; 2 * x 0 1, x 2 1, x 1 1]

theorem soInv_mul {x : Matrix (Fin 3) (Fin 3) K} (hform : xᵀ * formJ K * x = formJ K) :
    soInv x * x = 1 := by
  have e : soInv x = !![1 / 2, 0, 0; 0, 0, 1; 0, 1, 0] * xᵀ * formJ K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [soInv, formJ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct] <;> ring
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc xᵀ, hform]
  ext i j; fin_cases i <;> fin_cases j <;> simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ]

omit [Field K] [CharZero K] in
theorem mat3_ext {α : Type} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- The relations of `x ∈ SO(q)` used below: `xᵀ J x = J`, `x (J⁻¹ xᵀ J) = 1` and
`adj x = J⁻¹ xᵀ J` (as `det x = 1`), entrywise. -/
theorem so_rels {x : Matrix (Fin 3) (Fin 3) K} (hdet : x.det = 1)
    (hform : xᵀ * formJ K * x = formJ K) :
    -x 0 0 + x 1 1 * x 2 2 - x 1 2 * x 2 1 = 0 ∧
    -x 0 1 * x 2 2 + x 0 2 * x 2 1 - (1/2) * x 2 0 = 0 ∧
    x 0 1 * x 1 2 - x 0 2 * x 1 1 - (1/2) * x 1 0 = 0 ∧
    -2 * x 0 2 - x 1 0 * x 2 2 + x 1 2 * x 2 0 = 0 ∧
    x 0 0 * x 2 2 - x 0 2 * x 2 0 - x 2 2 = 0 ∧
    -x 0 0 * x 1 2 + x 0 2 * x 1 0 - x 1 2 = 0 ∧
    -2 * x 0 1 + x 1 0 * x 2 1 - x 1 1 * x 2 0 = 0 ∧
    -x 0 0 * x 2 1 + x 0 1 * x 2 0 - x 2 1 = 0 ∧
    x 0 0 * x 1 1 - x 0 1 * x 1 0 - x 1 1 = 0 ∧
    (1/2) * x 0 0 * x 2 0 + x 0 1 * x 2 2 + x 0 2 * x 2 1 = 0 ∧
    (1/2) * x 0 0 * x 1 0 + x 0 1 * x 1 2 + x 0 2 * x 1 1 = 0 ∧
    -1 + (1/2) * x 1 0 * x 2 0 + x 1 1 * x 2 2 + x 1 2 * x 2 1 = 0 ∧
    (1/2) * x 1 0 * x 1 0 + 2 * x 1 1 * x 1 2 = 0 ∧
    (1/2) * x 2 0 * x 2 0 + 2 * x 2 1 * x 2 2 = 0 ∧
    -2 + 2 * x 0 0 * x 0 0 + 2 * x 1 0 * x 2 0 = 0 ∧
    2 * x 0 0 * x 0 1 + x 1 0 * x 2 1 + x 1 1 * x 2 0 = 0 ∧
    2 * x 0 0 * x 0 2 + x 1 0 * x 2 2 + x 1 2 * x 2 0 = 0 ∧
    2 * x 0 1 * x 0 1 + 2 * x 1 1 * x 2 1 = 0 ∧
    2 * x 0 2 * x 0 2 + 2 * x 1 2 * x 2 2 = 0 := by
  have hLx := soInv_mul hform
  have hxL : x * soInv x = 1 := mul_eq_one_comm.1 hLx
  have hadj : x.adjugate = soInv x := by
    calc x.adjugate = x.adjugate * (x * soInv x) := by rw [hxL, Matrix.mul_one]
      _ = soInv x := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hadj 0) 0
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 0) 1
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 0) 2
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 1) 0
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 1) 1
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 1) 2
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 2) 0
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 2) 1
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hadj 2) 2
    simp [Matrix.adjugate_fin_three, soInv] at h
    linear_combination h
  · have h := congrFun (congrFun hxL 0) 1
    simp [soInv, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hxL 0) 2
    simp [soInv, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hxL 1) 1
    simp [soInv, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hxL 1) 2
    simp [soInv, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hxL 2) 1
    simp [soInv, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hform 0) 0
    simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hform 0) 1
    simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hform 0) 2
    simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hform 1) 1
    simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h
  · have h := congrFun (congrFun hform 2) 2
    simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at h
    linear_combination h

/-- For `x = Ad (a, b; c, d)`, the rank-one matrix `v vᵀ`, `v = (a, b, c, d)`, read off `x`. -/
def liftP (x : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 4) (Fin 4) K :=
  !![x 1 1, -(x 1 0 / 2), -x 0 1, (x 0 0 + 1) / 2;
    -(x 1 0 / 2), -x 1 2, (x 0 0 - 1) / 2, x 0 2;
    -x 0 1, (x 0 0 - 1) / 2, -x 2 1, x 2 0 / 2;
    (x 0 0 + 1) / 2, x 0 2, x 2 0 / 2, x 2 2]

/-- The `k`-th row of `liftP x`, as a `2 × 2` matrix: `v_k (a, b; c, d)`. -/
def liftCand (x : Matrix (Fin 3) (Fin 3) K) (k : Fin 4) : Matrix (Fin 2) (Fin 2) K :=
  !![liftP x k 0, liftP x k 1; liftP x k 2, liftP x k 3]

theorem adMat_liftCand {x : Matrix (Fin 3) (Fin 3) K} (hdet : x.det = 1)
    (hform : xᵀ * formJ K * x = formJ K) (k : Fin 4) :
    adMat (liftCand x k) = liftP x k k • x ∧ (liftCand x k).det = liftP x k k := by
  obtain ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22, l01, l02, l11, l12, l21,
    r00, r01, r02, r11, r22⟩ := so_rels hdet hform
  fin_cases k
  · refine ⟨mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c22
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c02 - (1/2) * l02
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * l12
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c20 - (1/2) * r01
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * r11
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c00 - (1/2) * l11 + (1/8) * r00
    · simp [liftCand, liftP, Matrix.det_fin_two] <;> linear_combination (1/2) * c22
  · refine ⟨mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c12
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c02 + (1/2) * l02
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * l12
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c10 + (1/2) * r02
    · simp [adMat, liftCand, liftP] <;>
      linear_combination -(-(1/2) * c00 + (1/2) * l11 - (1/8) * r00)
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * r22
    · simp [liftCand, liftP, Matrix.det_fin_two] <;> linear_combination -(1/2) * c12
  · refine ⟨mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c21
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c01 + (1/2) * l01
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c20 + (1/2) * r01
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * r11
    · simp [adMat, liftCand, liftP] <;>
      linear_combination -(-(1/2) * c00 + (1/2) * l11 - (1/8) * r00)
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * l21
    · simp [liftCand, liftP, Matrix.det_fin_two] <;> linear_combination -(1/2) * c21
  · refine ⟨mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c11
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c01 - (1/2) * l01
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination (1/2) * c10 - (1/2) * r02
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * c00 - (1/2) * l11 + (1/8) * r00
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * r22
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [adMat, liftCand, liftP] <;> linear_combination -(1/2) * l21
    · simp [adMat, liftCand, liftP] <;> ring
    · simp [liftCand, liftP, Matrix.det_fin_two] <;> linear_combination (1/2) * c11

theorem liftP_mul_liftP {x : Matrix (Fin 3) (Fin 3) K} (hdet : x.det = 1)
    (hform : xᵀ * formJ K * x = formJ K) :
    liftP x 0 0 * liftP x 1 1 = liftP x 0 1 ^ 2 ∧ liftP x 0 0 * liftP x 2 2 = liftP x 0 2 ^ 2 ∧
      liftP x 0 0 * liftP x 3 3 = liftP x 0 3 ^ 2 ∧ liftP x 1 1 * liftP x 2 2 = liftP x 1 2 ^ 2 ∧
      liftP x 1 1 * liftP x 3 3 = liftP x 1 3 ^ 2 ∧
      liftP x 2 2 * liftP x 3 3 = liftP x 2 3 ^ 2 := by
  obtain ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22, l01, l02, l11, l12, l21,
    r00, r01, r02, r11, r22⟩ := so_rels hdet hform
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [liftP] <;> linear_combination -(1/2) * l12
  · simp [liftP] <;> linear_combination -(1/2) * r11
  · simp [liftP] <;> linear_combination (1/2) * c00 + (1/2) * l11 - (1/8) * r00
  · simp [liftP] <;> linear_combination -(1/2) * c00 + (1/2) * l11 - (1/8) * r00
  · simp [liftP] <;> linear_combination -(1/2) * r22
  · simp [liftP] <;> linear_combination -(1/2) * l21

end Lift

section LiftField

variable {K : Type} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
theorem adMat_smul {R : Type} [CommRing R] (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    adMat (c • M) = c ^ 2 • adMat M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat] <;> ring

/-- Some diagonal entry of `liftP x` is nonzero. -/
theorem exists_liftP_ne_zero {x : Matrix (Fin 3) (Fin 3) K} (hdet : x.det = 1)
    (hform : xᵀ * formJ K * x = formJ K) : ∃ k, liftP x k k ≠ 0 := by
  obtain ⟨c00, -, -, -, -, -, -, -, -, -, -, l11, -, -, r00, -⟩ := so_rels hdet hform
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [liftP] at h0 h1 h2 h3
  have hx00 : x 0 0 = 0 := by linear_combination -c00 + x 2 2 * h0 - x 2 1 * h1
  have : (2 : K) = 0 := by
    linear_combination r00 - 4 * l11 - 2 * x 0 0 * hx00 + 4 * x 2 2 * h0 + 4 * x 2 1 * h1
  exact two_ne_zero this

/-- `x = Ad (s⁻¹ N_k)` for `s² = P_kk ≠ 0`. -/
theorem adMat_lift {x : Matrix (Fin 3) (Fin 3) K} (hdet : x.det = 1)
    (hform : xᵀ * formJ K * x = formJ K) {k : Fin 4} {s : K} (hs : s ^ 2 = liftP x k k)
    (hs0 : s ≠ 0) : adMat (s⁻¹ • liftCand x k) = x ∧ (s⁻¹ • liftCand x k).det = 1 := by
  obtain ⟨h1, h2⟩ := adMat_liftCand hdet hform k
  have hP : liftP x k k ≠ 0 := hs ▸ pow_ne_zero 2 hs0
  refine ⟨?_, ?_⟩
  · rw [adMat_smul, h1, smul_smul, inv_pow, hs, inv_mul_cancel₀ hP, one_smul]
  · rw [Matrix.det_smul, h2, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ hP]

theorem exists_pglTwoAd_eq (y : pglTwo.points K) {k : Fin 4} {s : K}
    (hs : s ^ 2 = liftP ((y : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) k k) (hs0 : s ≠ 0) :
    ∃ g : slTwo.points K, pglTwoAd K g = y := by
  obtain ⟨hdet, hform⟩ := (mem_pglTwo_points _).1 y.2
  obtain ⟨h1, h2⟩ := adMat_lift hdet hform hs hs0
  let g : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by rw [h2]; exact one_ne_zero)
  exact ⟨⟨g, (mem_slTwo_points K g).2 h2⟩, Subtype.ext (Units.ext h1)⟩

/-- `Ad M = 1` with `det M = 1` forces `M = ±1`. -/
theorem eq_one_or_neg_one_of_adMat {M : Matrix (Fin 2) (Fin 2) K} (h : adMat M = 1)
    (hdet : M.det = 1) : M = 1 ∨ M = -1 := by
  have e11 := congrFun (congrFun h 1) 1
  have e12 := congrFun (congrFun h 1) 2
  have e21 := congrFun (congrFun h 2) 1
  simp [adMat] at e11 e12 e21
  rw [Matrix.det_fin_two, e12, e21] at hdet
  rcases e11 with e | e
  · have h11 : M 1 1 = 1 := by linear_combination hdet - M 1 1 * e
    left
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, e12, e21, h11]
  · have h11 : M 1 1 = -1 := by linear_combination -hdet + M 1 1 * e
    right
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, e12, e21, h11]

omit [CharZero K] in
theorem adMat_scalar {a : K} (ha : a * a = 1) : adMat !![a, 0; 0, a] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, sq, ha]

end LiftField

theorem surjective_pglTwoAd_complex : Function.Surjective (pglTwoAd ℂ) := by
  intro y
  obtain ⟨hdet, hform⟩ := (mem_pglTwo_points _).1 y.2
  obtain ⟨k, hk⟩ := exists_liftP_ne_zero hdet hform
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (liftP ((y : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) k k) two_pos
  exact exists_pglTwoAd_eq y hs (by rintro rfl; exact hk (by rw [← hs]; ring))

/-- `!![1, 1; 0, 1] ∈ SL₂(ℂ)`. -/
def upperC : slTwo.points ℂ :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
    (mem_slTwo_points ℂ _).2 (by simp [Matrix.det_fin_two])⟩

/-- `!![1, 0; 1, 1] ∈ SL₂(ℂ)`. -/
def lowerC : slTwo.points ℂ :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two]),
    (mem_slTwo_points ℂ _).2 (by simp [Matrix.det_fin_two])⟩

/-- `ker (Ad : SL₂(ℂ) → PGL₂(ℂ)) = {±1} = Z(SL₂(ℂ))`. -/
theorem ker_pglTwoAd_complex : (pglTwoAd ℂ).ker = Subgroup.center (slTwo.points ℂ) := by
  ext g
  rw [MonoidHom.mem_ker]
  have hdet := (mem_slTwo_points ℂ _).1 g.2
  constructor
  · intro h
    have hm : adMat ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← pglTwoAd_val, h]; rfl
    refine Subgroup.mem_center_iff.2 fun k => Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul]
    rcases eq_one_or_neg_one_of_adMat hm hdet with e | e <;> rw [e] <;> simp
  · intro h
    have hU := congrArg (fun k : slTwo.points ℂ => ((k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      (Subgroup.mem_center_iff.1 h upperC)
    have hL := congrArg (fun k : slTwo.points ℂ => ((k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      (Subgroup.mem_center_iff.1 h lowerC)
    simp only [Subgroup.coe_mul, Units.val_mul, upperC, lowerC,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero] at hU hL
    have u00 := congrFun (congrFun hU 0) 0
    have u01 := congrFun (congrFun hU 0) 1
    have l00 := congrFun (congrFun hL 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at u00 u01 l00
    have hd : ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by linear_combination u01
    rw [Matrix.det_fin_two, u00, l00, hd] at hdet
    refine Subtype.ext (Units.ext ?_)
    rw [pglTwoAd_val, Matrix.eta_fin_two ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ), u00, l00,
      hd]
    exact adMat_scalar (by linear_combination hdet)

/-- `σ(x) = P₀₀ + P₁₁ + P₂₂ + P₃₃ = a² + b² + c² + d²` for `x = Ad (a, b; c, d)`. -/
def sheetSum (x : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := x 1 1 - x 1 2 - x 2 1 + x 2 2

theorem sheetSum_eq (x : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetSum x = liftP x 0 0 + liftP x 1 1 + liftP x 2 2 + liftP x 3 3 := by
  simp [sheetSum, liftP]; ring

theorem sheetSum_ne_zero {x : Matrix (Fin 3) (Fin 3) ℝ} (hdet : x.det = 1)
    (hform : xᵀ * formJ ℝ * x = formJ ℝ) : sheetSum x ≠ 0 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := liftP_mul_liftP hdet hform
  obtain ⟨k, hk⟩ := exists_liftP_ne_zero hdet hform
  intro h0
  rw [sheetSum_eq] at h0
  have n01 : 0 ≤ liftP x 0 0 * liftP x 1 1 := h01 ▸ sq_nonneg _
  have n02 : 0 ≤ liftP x 0 0 * liftP x 2 2 := h02 ▸ sq_nonneg _
  have n03 : 0 ≤ liftP x 0 0 * liftP x 3 3 := h03 ▸ sq_nonneg _
  have n12 : 0 ≤ liftP x 1 1 * liftP x 2 2 := h12 ▸ sq_nonneg _
  have n13 : 0 ≤ liftP x 1 1 * liftP x 3 3 := h13 ▸ sq_nonneg _
  have n23 : 0 ≤ liftP x 2 2 * liftP x 3 3 := h23 ▸ sq_nonneg _
  have z0 : liftP x 0 0 = 0 := by
    have hsq : liftP x 0 0 ^ 2 =
        -(liftP x 0 0 * liftP x 1 1 + liftP x 0 0 * liftP x 2 2 + liftP x 0 0 * liftP x 3 3) := by
      linear_combination liftP x 0 0 * h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have z1 : liftP x 1 1 = 0 := by
    have hsq : liftP x 1 1 ^ 2 =
        -(liftP x 0 0 * liftP x 1 1 + liftP x 1 1 * liftP x 2 2 + liftP x 1 1 * liftP x 3 3) := by
      linear_combination liftP x 1 1 * h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have z2 : liftP x 2 2 = 0 := by
    have hsq : liftP x 2 2 ^ 2 =
        -(liftP x 0 0 * liftP x 2 2 + liftP x 1 1 * liftP x 2 2 + liftP x 2 2 * liftP x 3 3) := by
      linear_combination liftP x 2 2 * h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have z3 : liftP x 3 3 = 0 := by
    have hsq : liftP x 3 3 ^ 2 =
        -(liftP x 0 0 * liftP x 3 3 + liftP x 1 1 * liftP x 3 3 + liftP x 2 2 * liftP x 3 3) := by
      linear_combination liftP x 3 3 * h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  fin_cases k
  · exact hk z0
  · exact hk z1
  · exact hk z2
  · exact hk z3

/-- `σ > 0` on `PGL₂(ℝ)⁺`: `σ` is continuous, never `0`, and `σ(1) = 2`. -/
theorem sheetSum_pos (c : pglTwo.points ℝ) (hc : c ∈ connectedComponent (1 : pglTwo.points ℝ)) :
    0 < sheetSum ((c : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  set f : pglTwo.points ℝ → ℝ := fun g => sheetSum ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  have he : ∀ i j, Continuous fun g : pglTwo.points ℝ =>
      ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hf : Continuous f := (((he 1 1).sub (he 1 2)).sub (he 2 1)).add (he 2 2)
  have himg : IsPreconnected (f '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  have h1 : (2 : ℝ) ∈ f '' connectedComponent 1 :=
    ⟨1, mem_connectedComponent, by
      simp only [f, sheetSum, OneMemClass.coe_one, Units.val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (1 : Fin 3) ≠ 2 by decide),
        Matrix.one_apply_ne (show (2 : Fin 3) ≠ 1 by decide)]
      norm_num⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨d, -, hd⟩ := (isPreconnected_iff_ordConnected.1 himg).out ⟨c, hc, rfl⟩ h1
    ⟨hneg, by norm_num⟩
  obtain ⟨hdet, hform⟩ := (mem_pglTwo_points _).1 d.2
  exact sheetSum_ne_zero hdet hform hd

theorem exists_lift_of_sheetSum_pos (y : pglTwo.points ℝ)
    (h : 0 < sheetSum ((y : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ g : slTwo.points ℝ, pglTwoAd ℝ g = y := by
  rw [sheetSum_eq] at h
  obtain ⟨k, hk⟩ : ∃ k, 0 < liftP ((y : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) k k := by
    by_contra hc
    push Not at hc
    linarith [hc 0, hc 1, hc 2, hc 3]
  exact exists_pglTwoAd_eq y (Real.sq_sqrt hk.le) (Real.sqrt_ne_zero'.2 hk)

/-- `SL₂(ℝ)` is connected: `g` and some `h ∈ SL₂(ℝ)°` act alike on `D` (`Hol(D) = φ(SL₂(ℝ)°)`),
so `g = ±h`, and `-1` is the rotation by `π`. -/
theorem mem_slTwoRealPlus (g : slTwo.points ℝ) : g ∈ slTwoRealPlus := by
  have hdet : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (mem_slTwo_points ℝ _).1 g.2
  have hpos : 0 < (g : GL (Fin 2) ℝ).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]; exact one_pos
  obtain ⟨h, hh⟩ := hol_le_range (discAction_mem_hol hpos)
  rw [slTwoAction_apply] at hh
  have hk : discAction (((h : slTwo.points ℝ) : GL (Fin 2) ℝ)⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, hh, inv_mul_cancel]
  have hkdet : (((((h : slTwo.points ℝ) : GL (Fin 2) ℝ)⁻¹ * g : GL (Fin 2) ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (mem_slTwo_points ℝ _).1 (mul_mem (inv_mem (h : slTwo.points ℝ).2) g.2)
  rcases eq_one_or_neg_one_of_discAction hkdet hk with e | e
  · have : g = h := Subtype.ext (inv_mul_eq_one.1 e).symm
    rw [this]
    exact h.2
  · have hr : (((rotPlus Real.pi : slTwoRealPlus) : slTwo.points ℝ) : GL (Fin 2) ℝ) = -1 :=
      Matrix.GeneralLinearGroup.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [rotPlus, glTwo]
    have : g = (h : slTwo.points ℝ) * (rotPlus Real.pi : slTwo.points ℝ) :=
      Subtype.ext (by rw [Subgroup.coe_mul, hr]; exact inv_mul_eq_iff_eq_mul.1 e)
    rw [this]
    exact mul_mem h.2 (rotPlus Real.pi).2

theorem continuous_pglTwoAd : Continuous (pglTwoAd ℝ) := by
  have he : ∀ i j, Continuous fun g : slTwo.points ℝ =>
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hv : Continuous fun g : slTwo.points ℝ =>
      adMat ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h00 := he 0 0
    have h01 := he 0 1
    have h10 := he 1 0
    have h11 := he 1 1
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [adMat] <;> fun_prop
  exact Continuous.subtype_mk (Units.continuous_iff.2 ⟨hv, hv.comp continuous_inv⟩) _

/-- `Ad(SL₂(ℝ)) ⊆ PGL₂(ℝ)⁺`. -/
theorem pglTwoAd_mem_realPlus (g : slTwo.points ℝ) :
    (pglTwoAd ℝ g : GL (Fin 3) ℝ) ∈ pglTwo.realPlus := by
  have h := continuous_pglTwoAd.image_connectedComponent_subset (1 : slTwo.points ℝ)
    ⟨g, mem_slTwoRealPlus g, rfl⟩
  rw [map_one] at h
  exact ⟨_, h, rfl⟩

theorem mem_realPlus_iff (y : pglTwo.points ℝ) : (y : GL (Fin 3) ℝ) ∈ pglTwo.realPlus ↔
    0 < sheetSum ((y : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · rintro ⟨c, hc, hcy⟩
    have : c = y := Subtype.ext hcy
    exact this ▸ sheetSum_pos c hc
  · intro h
    obtain ⟨g, hg⟩ := exists_lift_of_sheetSum_pos y h
    rw [← hg]
    exact pglTwoAd_mem_realPlus g

theorem exists_lift_of_mem_realPlus {x : GL (Fin 3) ℝ} (hx : x ∈ pglTwo.realPlus) :
    ∃ g : slTwo.points ℝ, (pglTwoAd ℝ g : GL (Fin 3) ℝ) = x := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨g, hg⟩ := exists_lift_of_sheetSum_pos c (sheetSum_pos c hc)
  exact ⟨g, congrArg Subtype.val hg⟩

theorem discAction_neg_one : discAction (-1) = 1 :=
  Equiv.ext fun z => by
    change cayleyEquiv ((-1 : GL (Fin 2) ℝ) • cayleyEquiv.symm z) = z
    rw [UpperHalfPlane.neg_smul, one_smul, Equiv.apply_symm_apply]

theorem discAction_eq_of_pglTwoAd_eq {g h : slTwo.points ℝ} (e : pglTwoAd ℝ g = pglTwoAd ℝ h) :
    discAction (g : GL (Fin 2) ℝ) = discAction (h : GL (Fin 2) ℝ) := by
  have hk : pglTwoAd ℝ (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have hm : adMat (((h⁻¹ * g : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← pglTwoAd_val, hk]; rfl
  have he : ((h⁻¹ * g : slTwo.points ℝ) : GL (Fin 2) ℝ) = 1 ∨
      ((h⁻¹ * g : slTwo.points ℝ) : GL (Fin 2) ℝ) = -1 := by
    rcases eq_one_or_neg_one_of_adMat hm ((mem_slTwo_points ℝ _).1 (h⁻¹ * g).2) with e' | e'
    · exact Or.inl (Units.ext e')
    · exact Or.inr (Units.ext e')
  have hg : (g : GL (Fin 2) ℝ) = h * ((h⁻¹ * g : slTwo.points ℝ) : GL (Fin 2) ℝ) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  rcases he with e' | e' <;> rw [hg, e', map_mul]
  · rw [map_one, mul_one]
  · rw [discAction_neg_one, mul_one]

/-- A lift `g ∈ SL₂(ℝ)` of `x ∈ PGL₂(ℝ)⁺`, `Ad g = x`. -/
def liftSL (x : pglTwo.realPlus) : slTwo.points ℝ := (exists_lift_of_mem_realPlus x.2).choose

theorem pglTwoAd_liftSL (x : pglTwo.realPlus) :
    (pglTwoAd ℝ (liftSL x) : GL (Fin 3) ℝ) = x :=
  (exists_lift_of_mem_realPlus x.2).choose_spec

theorem discAction_liftSL {x : pglTwo.realPlus} {g : slTwo.points ℝ}
    (h : (pglTwoAd ℝ g : GL (Fin 3) ℝ) = x) :
    discAction (liftSL x : GL (Fin 2) ℝ) = discAction (g : GL (Fin 2) ℝ) :=
  discAction_eq_of_pglTwoAd_eq (Subtype.ext ((pglTwoAd_liftSL x).trans h.symm))

/-- `PGL₂(ℝ)⁺ = Ad(SL₂(ℝ))` acting on `D` by the Möbius maps of its lifts to `SL₂(ℝ)`. -/
def planeAct : pglTwo.realPlus →* Equiv.Perm disc where
  toFun x := discAction (liftSL x : GL (Fin 2) ℝ)
  map_one' := by
    rw [discAction_liftSL (g := 1) (by rw [map_one]; rfl)]
    exact map_one _
  map_mul' x y := by
    rw [discAction_liftSL (g := liftSL x * liftSL y) (by
      rw [map_mul, Subgroup.coe_mul, pglTwoAd_liftSL, pglTwoAd_liftSL]; rfl), Subgroup.coe_mul,
      map_mul]

theorem planeAct_apply (x : pglTwo.realPlus) :
    planeAct x = discAction (liftSL x : GL (Fin 2) ℝ) := rfl

theorem det_liftSL (x : pglTwo.realPlus) :
    (((liftSL x : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (mem_slTwo_points ℝ _).1 (liftSL x).2

theorem det_pos_liftSL (x : pglTwo.realPlus) : 0 < ((liftSL x : slTwo.points ℝ) :
    GL (Fin 2) ℝ).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_liftSL]; exact one_pos

theorem planeAct_mem_hol (x : pglTwo.realPlus) :
    planeAct x ∈ ComplexManifold.holomorphicAutomorphismGroup ℂ disc :=
  discAction_mem_hol (det_pos_liftSL x)

theorem hol_le_range_planeAct :
    ComplexManifold.holomorphicAutomorphismGroup ℂ disc ≤ planeAct.range := by
  intro f hf
  obtain ⟨h, hh⟩ := hol_le_range hf
  exact ⟨⟨_, pglTwoAd_mem_realPlus h⟩, (discAction_liftSL rfl).trans hh⟩

theorem isCompact_ker_planeAct : IsCompact (planeAct.ker : Set pglTwo.realPlus) := by
  have hsub : (planeAct.ker : Set pglTwo.realPlus) ⊆ {1} := by
    intro x hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker, planeAct_apply] at hx
    refine Subtype.ext ?_
    rw [← pglTwoAd_liftSL x]
    change adGL ℝ ((liftSL x : slTwo.points ℝ) : GL (Fin 2) ℝ) = 1
    rcases eq_one_or_neg_one_of_discAction (det_liftSL x) hx with e | e <;> rw [e]
    · exact map_one _
    · exact Units.ext (by rw [adGL_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [adMat])
  exact ((Set.finite_singleton 1).subset hsub).isCompact

/-- The Möbius map of `g = (a, b; c, d) ∈ SL₂(ℝ)` through `x = Ad g` only: numerator
`(a w + b)(c w̄ + d)`. -/
def phiNum (x : Matrix (Fin 3) (Fin 3) ℝ) (w : ℂ) : ℂ :=
  -(x 0 1 : ℂ) * (w * (starRingEnd ℂ) w) + ((x 0 0 : ℂ) + 1) / 2 * w +
    ((x 0 0 : ℂ) - 1) / 2 * (starRingEnd ℂ) w + x 0 2

/-- Denominator `|c w + d|²`. -/
def phiDen (x : Matrix (Fin 3) (Fin 3) ℝ) (w : ℂ) : ℂ :=
  -(x 2 1 : ℂ) * (w * (starRingEnd ℂ) w) + (x 2 0 : ℂ) / 2 * (w + (starRingEnd ℂ) w) + x 2 2

theorem phi_adMat {g : GL (Fin 2) ℝ} (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (w : ℂ) :
    phiNum (adMat g) w = UpperHalfPlane.num g w * (starRingEnd ℂ) (UpperHalfPlane.denom g w) ∧
      phiDen (adMat g) w =
        UpperHalfPlane.denom g w * (starRingEnd ℂ) (UpperHalfPlane.denom g w) := by
  rw [Matrix.det_fin_two] at hg
  have hC : ((g 0 0 : ℝ) : ℂ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast hg
  constructor
  · simp [phiNum, adMat, UpperHalfPlane.num, UpperHalfPlane.denom]
    linear_combination ((starRingEnd ℂ) w - w) / 2 * hC
  · simp [phiDen, adMat, UpperHalfPlane.denom]
    ring

theorem planeAct_val (x : pglTwo.realPlus) (z : disc) :
    (planeAct x z : ℂ) = cayley (phiNum ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      (cayleyInv z) / phiDen ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv z)) := by
  rw [planeAct_apply, discAction_apply (det_pos_liftSL x), discMap, ← pglTwoAd_liftSL x,
    pglTwoAd_val]
  obtain ⟨h1, h2⟩ := phi_adMat (det_liftSL x) (cayleyInv z)
  rw [h1, h2, mul_div_mul_right]
  exact (map_ne_zero _).2 (UpperHalfPlane.denom_ne_zero_of_im _ (cayleyInv_im_pos z.2).ne')

theorem phiDen_ne_zero (x : pglTwo.realPlus) (z : disc) :
    phiDen ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv z) ≠ 0 := by
  rw [← pglTwoAd_liftSL x, pglTwoAd_val, (phi_adMat (det_liftSL x) _).2]
  have h := UpperHalfPlane.denom_ne_zero_of_im (((liftSL x : slTwo.points ℝ) : GL (Fin 2) ℝ))
    (cayleyInv_im_pos z.2).ne'
  exact mul_ne_zero h ((map_ne_zero _).2 h)

theorem phi_add_I_ne_zero (x : pglTwo.realPlus) (z : disc) :
    phiNum ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv z) /
      phiDen ((x : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv z) + Complex.I ≠ 0 := by
  rw [← pglTwoAd_liftSL x, pglTwoAd_val, (phi_adMat (det_liftSL x) _).1,
    (phi_adMat (det_liftSL x) _).2, mul_div_mul_right]
  · exact add_I_ne_zero (im_div_pos (det_pos_liftSL x) (cayleyInv_im_pos z.2))
  · exact (map_ne_zero _).2 (UpperHalfPlane.denom_ne_zero_of_im _ (cayleyInv_im_pos z.2).ne')

theorem continuous_planeAct :
    Continuous fun p : pglTwo.realPlus × disc => planeAct p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ fun p : pglTwo.realPlus × disc => planeAct p.1 p.2) = fun p =>
      cayley (phiNum ((p.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv p.2) /
        phiDen ((p.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv p.2)) :=
    funext fun p => planeAct_val p.1 p.2
  rw [e]
  have hent : ∀ i j, Continuous fun p : pglTwo.realPlus × disc =>
      ((((p.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ) := fun i j =>
    Complex.continuous_ofReal.comp
      ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_elem i j)
  have hz : Continuous fun p : pglTwo.realPlus × disc => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hw : Continuous fun p : pglTwo.realPlus × disc => cayleyInv p.2 :=
    (continuous_const.mul (continuous_const.add hz)).div (continuous_const.sub hz)
      fun p => one_sub_ne_zero p.2.2
  have hc : Continuous fun p : pglTwo.realPlus × disc => (starRingEnd ℂ) (cayleyInv p.2) :=
    Complex.continuous_conj.comp hw
  have hnum : Continuous fun p : pglTwo.realPlus × disc =>
      phiNum ((p.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv p.2) :=
    ((((hent 0 1).neg.mul (hw.mul hc)).add ((((hent 0 0).add continuous_const).div_const 2).mul
      hw)).add ((((hent 0 0).sub continuous_const).div_const 2).mul hc)).add (hent 0 2)
  have hden : Continuous fun p : pglTwo.realPlus × disc =>
      phiDen ((p.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) (cayleyInv p.2) :=
    (((hent 2 1).neg.mul (hw.mul hc)).add (((hent 2 0).div_const 2).mul (hw.add hc))).add
      (hent 2 2)
  have hv := hnum.div hden fun p => phiDen_ne_zero p.1 p.2
  exact (hv.sub continuous_const).div (hv.add continuous_const)
    fun p => phi_add_I_ne_zero p.1 p.2

theorem map_mem_pglTwo {q : GL (Fin 3) ℚ} (hq : q ∈ pglTwo.points ℚ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q ∈ pglTwo.points ℝ := by
  obtain ⟨hdet, hform⟩ := (mem_pglTwo_points _).1 hq
  rw [mem_pglTwo_points]
  have e : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q : GL (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = (algebraMap ℚ ℝ).mapMatrix (q : Matrix (Fin 3) (Fin 3) ℚ) := rfl
  have hJ : (algebraMap ℚ ℝ).mapMatrix (formJ ℚ) = formJ ℝ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [formJ]
  rw [e]
  refine ⟨by rw [← RingHom.map_det, hdet, map_one], ?_⟩
  have := congrArg (algebraMap ℚ ℝ).mapMatrix hform
  rwa [map_mul, map_mul, hJ, RingHom.mapMatrix_apply (M := (q : Matrix (Fin 3) (Fin 3) ℚ)ᵀ),
    Matrix.transpose_map, ← RingHom.mapMatrix_apply] at this

theorem rationalPlus_iff {q : GL (Fin 3) ℚ} (hq : q ∈ pglTwo.points ℚ) :
    q ∈ pglTwo.rationalPlus ↔ 0 < sheetSum ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q :
      GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨fun h => (mem_realPlus_iff ⟨_, map_mem_pglTwo hq⟩).1 h.2,
    fun h => ⟨hq, (mem_realPlus_iff ⟨_, map_mem_pglTwo hq⟩).2 h⟩⟩

/-- `PGL₂(ℚ)⁺` has index `2` in `PGL₂(ℚ)`: `w = diag(1, -1, -1)` changes the sign of `σ`. -/
theorem relIndex_rationalPlus : pglTwo.rationalPlus.relIndex (pglTwo.points ℚ) ≠ 0 := by
  have key : ∀ b : pglTwo.points ℚ,
      Xor ((b * ⟨wMat ℚ, wMat_mem ℚ⟩ : pglTwo.points ℚ) ∈
        pglTwo.rationalPlus.subgroupOf (pglTwo.points ℚ))
      (b ∈ pglTwo.rationalPlus.subgroupOf (pglTwo.points ℚ)) := by
    intro b
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change Xor ((b : GL (Fin 3) ℚ) * wMat ℚ ∈ pglTwo.rationalPlus) ((b : GL (Fin 3) ℚ) ∈ _)
    rw [rationalPlus_iff (mul_mem b.2 (wMat_mem ℚ)), rationalPlus_iff b.2]
    have hs : sheetSum ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        ((b : GL (Fin 3) ℚ) * wMat ℚ) : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        -sheetSum ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (b : GL (Fin 3) ℚ) :
          GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [map_mul, map_wMat]
      simp [sheetSum, wMat, Matrix.mul_apply, Fin.sum_univ_succ]
      ring
    have hne := (mem_pglTwo_points _).1 (map_mem_pglTwo b.2)
    have hne' := sheetSum_ne_zero hne.1 hne.2
    rw [hs]
    rcases lt_or_gt_of_ne hne' with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff.2 ⟨_, key⟩]
  exact two_ne_zero

/-- The level `Γ = PGL₂(ℚ)⁺ ∩ Γ(5)`. -/
def level : Subgroup (GL (Fin 3) ℚ) :=
  pglTwo.points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 3 5 ⊓
    pglTwo.rationalPlus

theorem isArithmetic_level :
    Matrix.GeneralLinearGroup.IsArithmeticSubgroup (pglTwo.points ℚ) level := by
  have hΛI : Matrix.GeneralLinearGroup.principalCongruenceSubgroup 3 5 ≤
      Matrix.GeneralLinearGroup.integralSubgroup 3 := by
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  have hle : level ≤ pglTwo.points ℚ ⊓ Matrix.GeneralLinearGroup.integralSubgroup 3 :=
    fun q hq => ⟨hq.1.1, hΛI hq.1.2⟩
  refine ⟨fun q hq => hq.1.1, ?_, Subgroup.relIndex_eq_one.2 hle ▸ one_ne_zero⟩
  refine Subgroup.relIndex_inf_ne_zero ?_
    (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) relIndex_rationalPlus)
  have he : pglTwo.points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 3 5 =
      Matrix.GeneralLinearGroup.principalCongruenceSubgroup 3 5 ⊓
        (pglTwo.points ℚ ⊓ Matrix.GeneralLinearGroup.integralSubgroup 3) := by
    ext x
    simp only [Subgroup.mem_inf]
    exact ⟨fun h => ⟨h.2, h.1, hΛI h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [he, Subgroup.inf_relIndex_right]
  refine mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) ?_
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroup,
    Matrix.GeneralLinearGroup.integralSubgroup, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ (fun a b h => Units.ext
      (Matrix.map_injective Int.cast_injective (congrArg Units.val h))),
    Subgroup.relIndex_top_right, Subgroup.index_ker]
  exact Nat.card_pos.ne'

theorem le_rationalPlus_slTwo : slTwo.principalCongruenceSubgroup 5 ≤ slTwo.rationalPlus :=
  fun _ hq => ⟨hq.1, ⟨_, map_mem_slTwo hq.1⟩, mem_slTwoRealPlus _, rfl⟩

theorem pglTwoAd_mem_level (g : slTwo.points ℚ)
    (hg : (g : GL (Fin 2) ℚ) ∈ slTwo.principalCongruenceSubgroup 5) :
    (pglTwoAd ℚ g : GL (Fin 3) ℚ) ∈ level := by
  obtain ⟨-, Y, hY, hYg⟩ := hg
  refine ⟨⟨(pglTwoAd ℚ g).2, adGL ℤ Y, ?_, ?_⟩, (pglTwoAd ℚ g).2, ?_⟩
  · exact MonoidHom.mem_ker.2 (by rw [map_adGL, MonoidHom.mem_ker.1 hY, map_one])
  · rw [map_adGL, hYg]; rfl
  · show Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (pglTwoAd ℚ g : GL (Fin 3) ℚ) ∈
      pglTwo.realPlus
    rw [map_pglTwoAd]
    exact pglTwoAd_mem_realPlus _

open Matrix.GeneralLinearGroup.AlgebraicSubgroup

/-- `u₀ = 0`, `u₁ = 1`, `u_{n+2} = t u_{n+1} - u_n`. -/
def tseq (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * tseq t (n + 1) - tseq t n

theorem pow_succ_tseq (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) (n : ℕ) :
    M ^ (n + 1) = tseq M.trace (n + 1) • M - tseq M.trace n • 1 := by
  have hcay : M * M = M.trace • M - 1 := by
    rw [Matrix.det_fin_two] at hdet
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace_fin_two] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hdet
  induction n with
  | zero => simp [tseq]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hcay]
    simp only [tseq]
    module

theorem tseq_growth {t : ℝ} (ht : 2 ≤ |t|) (n : ℕ) : |tseq t n| + 1 ≤ |tseq t (n + 1)| := by
  induction n with
  | zero => simp [tseq]
  | succ n ih =>
    show |tseq t (n + 1)| + 1 ≤ |t * tseq t (n + 1) - tseq t n|
    have h1 : |t * tseq t (n + 1)| = |t| * |tseq t (n + 1)| := abs_mul _ _
    have h2 := abs_sub_abs_le_abs_sub (t * tseq t (n + 1)) (tseq t n)
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (abs_nonneg (tseq t (n + 1)))]

theorem tseq_ne_zero {t : ℝ} (ht : 2 ≤ |t|) {m : ℕ} (hm : 0 < m) : tseq t m ≠ 0 := by
  have h : ∀ n : ℕ, (n : ℝ) ≤ |tseq t n| := by
    intro n
    induction n with
    | zero => simp [tseq]
    | succ n ih => push_cast; linarith [tseq_growth ht n]
  exact abs_pos.1 (lt_of_lt_of_le (by exact_mod_cast hm) (h m))

/-- A real `2 × 2` matrix of determinant `1` and `|tr| ≥ 2` with `M^m = ±1`, `m > 0`, is `±1`. -/
theorem eq_one_or_neg_one_of_pow {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    (ht : 2 ≤ |M.trace|) {m : ℕ} (hm : 0 < m) (h : M ^ m = 1 ∨ M ^ m = -1) :
    M = 1 ∨ M = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ_tseq M hdet] at h
  have hs1 := tseq_ne_zero ht (Nat.succ_pos n)
  obtain ⟨e, he⟩ : ∃ e : ℝ, tseq M.trace (n + 1) • M - tseq M.trace n • 1 = e • 1 := by
    rcases h with h | h
    · exact ⟨1, by rw [h, one_smul]⟩
    · exact ⟨-1, by rw [h, neg_smul, one_smul]⟩
  set c := (tseq M.trace (n + 1))⁻¹ * (tseq M.trace n + e)
  have h2 : tseq M.trace (n + 1) • M = (tseq M.trace n + e) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_smul, ← he]; abel
  have hc : M = c • 1 := by
    calc M = (tseq M.trace (n + 1))⁻¹ • (tseq M.trace (n + 1) • M) := by
          rw [smul_smul, inv_mul_cancel₀ hs1, one_smul]
      _ = c • 1 := by rw [h2, smul_smul]
  have hc2 : (c - 1) * (c + 1) = 0 := by
    have := hdet
    rw [hc, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at this
    linear_combination this
  rcases mul_eq_zero.1 hc2 with e1 | e1
  · left; rw [hc, show c = 1 by linear_combination e1, one_smul]
  · right; rw [hc, show c = -1 by linear_combination e1, neg_smul, one_smul]

theorem trace_adMat (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (adMat M).trace = M.trace ^ 2 - M.det := by
  simp [adMat, Matrix.trace_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

theorem torsionFree_level :
    ∀ γ ∈ levelImage planeAct level, IsOfFinOrder γ → γ = 1 := by
  rintro _ ⟨y, hy, rfl⟩ hfin
  have hy' : (y : GL (Fin 3) ℝ) ∈ level.map (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) :=
    hy
  obtain ⟨q, ⟨⟨-, Y, hY, rfl⟩, -⟩, hqy⟩ := hy'
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set g := liftSL y
  rw [planeAct_apply, ← map_pow] at hpow
  have hgm : (((g ^ m).1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (mem_slTwo_points ℝ _).1 (g ^ m).2
  have hpm := eq_one_or_neg_one_of_discAction (g := (g : GL (Fin 2) ℝ) ^ m) (by
    simpa using hgm) hpow
  by_cases ht : 2 ≤ |((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · have hM := eq_one_or_neg_one_of_pow (det_liftSL y) ht hm (by
      rcases hpm with e | e
      · left; rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
      · right; rw [← Units.val_pow_eq_pow_val, e, Units.val_neg, Units.val_one])
    rw [planeAct_apply]
    rcases hM with e | e
    · rw [show (g : GL (Fin 2) ℝ) = 1 from Units.ext e, map_one]
    · rw [show (g : GL (Fin 2) ℝ) = -1 from Units.ext (by rw [e, Units.val_neg, Units.val_one]),
        discAction_neg_one]
  · exfalso
    push Not at ht
    have htr := trace_adMat ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [det_liftSL, ← pglTwoAd_val, pglTwoAd_liftSL, ← hqy] at htr
    have hT : (((Y : Matrix (Fin 3) (Fin 3) ℤ) 0 0 + (Y : Matrix (Fin 3) (Fin 3) ℤ) 1 1 +
        (Y : Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ℤ) : ℝ) =
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 1 := by
      rw [← htr, Matrix.trace_fin_three]
      simp [Matrix.GeneralLinearGroup.map]
    have h5 : (((Y : Matrix (Fin 3) (Fin 3) ℤ) 0 0 + (Y : Matrix (Fin 3) (Fin 3) ℤ) 1 1 +
        (Y : Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ℤ) : ZMod 5) = 3 := by
      have hk := MonoidHom.mem_ker.1 hY
      have d0 := congrArg
        (fun M : GL (Fin 3) (ZMod 5) => (M : Matrix (Fin 3) (Fin 3) (ZMod 5)) 0 0) hk
      have d1 := congrArg
        (fun M : GL (Fin 3) (ZMod 5) => (M : Matrix (Fin 3) (Fin 3) (ZMod 5)) 1 1) hk
      have d2 := congrArg
        (fun M : GL (Fin 3) (ZMod 5) => (M : Matrix (Fin 3) (Fin 3) (ZMod 5)) 2 2) hk
      simp [Matrix.GeneralLinearGroup.map] at d0 d1 d2
      push_cast
      rw [d0, d1, d2]
      rfl
    generalize ((Y : Matrix (Fin 3) (Fin 3) ℤ) 0 0 + (Y : Matrix (Fin 3) (Fin 3) ℤ) 1 1 +
        (Y : Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ℤ) = T at hT h5
    have hlo : -1 ≤ T := by
      have hsq := sq_nonneg ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace
      have : (-1 : ℝ) ≤ T := by rw [hT]; linarith
      exact_mod_cast this
    have hhi : T ≤ 2 := by
      have : (T : ℝ) < 3 := by
        rw [hT]
        have := abs_lt.1 ht
        nlinarith
      have : T < 3 := by exact_mod_cast this
      omega
    interval_cases T <;> revert h5 <;> decide

/-- **Model: the connected Shimura variety of `(SL₂, ℋ)`** (Milne, *Introduction to Shimura
varieties*, Example 4.14(a) and Definition 4.10): `G = SL₂ ⊆ GL₂` (of noncompact type,
`isNoncompactType_slTwo`), `G^ad = PGL₂ = SO(q) ⊆ GL₃`
(`q = a² + bc` on `sl₂`), `ad` the conjugation action of `SL₂` on `sl₂` (onto `PGL₂(ℂ)` with kernel
`{±1} = Z(SL₂(ℂ))`), `D` the unit disc with `PGL₂(ℝ)⁺ = Ad(SL₂(ℝ))` acting by Möbius maps
(`Hol(D) = PGL₂(ℝ)⁺`, trivial kernel), and the level `Γ = PGL₂(ℚ)⁺ ∩ Γ(5)`: arithmetic, containing
`Ad Γ(5)` for the congruence subgroup `Γ(5) ⊆ SL₂(ℚ) = SL₂(ℚ)⁺`, with torsion-free image in
`Hol(D)`. `D(Γ)` is a modular curve. Catalogue: nt-def-connected-shimura-variety -/
theorem isConnectedShimuraLevel_modular :
    IsConnectedShimuraLevel (E := ℂ) (D := disc) pglTwoAd planeAct level where
  ad_natural := pglTwoAd_natural
  surjective_ad := surjective_pglTwoAd_complex
  ker_ad := ker_pglTwoAd_complex
  isNoncompactType := isNoncompactType_slTwo
  isBoundedSymmetricDomain := isBoundedSymmetricDomain_ball
  continuous_act := continuous_planeAct
  range_le := by
    rintro _ ⟨x, rfl⟩
    exact planeAct_mem_hol x
  relIndex_ne_zero := Subgroup.relIndex_eq_one.2 hol_le_range_planeAct ▸ one_ne_zero
  isCompact_ker := isCompact_ker_planeAct
  le_rationalPlus := inf_le_right
  isArithmetic := isArithmetic_level
  exists_congruence := by
    refine ⟨_, ?_, le_rationalPlus_slTwo, pglTwoAd_mem_level⟩
    exact ⟨inf_le_left, 5, by norm_num, le_rfl,
      ne_of_eq_of_ne (Subgroup.relIndex_eq_one.2 le_rfl) one_ne_zero⟩
  torsionFree := torsionFree_level

theorem ramifiedPlaces_isEmpty (v : QuaternionAlgebra.ramifiedPlaces (-1 : ℚ) 3) : False := by
  obtain ⟨v, -, hv⟩ := v
  simp at hv
  linarith

theorem mem_splitPlaces (v : ℚ →+* ℝ) : v ∈ QuaternionAlgebra.splitPlaces (-1 : ℚ) 3 := by
  simp [QuaternionAlgebra.splitPlaces]

/-- The real place of `ℚ`, split in `ℍ[ℚ,-1,3]`. -/
def realPlace : QuaternionAlgebra.splitPlaces (-1 : ℚ) 3 :=
  ⟨Rat.castHom ℝ, mem_splitPlaces _⟩

theorem eq_realPlace (v : QuaternionAlgebra.splitPlaces (-1 : ℚ) 3) : v = realPlace :=
  Subtype.ext (RingHom.ext_rat _ _)

/-- `ℝ ⊗_ℚ ℚ ≅ ℝ`. -/
abbrev tensorRid : ℝ ⊗[ℚ] ℚ ≃ₐ[ℝ] ℝ := Algebra.TensorProduct.rid ℚ ℝ ℝ

/-- The quaternion algebra `ℍ[ℝ ⊗_ℚ ℚ, -1, 3]` of the structure. -/
abbrev realQuat : Type :=
  ℍ[ℝ ⊗[ℚ] ℚ, (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] ℝ ⊗[ℚ] ℚ) (-1), 0,
    (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℚ] ℝ ⊗[ℚ] ℚ) 3]

/-- `w + x i + y j + z k ↦ (w + √3 y, -x + √3 z; x + √3 z, w - √3 y)`. -/
def toMatrix (q : realQuat) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![tensorRid q.re + √3 * tensorRid q.imJ, -tensorRid q.imI + √3 * tensorRid q.imK;
    tensorRid q.imI + √3 * tensorRid q.imK, tensorRid q.re - √3 * tensorRid q.imJ]

/-- The inverse of `toMatrix`. -/
def ofMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : realQuat :=
  ⟨tensorRid.symm ((M 0 0 + M 1 1) / 2), tensorRid.symm ((M 1 0 - M 0 1) / 2),
    tensorRid.symm ((M 0 0 - M 1 1) / (2 * √3)), tensorRid.symm ((M 0 1 + M 1 0) / (2 * √3))⟩

theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The isomorphism (27) `ℍ[ℝ ⊗_ℚ ℚ, -1, 3] ≅ M₂(ℝ)`. -/
def quatMatrixEquiv : realQuat ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv q := by
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    ext <;> simp only [ofMatrix, toMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
      apply tensorRid.injective <;> simp only [AlgEquiv.apply_symm_apply] <;> field_simp <;> ring
  right_inv M := by
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ofMatrix, toMatrix] <;> field_simp <;> ring
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [sqrt_three_sq]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, Algebra.algebraMap_eq_smul_one]

/-- `M₂(ℝ) ≅ (ramified places → ℍ) × (split places → M₂(ℝ))` for `ℍ[ℚ,-1,3]`: no ramified place,
one split place. -/
def placesEquiv : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ]
    (QuaternionAlgebra.ramifiedPlaces (-1 : ℚ) 3 → ℍ[ℝ]) ×
      (QuaternionAlgebra.splitPlaces (-1 : ℚ) 3 → Matrix (Fin 2) (Fin 2) ℝ) where
  toFun M := (fun v => (ramifiedPlaces_isEmpty v).elim, fun _ => M)
  invFun f := f.2 realPlace
  left_inv _ := rfl
  right_inv f := by
    refine Prod.ext (funext fun v => (ramifiedPlaces_isEmpty v).elim) (funext fun v => ?_)
    rw [eq_realPlace v]
  map_mul' _ _ := Prod.ext (funext fun v => (ramifiedPlaces_isEmpty v).elim) rfl
  map_add' _ _ := Prod.ext (funext fun v => (ramifiedPlaces_isEmpty v).elim) rfl
  commutes' _ := Prod.ext (funext fun v => (ramifiedPlaces_isEmpty v).elim) rfl

/-- The connected Shimura datum of the indefinite quaternion algebra `B = ℍ[ℚ,-1,3]` over
`F = ℚ` (Milne, Example 4.14(c)): `B` is a division algebra (`3` is not a sum of two squares),
ramified at `2` and `3`, split at the real place; (27) is `ℍ[ℝ,-1,3] ≅ M₂(ℝ)`,
`i ↦ (0,-1;1,0)`, `j ↦ (√3,0;0,-√3)`. `G(ℝ) ≅ SL₂(ℝ)`, `D = ℋ`, `Sh°` is a Shimura curve. Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove -/
def quaternionicShimuraDatum : QuaternionicShimuraDatum ℚ where
  a := -1
  b := 3
  a_ne_zero := by norm_num
  b_ne_zero := by norm_num
  split_nonempty := ⟨_, mem_splitPlaces (Rat.castHom ℝ)⟩
  realIso := quatMatrixEquiv.trans placesEquiv

end NT.Witnesses.AlgebraicGeometry.Shimura.Connected
