/-
The representations in SL(2, ℂ) of the Dehn fillings of the figure-eight knot.
-/
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Matrices
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Parameters
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Representations of the fillings of the figure-eight knot

For `p ≠ 0` a pair `A`, `B` in `SL(2, ℂ)` with the relations of the `p / q`
filling of the figure-eight knot is either diagonal, `A = B`, or conjugate to a pair of triangular
matrices at a parameter `(m, t)`: this is `Skein.FigureEightFilling.eq_or_exists_conj_triangular`.
-/

open Matrix

namespace Skein

namespace FigureEightFilling

section Ring

variable {R : Type*} [CommRing R]

/-- Conjugate matrices of determinant one have the same trace. -/
theorem trace_conj (P X : SpecialLinearGroup (Fin 2) R) :
    ((P * X * P⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (X : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    ← mul_assoc, inv_mul_cancel, one_mul]

/-- The two matrices of a pair with the figure-eight relation have the same trace. -/
theorem Related.trace_eq {A B : SpecialLinearGroup (Fin 2) R} (h : Related A B) :
    (B : Matrix (Fin 2) (Fin 2) R).trace = (A : Matrix (Fin 2) (Fin 2) R).trace := by
  obtain ⟨w, hw⟩ := h.exists_eq_conj
  rw [hw, trace_conj]

/-- The trace of `upperMatrix m n c h` is `m + n`. -/
theorem trace_upperMatrix (m n c : R) (h : m * n = 1) :
    (upperMatrix m n c h : Matrix (Fin 2) (Fin 2) R).trace = m + n := by
  simp [coe_upperMatrix, Matrix.trace_fin_two]

/-- The trace of `lowerMatrix m n d h` is `m + n`. -/
theorem trace_lowerMatrix (m n d : R) (h : m * n = 1) :
    (lowerMatrix m n d h : Matrix (Fin 2) (Fin 2) R).trace = m + n := by
  simp [coe_lowerMatrix, Matrix.trace_fin_two]

/-- The trace of the product of the two triangular matrices. -/
theorem trace_upperMatrix_mul_lowerMatrix (m n c d : R) (h : m * n = 1) :
    ((upperMatrix m n c h * lowerMatrix m n d h : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace = m ^ 2 + n ^ 2 + c * d := by
  simp [SpecialLinearGroup.coe_mul, coe_upperMatrix, coe_lowerMatrix, Matrix.trace_fin_two]
  ring

/-- A matrix of determinant one with invertible upper right entry and trace `m + n` is conjugate by
a lower unipotent matrix to an upper triangular one with diagonal `(m, n)`. -/
theorem exists_conj_upperMatrix {A : SpecialLinearGroup (Fin 2) R} {m n : R} (h : m * n = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) R).trace = m + n)
    (hb : IsUnit ((A : Matrix (Fin 2) (Fin 2) R) 0 1)) :
    ∃ s : R, s * (A : Matrix (Fin 2) (Fin 2) R) 0 1 = (A : Matrix (Fin 2) (Fin 2) R) 0 0 - m ∧
      lowerMatrix 1 1 s (one_mul 1) * A * (lowerMatrix 1 1 s (one_mul 1))⁻¹ =
        upperMatrix m n ((A : Matrix (Fin 2) (Fin 2) R) 0 1) h := by
  obtain ⟨e, he⟩ := hb.exists_left_inv
  refine ⟨((A : Matrix (Fin 2) (Fin 2) R) 0 0 - m) * e, by rw [mul_assoc, he, mul_one], ?_⟩
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_lowerMatrix, coe_upperMatrix, Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) R),
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> grind

/-- A matrix of determinant one with invertible lower left entry and trace `m + n` is conjugate by
an upper unipotent matrix to a lower triangular one with diagonal `(m, n)`. -/
theorem exists_conj_lowerMatrix {B : SpecialLinearGroup (Fin 2) R} {m n : R} (h : m * n = 1)
    (htr : (B : Matrix (Fin 2) (Fin 2) R).trace = m + n)
    (hc : IsUnit ((B : Matrix (Fin 2) (Fin 2) R) 1 0)) :
    ∃ r : R, upperMatrix 1 1 r (one_mul 1) * B * (upperMatrix 1 1 r (one_mul 1))⁻¹ =
        lowerMatrix m n ((B : Matrix (Fin 2) (Fin 2) R) 1 0) h := by
  obtain ⟨e, he⟩ := hc.exists_left_inv
  refine ⟨(m - (B : Matrix (Fin 2) (Fin 2) R) 0 0) * e, ?_⟩
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_lowerMatrix, coe_upperMatrix, Matrix.eta_fin_two (B : Matrix (Fin 2) (Fin 2) R),
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> grind

/-- Conjugation by an upper unipotent matrix keeps an upper triangular matrix upper triangular,
with the same diagonal. -/
theorem conj_upperMatrix (m n c r : R) (h : m * n = 1) :
    upperMatrix 1 1 r (one_mul 1) * upperMatrix m n c h * (upperMatrix 1 1 r (one_mul 1))⁻¹ =
      upperMatrix m n (c + r * (n - m)) h := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upperMatrix,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- For two upper triangular matrices with the same diagonal the figure-eight relation says that
`u - 3` annihilates the difference of their upper right entries. -/
theorem sub_mul_eq_zero_of_related {m n a b : R} (h : m * n = 1)
    (hr : Related (upperMatrix m n a h) (upperMatrix m n b h)) :
    (b - a) * (m ^ 2 + n ^ 2 - 3) = 0 := by
  have h01 := congrFun (congrFun (congrArg Subtype.val hr) 0) 1
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upperMatrix,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two] at h01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  grind

/-- For two upper triangular matrices with the same diagonal the longitude word is unipotent. -/
theorem longitudeWord_upperMatrix_apply (m n a b : R) (h : m * n = 1) :
    ((longitudeWord (upperMatrix m n a h) (upperMatrix m n b h) :
      SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    ((longitudeWord (upperMatrix m n a h) (upperMatrix m n b h) :
      SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
  simp only [longitudeWord, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_upperMatrix, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> grind

/-- The upper right entry of the longitude word at the two triangular matrices with diagonal
`(m, m)`, `m * m = 1`, when Riley's relation vanishes. -/
theorem longitudeWord_apply_zero_one {m c d : R} (h : m * m = 1)
    (hφ : rileyRel m m (c * d) = 0) :
    ((longitudeWord (upperMatrix m m c h) (lowerMatrix m m d h) :
      SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 =
      -2 * m * c * (c * d) * (1 + c * d) := by
  unfold rileyRel at hφ
  simp only [longitudeWord, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_upperMatrix, coe_lowerMatrix, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  grind

/-- On upper triangular matrices with diagonal of square one the product of the two upper entries
is additive. -/
theorem mul_apply_zero_one_mul {X Y : SpecialLinearGroup (Fin 2) R}
    (hX : (X : Matrix (Fin 2) (Fin 2) R) 0 0 * (X : Matrix (Fin 2) (Fin 2) R) 0 0 = 1)
    (hY : (Y : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((X * Y : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 *
        ((X * Y : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (X : Matrix (Fin 2) (Fin 2) R) 0 1 * (X : Matrix (Fin 2) (Fin 2) R) 0 0 +
        (Y : Matrix (Fin 2) (Fin 2) R) 0 1 * (Y : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  have hdet := Y.det_coe
  rw [Matrix.det_fin_two, hY, mul_zero, sub_zero] at hdet
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hY, mul_zero,
    add_zero]
  grind

/-- The product of the two upper entries of an integer power of an upper triangular matrix with
diagonal of square one is the multiple of that of the matrix. -/
theorem zpow_apply_zero_one {X : SpecialLinearGroup (Fin 2) R} (u : Rˣ) (hu2 : u * u = 1)
    (hX : (X : Matrix (Fin 2) (Fin 2) R) 1 0 = 0)
    (hu : (X : Matrix (Fin 2) (Fin 2) R) 0 0 = u) (k : ℤ) :
    ((X ^ k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 *
        ((X ^ k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 =
      k * ((X : Matrix (Fin 2) (Fin 2) R) 0 1 * (X : Matrix (Fin 2) (Fin 2) R) 0 0) := by
  have hsq : ∀ j : ℤ, ((X ^ j : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 *
      ((X ^ j : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := fun j => by
    rw [(zpow_apply_of_apply_one_zero hX u hu j).2, ← Units.val_mul, ← mul_zpow, hu2, one_zpow,
      Units.val_one]
  have h10 : ∀ j : ℤ, ((X ^ j : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 =
      0 := fun j => (zpow_apply_of_apply_one_zero hX u hu j).1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, mul_apply_zero_one_mul (hsq _) hX, ih]
    push_cast
    ring
  | pred k ih =>
    have hstep := mul_apply_zero_one_mul (hsq (-(k : ℤ) - 1)) hX
    rw [← zpow_add_one, sub_add_cancel, ih] at hstep
    linear_combination (norm := (push_cast; ring1)) -hstep

end Ring

variable {p q : ℤ}

/-- The slope equation at the upper left entries, over the complex numbers. -/
theorem zpow_mul_zpow_eq_one {X Y : SpecialLinearGroup (Fin 2) ℂ} {x y : ℂ}
    (hX : (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) (hY : (Y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (hx : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = x) (hy : (Y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : X ^ p * Y ^ q = 1) : x ^ p * y ^ q = 1 := by
  simpa using congrArg Units.val
    (units_zpow_mul_zpow_eq_one hX hY (Units.mk0 x hx0) (Units.mk0 y hy0) hx hy h)

/-- A pair of upper triangular matrices with the relations of the filling is a pair of equal
matrices. -/
theorem eq_of_isFillingPair_upperMatrix (hp : p ≠ 0) {m n a b : ℂ} (h : m * n = 1)
    (hf : IsFillingPair p q (upperMatrix m n a h) (upperMatrix m n b h)) : b = a := by
  obtain ⟨hl1, hl0⟩ := longitudeWord_upperMatrix_apply m n a b h
  have hs := zpow_mul_zpow_eq_one (x := m) (y := 1) (by simp [coe_upperMatrix]) hl1
    (by simp [coe_upperMatrix]) hl0 (left_ne_zero_of_mul_eq_one h) one_ne_zero hf.2
  rw [one_zpow, mul_one] at hs
  rcases mul_eq_zero.1 (sub_mul_eq_zero_of_related h hf.1) with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd (sub_eq_zero.1 h') (sq_add_sq_ne_three hp h hs)

/-- A pair of triangular matrices, the second not diagonal, with the relations of the filling
sits at a parameter. -/
theorem parameter_of_isFillingPair_triangular (hp : p ≠ 0) {m n c d : ℂ}
    (h : m * n = 1) (hd : d ≠ 0)
    (hf : IsFillingPair p q (upperMatrix m n c h) (lowerMatrix m n d h)) :
    c ≠ 0 ∧ m ^ 2 ≠ 1 ∧ rileyRel m n (c * d) = 0 ∧
      m ^ p * longitudeEntry m n (c * d) ^ q = 1 := by
  have hm0 : m ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hφ : rileyRel m n (c * d) = 0 :=
    (mul_eq_zero.1 (mul_rileyRel_eq_zero h hf.1)).resolve_left (mul_ne_zero hm0 hd)
  obtain ⟨hl1, hl0⟩ := longitudeWord_apply h hφ
  have hs := zpow_mul_zpow_eq_one (x := m) (y := longitudeEntry m n (c * d))
    (by simp [coe_upperMatrix]) hl1 (by simp [coe_upperMatrix]) hl0 hm0
    (left_ne_zero_of_mul_eq_one (longitudeEntry_mul_swap_eq_one h hφ)) hf.2
  have hc : c ≠ 0 := by
    rintro rfl
    have hl : longitudeEntry m n (0 * d) = 1 := by
      unfold longitudeEntry
      unfold rileyRel at hφ
      grind
    rw [hl, one_zpow, mul_one] at hs
    refine sq_add_sq_ne_three hp h hs ?_
    unfold rileyRel at hφ
    linear_combination -hφ
  refine ⟨hc, fun hm2 => ?_, hφ, hs⟩
  have hnm : n = m := by linear_combination m * h - n * hm2
  subst hnm
  have hl : longitudeEntry n n (c * d) = -1 := by
    unfold longitudeEntry
    linear_combination (n * n) * h
  rw [hl] at hl0
  set u : ℂˣ := ⟨n, n, h, h⟩ with hu
  have hX := zpow_apply_zero_one (X := upperMatrix n n c h) u (Units.ext h)
    (by simp [coe_upperMatrix]) (by simp [coe_upperMatrix, hu]) p
  have hY := zpow_apply_zero_one (X := longitudeWord (upperMatrix n n c h) (lowerMatrix n n d h))
    (-1) (by simp) hl1 (by simpa using hl0) q
  have h1 := mul_apply_zero_one_mul
    (X := upperMatrix n n c h ^ p)
    (Y := longitudeWord (upperMatrix n n c h) (lowerMatrix n n d h) ^ q)
    (by rw [(zpow_apply_of_apply_one_zero (X := upperMatrix n n c h) (by simp [coe_upperMatrix]) u
        (by simp [coe_upperMatrix, hu]) p).2, ← Units.val_mul, ← mul_zpow,
        show u * u = 1 from Units.ext h, one_zpow, Units.val_one])
    (zpow_apply_of_apply_one_zero hl1 (-1) (by simpa using hl0) q).1
  rw [hf.2, hX, hY, longitudeWord_apply_zero_one h hφ, hl0] at h1
  simp [coe_upperMatrix] at h1
  unfold rileyRel at hφ
  have h2 : (p : ℂ) + 2 * q * (2 * (c * d) - 1) = 0 := by
    have hne : n * c ≠ 0 := mul_ne_zero hm0 hc
    refine (mul_eq_zero.1 ?_).resolve_left hne
    grind
  have h3 : ((2 * (c * d) - 1) ^ 2 : ℂ) = -3 := by grind
  have h4 : (p : ℂ) ^ 2 = -12 * (q : ℂ) ^ 2 := by
    linear_combination ((p : ℂ) - 2 * q * (2 * (c * d) - 1)) * h2 + 4 * (q : ℂ) ^ 2 * h3
  have h5 : p ^ 2 = -12 * q ^ 2 := by exact_mod_cast h4
  have h6 := pow_pos (abs_pos.2 hp) 2
  rw [sq_abs] at h6
  nlinarith [sq_nonneg q]

/-- A matrix of `SL(2, ℂ)` with trace `m + n`, `m * n = 1`, is conjugate to an upper triangular
matrix with diagonal `(m, n)`. -/
theorem exists_conj_upperMatrix_complex (A : SpecialLinearGroup (Fin 2) ℂ) {m n : ℂ}
    (h : m * n = 1) (htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ), P * A * P⁻¹ = upperMatrix m n c h := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have h0 : ((A : Matrix (Fin 2) (Fin 2) ℂ) - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    linear_combination hdet - h - m * htr
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e0 := congrFun hv0 0
  have e1 := congrFun hv0 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  obtain ⟨P, hP0, hP1⟩ := SL2Triangular.exists_first_column (v 0) (v 1) <| by
    by_contra hcon
    push Not at hcon
    exact hv (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
  obtain ⟨h10, h00⟩ := SL2Triangular.conj_apply_of_eigenvector A P m
    (by rw [hP0, hP1]; linear_combination e0) (by rw [hP0, hP1]; linear_combination e1)
  refine ⟨P⁻¹, (P⁻¹ * A * P) 0 1, ?_⟩
  rw [inv_inv]
  have h11 : (P⁻¹ * A * P) 1 1 = n := by
    have hd := SL2Triangular.apply_zero_zero_mul_apply_one_one h10
    rw [h00] at hd
    linear_combination n * hd - (P⁻¹ * A * P) 1 1 * h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · rfl
  · exact h10
  · exact h11

/-- **Representations of the fillings of the figure-eight knot.**  A pair with the relations of
the `p / q` filling is a pair of equal matrices or conjugate to a pair of triangular matrices at
a parameter. -/
theorem eq_or_exists_conj_triangular (hp : p ≠ 0)
    {A B : SpecialLinearGroup (Fin 2) ℂ} (hf : IsFillingPair p q A B) {m n : ℂ} (h : m * n = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n) :
    A = B ∨ ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (c d : ℂ),
      P * A * P⁻¹ = upperMatrix m n c h ∧ P * B * P⁻¹ = lowerMatrix m n d h ∧
      c ≠ 0 ∧ d ≠ 0 ∧ m ^ 2 ≠ 1 ∧ rileyRel m n (c * d) = 0 ∧
      m ^ p * longitudeEntry m n (c * d) ^ q = 1 := by
  obtain ⟨P, a, hA⟩ := exists_conj_upperMatrix_complex A h htr
  have hf' := hf.map (MulAut.conj P).toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hA] at hf'
  generalize hB : P * B * P⁻¹ = B' at hf'
  have htrB : (B' : Matrix (Fin 2) (Fin 2) ℂ).trace = m + n := by
    rw [hf'.1.trace_eq, trace_upperMatrix]
  by_cases hb : (B' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · left
    obtain ⟨w, hw⟩ : ∃ w, w = (upperMatrix m n a h)⁻¹ * B' * upperMatrix m n a h * B'⁻¹ :=
      ⟨_, rfl⟩
    have hwB : w * upperMatrix m n a h = B' * w := by
      rw [hw]
      simpa [mul_assoc] using congrArg (· * B'⁻¹) hf'.1
    have hUp : (upperMatrix m n a h) 1 0 = 0 := rfl
    have hw10 : w 1 0 = 0 := by
      rw [hw]
      exact SL2Triangular.mul_apply_one_zero (SL2Triangular.mul_apply_one_zero
        (SL2Triangular.mul_apply_one_zero (SL2Triangular.inv_apply_one_zero_eq_zero hUp) hb) hUp)
        (SL2Triangular.inv_apply_one_zero_eq_zero hb)
    have h00 : B' 0 0 = m := by
      have h' := congrArg (fun X : SpecialLinearGroup (Fin 2) ℂ => X 0 0) hwB
      simp only [SL2Triangular.mul_apply_zero_zero _ hw10,
        SL2Triangular.mul_apply_zero_zero _ hUp] at h'
      have hm : (upperMatrix m n a h) 0 0 = m := rfl
      rw [hm, mul_comm] at h'
      exact (mul_right_cancel₀ (SL2Triangular.apply_zero_zero_ne_zero hw10) h').symm
    have hBup : B' = upperMatrix m n (B' 0 1) h := by
      rw [Matrix.trace_fin_two, h00] at htrB
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · rfl
      · exact hb
      · exact add_left_cancel htrB
    rw [hBup] at hf'
    rw [eq_of_isFillingPair_upperMatrix hp h hf'] at hBup
    rw [← hA, ← hB] at hBup
    exact (mul_left_cancel (mul_right_cancel hBup)).symm
  · right
    obtain ⟨r, hr⟩ := exists_conj_lowerMatrix h htrB (Ne.isUnit hb)
    have hf'' := hf'.map (MulAut.conj (upperMatrix 1 1 r (one_mul 1))).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hr, conj_upperMatrix] at hf''
    obtain ⟨hc, hm2, hφ, hs⟩ := parameter_of_isFillingPair_triangular hp h hb hf''
    refine ⟨upperMatrix 1 1 r (one_mul 1) * P, _, _, ?_, ?_, hc, hb, hm2, hφ, hs⟩
    · rw [← conj_upperMatrix m n a r h, ← hA]
      simp only [_root_.mul_inv_rev, mul_assoc]
    · rw [← hr, ← hB]
      simp only [_root_.mul_inv_rev, mul_assoc]

end FigureEightFilling

end Skein
