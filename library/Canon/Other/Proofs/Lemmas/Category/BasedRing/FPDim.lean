import Canon.Other.Proofs.Category.BasedRing.FPDim
import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
import Canon.Other.Proofs.Lemmas.Category.BasedRing.PerronFrobenius
import Mathlib.Algebra.BigOperators.Field

/-!
# Properties of the Frobenius–Perron dimension of a fusion ring

The Frobenius–Perron dimension of a fusion ring is a ring homomorphism, takes values at least `1`
on basis elements, is invariant under duality, is the only character which is non-negative on the
basis, and is computed on every non-negative element by the largest eigenvalue of left
multiplication.
-/

noncomputable section

namespace Canon.BasedRing

open Module Matrix Finset

variable {ι A : Type*} [Ring A] [Fintype ι] [DecidableEq ι] {b : Basis ι ℤ A} {σ : ι → ι}

theorem realLeftMulMatrix_apply (x : A) (k j : ι) :
    realLeftMulMatrix b x k j = (b.repr (x * b j) k : ℝ) := by
  rw [realLeftMulMatrix, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]

theorem realLeftMulMatrix_mul (x y : A) :
    realLeftMulMatrix b (x * y) = realLeftMulMatrix b x * realLeftMulMatrix b y := by
  simp only [realLeftMulMatrix, map_mul]
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem realLeftMulMatrix_one : realLeftMulMatrix b 1 = 1 := by
  simp [realLeftMulMatrix, Matrix.map_one]

theorem realLeftMulMatrix_eq_sum (x : A) :
    realLeftMulMatrix b x = ∑ i, (b.repr x i : ℝ) • realLeftMulMatrix b (b i) := by
  ext k j
  simp only [Matrix.sum_apply, Matrix.smul_apply, realLeftMulMatrix_apply, smul_eq_mul]
  conv_lhs => rw [← b.sum_repr x, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]

omit [DecidableEq ι] in
theorem fpDim_eq_sum (x : A) : fpDim b x = ∑ i, (b.repr x i : ℝ) * fpDim b (b i) := by
  conv_lhs => rw [← b.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]

theorem realLeftMulMatrix_nonneg (hb : IsZPlusBasis b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i)
    (k j : ι) : 0 ≤ realLeftMulMatrix b x k j := by
  rw [realLeftMulMatrix_eq_sum, Matrix.sum_apply]
  refine sum_nonneg fun i _ => ?_
  rw [Matrix.smul_apply, realLeftMulMatrix_apply, smul_eq_mul]
  exact mul_nonneg (Int.cast_nonneg (hx i)) (Int.cast_nonneg (hb i j k))

/-- An eigenvalue of left multiplication with a positive eigenvector is the Frobenius–Perron
dimension. -/
theorem fpDim_basis_eq_of_pos_eigenvector (hb : IsZPlusBasis b) {i : ι} {d : ℝ} (hd : 0 ≤ d)
    {R : ι → ℝ} (hR : ∀ k, 0 < R k) (h : realLeftMulMatrix b (b i) *ᵥ R = d • R) :
    fpDim b (b i) = d := by
  classical
  rw [fpDim_basis]
  refine IsGreatest.csSup_eq ⟨⟨hd, ?_⟩, ?_⟩
  · exact PerronFrobenius.mem_spectrum_iff_exists_eigenvector.2
      ⟨R, fun h0 => (hR i).ne' (congrFun h0 i), h⟩
  · rintro μ ⟨-, hμ⟩
    obtain ⟨v, hv, hμv⟩ := PerronFrobenius.mem_spectrum_iff_exists_eigenvector.1 hμ
    refine (le_abs_self μ).trans (PerronFrobenius.abs_le_of_pos_eigenvector ?_ hR h hv hμv)
    exact realLeftMulMatrix_nonneg hb fun k => by
      rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp

/-- The matrix of right multiplication by the sum of all basis elements. -/
private def sumRightMatrix (b : Basis ι ℤ A) : Matrix ι ι ℝ :=
  (LinearMap.toMatrix b b (LinearMap.mulRight ℤ (∑ i, b i))).map (↑)

omit [Fintype ι] [DecidableEq ι] in
/-- A fusion ring is transitive: every basis element occurs in a product with any given one. -/
theorem exists_pos_repr_mul (h : IsFusionRing b) (i k : ι) :
    ∃ j, 0 < b.repr (b i * b j) k := by
  obtain ⟨σ, hσ⟩ := h.exists_involution
  obtain ⟨e, he⟩ := h.one_mem_basis
  have hne : b.repr (b (σ k) * b i) ≠ 0 :=
    b.repr.map_ne_zero_iff.2 (hσ.mul_ne_zero h.isZPlusBasis he _ _)
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hne
  refine ⟨σ l, lt_of_le_of_ne (h.isZPlusBasis _ _ _) (Ne.symm ?_)⟩
  rw [hσ.repr_mul_eq_unitTrace, ← hσ.unitTrace_mul_comm, ← mul_assoc, hσ.unitTrace_mul_dual]
  simpa using hl

/-- There is a vector with positive entries which is a common eigenvector of all left
multiplications (the regular element). -/
theorem exists_regular_vector (h : IsFusionRing b) :
    ∃ R : ι → ℝ, (∀ k, 0 < R k) ∧
      ∀ x, ∃ d : ℝ, realLeftMulMatrix b x *ᵥ R = d • R := by
  have hM : ∀ k j, 0 < sumRightMatrix b k j := fun k j => by
    have : sumRightMatrix b k j = ∑ i, (b.repr (b j * b i) k : ℝ) := by
      simp [sumRightMatrix, LinearMap.toMatrix_apply, Finset.mul_sum]
    rw [this]
    obtain ⟨i, hi⟩ := exists_pos_repr_mul h j k
    exact sum_pos' (fun l _ => Int.cast_nonneg (h.isZPlusBasis j l k))
      ⟨i, mem_univ i, Int.cast_pos.2 hi⟩
  obtain ⟨e, -⟩ := h.one_mem_basis
  have : Nonempty ι := ⟨e⟩
  obtain ⟨R, lam, -, hR, hlam⟩ := PerronFrobenius.exists_pos_eigenvector hM
  have hbasis : ∀ i, ∃ d : ℝ, realLeftMulMatrix b (b i) *ᵥ R = d • R := fun i => by
    have hcomm : sumRightMatrix b * realLeftMulMatrix b (b i) =
        realLeftMulMatrix b (b i) * sumRightMatrix b := by
      simp only [sumRightMatrix, realLeftMulMatrix, Algebra.leftMulMatrix_apply]
      refine (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
        ((congrArg (fun N : Matrix ι ι ℤ => N.map (Int.castRingHom ℝ)) ?_).trans
          (Matrix.map_mul (f := Int.castRingHom ℝ)))
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      congr 1
      ext x
      simp [mul_assoc]
    refine PerronFrobenius.exists_eq_smul_of_pos hM hR hlam (μ := lam) (fun k => ?_) ?_
    · exact sum_nonneg fun j _ => mul_nonneg (realLeftMulMatrix_nonneg h.isZPlusBasis
        (fun l => by rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp) k j) (hR j).le
    · rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hlam, Matrix.mulVec_smul]
  choose d hd using hbasis
  refine ⟨R, hR, fun x => ⟨∑ i, (b.repr x i : ℝ) * d i, ?_⟩⟩
  rw [realLeftMulMatrix_eq_sum, Matrix.sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mulVec, hd, smul_smul]

/-- The regular vector has eigenvalue `fpDim b x` for left multiplication by `x`. -/
theorem exists_regular_vector_fpDim (h : IsFusionRing b) :
    ∃ R : ι → ℝ, (∀ k, 0 < R k) ∧
      ∀ x, realLeftMulMatrix b x *ᵥ R = fpDim b x • R := by
  obtain ⟨R, hR, hd⟩ := exists_regular_vector h
  obtain ⟨e, -⟩ := h.one_mem_basis
  choose d hd using hd
  refine ⟨R, hR, fun x => ?_⟩
  have hbasis : ∀ i, fpDim b (b i) = d (b i) := fun i => by
    refine fpDim_basis_eq_of_pos_eigenvector h.isZPlusBasis ?_ hR (hd _)
    have h0 : 0 ≤ (realLeftMulMatrix b (b i) *ᵥ R) e :=
      sum_nonneg fun j _ => mul_nonneg (realLeftMulMatrix_nonneg h.isZPlusBasis
        (fun l => by rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp) e j) (hR j).le
    rw [hd, Pi.smul_apply, smul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_left h0 (hR e)
  have hx : fpDim b x = ∑ i, (b.repr x i : ℝ) * d (b i) := by
    simp [fpDim_eq_sum x, hbasis]
  rw [hx, realLeftMulMatrix_eq_sum, Matrix.sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mulVec, hd, smul_smul]

omit [DecidableEq ι] in
/-- The Frobenius–Perron dimension is multiplicative.

-/
theorem fpDim_mul (h : IsFusionRing b) (x y : A) :
    fpDim b (x * y) = fpDim b x * fpDim b y := by
  classical
  obtain ⟨R, hR, hd⟩ := exists_regular_vector_fpDim h
  obtain ⟨e, -⟩ := h.one_mem_basis
  have hxy := hd (x * y)
  rw [realLeftMulMatrix_mul, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hd, smul_smul]
    at hxy
  have := congrFun hxy e
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm (fpDim b y)] at this
  exact (mul_right_cancel₀ (hR e).ne' this).symm

omit [DecidableEq ι] in
theorem fpDim_one (h : IsFusionRing b) : fpDim b (1 : A) = 1 := by
  classical
  obtain ⟨R, hR, hd⟩ := exists_regular_vector_fpDim h
  obtain ⟨e, -⟩ := h.one_mem_basis
  have := congrFun (hd 1) e
  rw [realLeftMulMatrix_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_right₀ (hR e).ne').1 this.symm

theorem realLeftMulMatrix_dual (h : IsBasedInvolution b σ) (i : ι) :
    realLeftMulMatrix b (b (σ i)) = (realLeftMulMatrix b (b i))ᵀ := by
  ext j k
  rw [Matrix.transpose_apply, realLeftMulMatrix_apply, realLeftMulMatrix_apply, h.repr_dual_mul]

omit [DecidableEq ι] in
/-- Dual basis elements have the same dimension.

-/
theorem fpDim_dual (h : IsBasedInvolution b σ) (i : ι) :
    fpDim b (b (σ i)) = fpDim b (b i) := by
  classical
  simp only [fpDim_basis, realLeftMulMatrix_dual h, PerronFrobenius.mem_spectrum_transpose]

omit [DecidableEq ι] in
theorem fpDim_basis_nonneg (b : Basis ι ℤ A) (i : ι) : 0 ≤ fpDim b (b i) := by
  classical
  rw [fpDim_basis]
  exact Real.sSup_nonneg fun μ hμ => hμ.1

omit [DecidableEq ι] in
/-- Every basis element has dimension at least `1`.

-/
theorem one_le_fpDim_basis (h : IsFusionRing b) (i : ι) : 1 ≤ fpDim b (b i) := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_involution
  obtain ⟨e, he⟩ := h.one_mem_basis
  have hsq : 1 ≤ fpDim b (b i) * fpDim b (b i) := by
    calc (1 : ℝ) = (b.repr (b i * b (σ i)) e : ℝ) * fpDim b (b e) := by
          rw [hσ.repr_mul_dual_one he, he, fpDim_one h]; simp
      _ ≤ ∑ k, (b.repr (b i * b (σ i)) k : ℝ) * fpDim b (b k) :=
          single_le_sum (f := fun k => (b.repr (b i * b (σ i)) k : ℝ) * fpDim b (b k))
            (fun k _ => mul_nonneg (Int.cast_nonneg (h.isZPlusBasis i (σ i) k))
              (fpDim_basis_nonneg b k)) (mem_univ e)
      _ = fpDim b (b i * b (σ i)) := by
          rw [fpDim_eq_sum (b i * b (σ i))]
      _ = fpDim b (b i) * fpDim b (b i) := by rw [fpDim_mul h, fpDim_dual hσ]
  nlinarith [fpDim_basis_nonneg b i]

/-- The vector of dimensions is a regular element: it is an eigenvector of each left
multiplication, with eigenvalue the dimension.

-/
theorem realLeftMulMatrix_mulVec_fpDim (h : IsFusionRing b) (i : ι) :
    realLeftMulMatrix b (b i) *ᵥ (fun j => fpDim b (b j)) =
      fpDim b (b i) • fun j => fpDim b (b j) := by
  obtain ⟨σ, hσ⟩ := h.exists_involution
  conv_lhs => rw [← hσ.involutive i, realLeftMulMatrix_dual hσ]
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, realLeftMulMatrix_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← fpDim_dual hσ i, ← fpDim_mul h]
  rw [fpDim_eq_sum (b (σ i) * b j)]

omit [DecidableEq ι] in
/-- The Frobenius–Perron dimension is the only character of a fusion ring which is non-negative
on the basis.

-/
theorem eq_fpDim_of_nonneg (h : IsFusionRing b) (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    χ x = fpDim b x := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_involution
  obtain ⟨e, he⟩ := h.one_mem_basis
  set v : ι → ℝ := fun j => χ (b j)
  have hv : ∀ y, (fun j => χ (y * b j)) = χ y • v := fun y => by
    funext j; simp [v, map_mul]
  have heig : ∀ i, realLeftMulMatrix b (b (σ i)) *ᵥ v = χ (b i) • v := fun i => by
    rw [← hv, realLeftMulMatrix_dual hσ]
    funext j
    conv_rhs => rw [← b.sum_repr (b i * b j), map_sum]
    simp [Matrix.mulVec, dotProduct, realLeftMulMatrix_apply, v]
  have hvpos : ∀ j, 0 < v j := by
    intro j
    obtain ⟨i, hi⟩ := exists_pos_repr_mul h j e
    refine lt_of_le_of_ne (hχ j) fun hj => ?_
    have hzero : χ (b j * b i) = 0 := by rw [map_mul, show χ (b j) = 0 from hj.symm, zero_mul]
    rw [← b.sum_repr (b j * b i), map_sum] at hzero
    have := (sum_eq_zero_iff_of_nonneg fun k _ => ?_).1 hzero e (mem_univ e)
    · rw [map_zsmul, zsmul_eq_mul, he, map_one, mul_one, Int.cast_eq_zero] at this
      exact hi.ne' this
    · rw [map_zsmul, zsmul_eq_mul]
      exact mul_nonneg (Int.cast_nonneg (h.isZPlusBasis j i k)) (hχ k)
  have hbasis : ∀ i, χ (b i) = fpDim b (b i) := fun i => by
    rw [← fpDim_dual hσ i]
    exact (fpDim_basis_eq_of_pos_eigenvector h.isZPlusBasis (hχ i) hvpos (heig i)).symm
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [fpDim_eq_sum x]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, hbasis]

/-- On an element with non-negative coefficients the dimension is the largest non-negative
eigenvalue of left multiplication.

-/
theorem fpDim_isGreatest (h : IsFusionRing b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    IsGreatest {μ : ℝ | 0 ≤ μ ∧ μ ∈ spectrum ℝ (realLeftMulMatrix b x)} (fpDim b x) := by
  obtain ⟨R, hR, hd⟩ := exists_regular_vector_fpDim h
  obtain ⟨e, -⟩ := h.one_mem_basis
  refine ⟨⟨?_, PerronFrobenius.mem_spectrum_iff_exists_eigenvector.2
    ⟨R, fun h0 => (hR e).ne' (congrFun h0 e), hd x⟩⟩, ?_⟩
  · rw [← b.sum_repr x, map_sum]
    refine sum_nonneg fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    exact mul_nonneg (Int.cast_nonneg (hx i)) (fpDim_basis_nonneg b i)
  · rintro μ ⟨-, hμ⟩
    obtain ⟨v, hv, hμv⟩ := PerronFrobenius.mem_spectrum_iff_exists_eigenvector.1 hμ
    exact (le_abs_self μ).trans (PerronFrobenius.abs_le_of_pos_eigenvector
      (realLeftMulMatrix_nonneg h.isZPlusBasis hx) hR (hd x) hv hμv)

omit [DecidableEq ι] in
/-- The dimension of a fusion ring is at least its rank. -/
theorem card_le_fpDimTotal (h : IsFusionRing b) : (Fintype.card ι : ℝ) ≤ fpDimTotal b := by
  rw [fpDimTotal_eq_sum]
  calc (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    _ ≤ ∑ i, fpDim b (b i) ^ 2 :=
        sum_le_sum fun i _ => one_le_pow₀ (one_le_fpDim_basis h i)

omit [DecidableEq ι] in
theorem isWeaklyIntegral_of_isIntegral (h : BasedRing.IsIntegral b) : IsWeaklyIntegral b := by
  choose n hn using h
  exact ⟨∑ i, n (b i) ^ 2, by simp [fpDimTotal_eq_sum, hn]⟩

end Canon.BasedRing
