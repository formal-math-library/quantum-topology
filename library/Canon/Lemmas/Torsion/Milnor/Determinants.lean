/-
Gram determinants of an adapted basis of a complex of real matrices.
-/
import Canon.Lemmas.Torsion.Laplacian

/-!
# Determinants of an adapted basis in one degree

Let `E` and `A` be the differentials into and out of one degree of a complex of real coordinate
spaces, and let the columns of `Z` be harmonic.  Vectors `w₁` and `w₂` whose images under `E` and
`A` are bases of the images, together with cocycles `z` in the classes of `Z`, give the adapted
basis `E w₁`, `z`, `w₂` of this degree.  The square of its determinant
(`Torsion.sq_det_adapted`) and the determinant of the corrected Laplacian `Aᵀ A + E Eᵀ + Z Zᵀ`
(`Torsion.exists_inverse_and_det_laplacian`) are products of the same Gram determinants.  In the
alternating product over all degrees the choices cancel (`Torsion.prod_rpow_eq_prod_abs_zpow`).
-/

open Matrix

namespace Torsion

/-- If `Bᵀ` kills the vectors that `A` kills, it kills the matrices that `A` kills. -/
theorem transpose_mul_eq_zero {p n β γ : Type*} [Fintype n] [Fintype γ] {A : Matrix p n ℝ}
    {B : Matrix n β ℝ} (h : ∀ x, A *ᵥ x = 0 → Bᵀ *ᵥ x = 0) {X : Matrix n γ ℝ} (hX : A * X = 0) :
    Bᵀ * X = 0 := by
  classical
  apply Matrix.mulVec_injective
  funext y
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  exact h _ (by rw [Matrix.mulVec_mulVec, hX, Matrix.zero_mulVec])

/-- Columns that are orthogonal in one order are so in the other. -/
theorem transpose_mul_eq_zero_comm {n β γ : Type*} [Fintype n] {X : Matrix n β ℝ}
    {Y : Matrix n γ ℝ} (h : Xᵀ * Y = 0) : Yᵀ * X = 0 := by
  have := congrArg transpose h
  rwa [transpose_mul, transpose_transpose, transpose_zero] at this

/-- A real matrix `A` and a matrix `w` whose columns are carried by `A` to a basis of its image:
the orthogonal complement of the kernel of `A` has an orthonormal basis with as many vectors, the
columns of `B`, and in this basis the projections of the columns of `w` have a non-zero
determinant. -/
theorem exists_orthonormal_columns_of_basis {p n β : Type*} [Fintype p] [Fintype n] [DecidableEq n]
    [Fintype β] [DecidableEq β] (A : Matrix p n ℝ) (w : Matrix n β ℝ)
    (hw : Function.Injective (A * w).mulVec) (hw' : ∃ R : Matrix β n ℝ, A * w * R = A) :
    ∃ B : Matrix n β ℝ, Bᵀ * B = 1 ∧ A * (B * Bᵀ) = A ∧ (∀ x, A *ᵥ x = 0 → Bᵀ *ᵥ x = 0) ∧
      (Bᵀ * w).det ≠ 0 := by
  obtain ⟨k, B, h1, h2, h3⟩ := exists_orthonormal_columns A
  obtain ⟨R, hR⟩ := hw'
  have e1 : Bᵀ * w * (R * B) = 1 := by
    have h4 : A * (w * (R * B) - B) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, sub_self]
    have h5 := transpose_mul_eq_zero h3 h4
    rw [Matrix.mul_sub, sub_eq_zero, h1, ← Matrix.mul_assoc] at h5
    exact h5
  have e2 : R * B * (Bᵀ * w) = 1 := by
    apply Matrix.mulVec_injective
    funext y
    apply hw
    have h4 : A * w * (R * B * (Bᵀ * w)) = A * w := by
      calc A * w * (R * B * (Bᵀ * w)) = A * w * R * (B * Bᵀ) * w := by
            simp only [Matrix.mul_assoc]
        _ = A * w := by rw [hR, h2]
    rw [Matrix.mulVec_mulVec, h4, Matrix.one_mulVec]
  let e : β ≃ Fin k := indexEquivOfInv e2 e1
  refine ⟨B.submatrix id e, ?_, ?_, ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have : B.submatrix id e * (B.submatrix id e)ᵀ = B * Bᵀ := by
      rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    rw [this, h2]
  · intro x hx
    funext j
    exact congrFun (h3 x hx) (e j)
  · intro h0
    have h6 : (B.submatrix id e)ᵀ * w * (R * B.submatrix id e) = 1 := by
      ext i j
      have := congrFun (congrFun e1 (e i)) (e j)
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have := congrArg Matrix.det h6
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this

section

variable {m n p κ β₁ β₂ : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype κ] [Fintype β₁]
  [Fintype β₂] [DecidableEq n] [DecidableEq κ] [DecidableEq β₁] [DecidableEq β₂]

/-- **One degree of a complex of real matrices.**  Let `E` and `A` be the differentials into and
out of the degree, the columns of `Z` harmonic, and `B₁`, `B₂` orthonormal bases of the
complements of the kernels of `E` and `A`.  The columns of `E * B₁`, `Z` and `B₂` are a basis in
which the corrected Laplacian is block diagonal. -/
theorem exists_inverse_and_det_laplacian {A : Matrix p n ℝ} {E : Matrix n m ℝ} {Z : Matrix n κ ℝ}
    {B₁ : Matrix m β₁ ℝ} {B₂ : Matrix n β₂ ℝ} (hAE : A * E = 0) (hAZ : A * Z = 0)
    (hEZ : Eᵀ * Z = 0) (hdet : (Aᵀ * A + E * Eᵀ + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0)
    (h₁ : B₁ᵀ * B₁ = 1) (h₁' : E * (B₁ * B₁ᵀ) = E) (h₁'' : ∀ x, E *ᵥ x = 0 → B₁ᵀ *ᵥ x = 0)
    (h₂ : B₂ᵀ * B₂ = 1) (h₂' : A * (B₂ * B₂ᵀ) = A) (h₂'' : ∀ x, A *ᵥ x = 0 → B₂ᵀ *ᵥ x = 0) :
    ((E * B₁)ᵀ * (E * B₁)).det ≠ 0 ∧
    (fromCols (fromCols (E * B₁) Z) B₂)ᵀ * fromCols (fromCols (E * B₁) Z) B₂ =
      fromBlocks (fromBlocks ((E * B₁)ᵀ * (E * B₁)) 0 0 (Zᵀ * Z)) 0 0 1 ∧
    (∃ X : Matrix ((β₁ ⊕ κ) ⊕ β₂) n ℝ, X * fromCols (fromCols (E * B₁) Z) B₂ = 1 ∧
      fromCols (fromCols (E * B₁) Z) B₂ * X = 1) ∧
    (Aᵀ * A + E * Eᵀ + Z * Zᵀ).det =
      ((E * B₁)ᵀ * (E * B₁)).det * (Zᵀ * Z).det * ((A * B₂)ᵀ * (A * B₂)).det := by
  set L := Aᵀ * A + E * Eᵀ + Z * Zᵀ with hL
  set G₁ := (E * B₁)ᵀ * (E * B₁) with hG₁
  set G₂ := (A * B₂)ᵀ * (A * B₂) with hG₂
  set P := fromCols (fromCols (E * B₁) Z) B₂ with hP
  have z1 : (E * B₁)ᵀ * Z = 0 := by rw [transpose_mul, Matrix.mul_assoc, hEZ, Matrix.mul_zero]
  have z2 : B₂ᵀ * (E * B₁) = 0 :=
    transpose_mul_eq_zero h₂'' (by rw [← Matrix.mul_assoc, hAE, Matrix.zero_mul])
  have z3 : B₂ᵀ * Z = 0 := transpose_mul_eq_zero h₂'' hAZ
  have hPP : Pᵀ * P = fromBlocks (fromBlocks G₁ 0 0 (Zᵀ * Z)) 0 0 1 := by
    rw [hP, transpose_fromCols, transpose_fromCols, fromRows_mul_fromCols, fromRows_mul_fromCols,
      z1, transpose_mul_eq_zero_comm z1, h₂, mul_fromCols, z2, z3, fromRows_mul,
      transpose_mul_eq_zero_comm z2, transpose_mul_eq_zero_comm z3]
    congr 1
    · ext (i | i) j <;> rfl
    · ext i (j | j) <;> rfl
  have hG₁' : G₁.det ≠ 0 := by
    have hinj : Function.Injective (E * B₁).mulVec := by
      refine (injective_iff_map_eq_zero (Matrix.mulVecLin (E * B₁))).2 fun y hy => ?_
      have h1 := h₁'' (B₁ *ᵥ y) (by rw [Matrix.mulVec_mulVec]; exact hy)
      rwa [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec] at h1
    have := Matrix.PosDef.conjTranspose_mul_self (E * B₁) hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.det_pos.ne'
  have hΓ : (Pᵀ * P).det ≠ 0 := by
    rw [hPP, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact mul_ne_zero hG₁' hγ
  -- the corrected Laplacian factors through the basis
  have hLP : L = P * fromRows (fromRows (E * B₁)ᵀ Zᵀ) ((A * B₂)ᵀ * A) := by
    rw [hP, fromCols_mul_fromRows, fromCols_mul_fromRows]
    have e1 : E * B₁ * (E * B₁)ᵀ = E * Eᵀ := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E, h₁']
    have e2 : B₂ * ((A * B₂)ᵀ * A) = Aᵀ * A := by
      rw [← Matrix.mul_assoc, ← transpose_transpose (B₂ * (A * B₂)ᵀ), transpose_mul,
        transpose_transpose, Matrix.mul_assoc, h₂']
    rw [e1, e2, hL]
    abel
  have hLu : IsUnit L.det := isUnit_iff_ne_zero.2 hdet
  have hX : (Pᵀ * P)⁻¹ * Pᵀ * P = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hΓ)]
  have hR : P * (fromRows (fromRows (E * B₁)ᵀ Zᵀ) ((A * B₂)ᵀ * A) * L⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← hLP, mul_nonsing_inv _ hLu]
  have hX' : P * ((Pᵀ * P)⁻¹ * Pᵀ) = 1 := by
    have : (Pᵀ * P)⁻¹ * Pᵀ = fromRows (fromRows (E * B₁)ᵀ Zᵀ) ((A * B₂)ᵀ * A) * L⁻¹ := by
      rw [← Matrix.mul_one ((Pᵀ * P)⁻¹ * Pᵀ), ← hR, ← Matrix.mul_assoc, hX, Matrix.one_mul]
    rw [this, hR]
  refine ⟨hG₁', hPP, ⟨_, hX, hX'⟩, ?_⟩
  -- the corrected Laplacian in this basis
  have hLP' : L * P = P * fromBlocks (fromBlocks G₁ 0 0 (Zᵀ * Z)) 0 0 G₂ := by
    have e0 : fromRows (fromRows (E * B₁)ᵀ Zᵀ) ((A * B₂)ᵀ * A) * P =
        fromBlocks (fromBlocks G₁ 0 0 (Zᵀ * Z)) 0 0 G₂ := by
      rw [hP, fromRows_mul_fromCols, fromRows_mul_fromCols, z1, transpose_mul_eq_zero_comm z1,
        fromRows_mul, transpose_mul_eq_zero_comm z2, transpose_mul_eq_zero_comm z3, mul_fromCols,
        Matrix.mul_assoc _ A (E * B₁), ← Matrix.mul_assoc A E, hAE, Matrix.mul_assoc _ A Z, hAZ,
        Matrix.mul_assoc _ A B₂]
      simp only [Matrix.zero_mul, Matrix.mul_zero]
      congr 1
      · ext (i | i) j <;> rfl
      · ext i (j | j) <;> rfl
    rw [← e0, ← Matrix.mul_assoc, ← hLP]
  have hconj : L = P * fromBlocks (fromBlocks G₁ 0 0 (Zᵀ * Z)) 0 0 G₂ * ((Pᵀ * P)⁻¹ * Pᵀ) := by
    rw [← hLP', Matrix.mul_assoc, hX', Matrix.mul_one]
  rw [hconj, Matrix.det_conj_of_mul_eq_one hX' hX, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

/-- **The determinant of an adapted basis in one degree.**  In the situation of
`Torsion.exists_inverse_and_det_laplacian` let `z` be cocycles with the projections `Z` to the
harmonic vectors.  The square of the determinant of the columns of `E * w₁`, `z` and `w₂` is the
product of the Gram determinants of `E * B₁` and of `Z` and of the squares of the determinants of
the projections of `w₁` and `w₂` in the bases `B₁` and `B₂`. -/
theorem sq_det_adapted {A : Matrix p n ℝ} {E : Matrix n m ℝ} {Z z : Matrix n κ ℝ}
    {B₁ w₁ : Matrix m β₁ ℝ} {B₂ w₂ : Matrix n β₂ ℝ} (hAE : A * E = 0) (hAZ : A * Z = 0)
    (hEZ : Eᵀ * Z = 0) (hdet : (Aᵀ * A + E * Eᵀ + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0)
    (h₁ : B₁ᵀ * B₁ = 1) (h₁' : E * (B₁ * B₁ᵀ) = E) (h₁'' : ∀ x, E *ᵥ x = 0 → B₁ᵀ *ᵥ x = 0)
    (h₂ : B₂ᵀ * B₂ = 1) (h₂' : A * (B₂ * B₂ᵀ) = A) (h₂'' : ∀ x, A *ᵥ x = 0 → B₂ᵀ *ᵥ x = 0)
    (hz : A * z = 0) (hz' : Zᵀ * z = Zᵀ * Z) (e : n ≃ (β₁ ⊕ κ) ⊕ β₂) :
    ((fromCols (fromCols (E * w₁) z) w₂).submatrix id e).det ^ 2 =
      ((E * B₁)ᵀ * (E * B₁)).det * (B₁ᵀ * w₁).det ^ 2 * (Zᵀ * Z).det * (B₂ᵀ * w₂).det ^ 2 := by
  obtain ⟨hG, hPP, -, -⟩ := exists_inverse_and_det_laplacian hAE hAZ hEZ hdet hγ h₁ h₁' h₁'' h₂
    h₂' h₂''
  set P := fromCols (fromCols (E * B₁) Z) B₂ with hP
  set M := fromCols (fromCols (E * w₁) z) w₂ with hM
  set G := (E * B₁)ᵀ * (E * B₁) with hGdef
  have e1 : (P.submatrix id e).det ^ 2 = G.det * (Zᵀ * Z).det := by
    have h : (Pᵀ * P).det = G.det * (Zᵀ * Z).det := by
      rw [hPP, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one]
    have : (P.submatrix id e)ᵀ * P.submatrix id e = (Pᵀ * P).submatrix e e := rfl
    rw [← h, ← det_submatrix_equiv_self e, ← this, det_mul, det_transpose, sq]
  have hPM : Pᵀ * M = fromBlocks (fromBlocks (G * (B₁ᵀ * w₁)) ((E * B₁)ᵀ * z) 0 (Zᵀ * Z))
      (fromRows (E * B₁)ᵀ Zᵀ * w₂) 0 (B₂ᵀ * w₂) := by
    have z2 : B₂ᵀ * (E * w₁) = 0 :=
      transpose_mul_eq_zero h₂'' (by rw [← Matrix.mul_assoc, hAE, Matrix.zero_mul])
    have z4 : Zᵀ * (E * w₁) = 0 := by
      rw [← Matrix.mul_assoc, transpose_mul_eq_zero_comm hEZ, Matrix.zero_mul]
    have z5 : (E * B₁)ᵀ * (E * w₁) = G * (B₁ᵀ * w₁) := by
      calc (E * B₁)ᵀ * (E * w₁) = (E * B₁)ᵀ * (E * (B₁ * B₁ᵀ) * w₁) := by rw [h₁']
        _ = G * (B₁ᵀ * w₁) := by simp only [hGdef, Matrix.mul_assoc]
    rw [hP, hM, transpose_fromCols, transpose_fromCols, fromRows_mul_fromCols,
      fromRows_mul_fromCols, mul_fromCols, z2, transpose_mul_eq_zero h₂'' hz, z4, hz', z5]
    congr 1
    ext i (j | j) <;> rfl
  have e2 : (P.submatrix id e).det * (M.submatrix id e).det =
      G.det * (B₁ᵀ * w₁).det * (Zᵀ * Z).det * (B₂ᵀ * w₂).det := by
    have : (P.submatrix id e)ᵀ * M.submatrix id e = (Pᵀ * M).submatrix e e := rfl
    rw [← det_transpose (P.submatrix id e), ← det_mul, this, det_submatrix_equiv_self, hPM,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_mul]
  have hne : G.det * (Zᵀ * Z).det ≠ 0 := mul_ne_zero hG hγ
  apply mul_left_cancel₀ hne
  linear_combination (-(M.submatrix id e).det ^ 2) * e1 +
    ((P.submatrix id e).det * (M.submatrix id e).det +
      G.det * (B₁ᵀ * w₁).det * (Zᵀ * Z).det * (B₂ᵀ * w₂).det) * e2

end

/-- The product of Ray and Singer and the alternating product of determinants: with
`L q = G q * γ q * G (q + 1)` and `M q ^ 2 = G q * σ q * γ q * σ (q + 1)` the numbers `G` and `σ`
cancel between neighbouring degrees. -/
theorem prod_rpow_eq_prod_abs_zpow (G σ γ L M : ℕ → ℝ) (hG : ∀ q, 0 < G q) (hσ : ∀ q, 0 < σ q)
    (hγ : ∀ q, 0 < γ q) (hG0 : G 0 = 1) (hσ0 : σ 0 = 1)
    (hL : ∀ q, L q = G q * γ q * G (q + 1))
    (hM : ∀ q, M q ^ 2 = G q * σ q * γ q * σ (q + 1)) (N : ℕ) (hGN : G N = 1) (hσN : σ N = 1) :
    ∏ q ∈ Finset.range N, L q ^ ((((-1) ^ (q + 1) * q : ℤ) : ℝ) / 2) *
        γ q ^ (((-1 : ℝ) ^ (q + 1) - (((-1) ^ (q + 1) * q : ℤ) : ℝ)) / 2) =
      ∏ q ∈ Finset.range N, |M q| ^ ((-1 : ℤ) ^ (q + 1)) := by
  have hLpos : ∀ q, 0 < L q := fun q => by
    rw [hL]
    exact mul_pos (mul_pos (hG _) (hγ _)) (hG _)
  have hMpos : ∀ q, 0 < |M q| := fun q => by
    refine abs_pos.2 fun h => ?_
    have h1 := hM q
    rw [h, zero_pow two_ne_zero] at h1
    exact (mul_pos (mul_pos (mul_pos (hG q) (hσ q)) (hγ q)) (hσ (q + 1))).ne h1
  have hlogM : ∀ q, Real.log |M q| =
      (Real.log (G q) + Real.log (σ q) + Real.log (γ q) + Real.log (σ (q + 1))) / 2 := by
    intro q
    have h1 := congrArg Real.log (hM q)
    rw [← sq_abs, Real.log_pow, Real.log_mul (mul_pos (mul_pos (hG q) (hσ q)) (hγ q)).ne'
      (hσ _).ne', Real.log_mul (mul_pos (hG q) (hσ q)).ne' (hγ _).ne',
      Real.log_mul (hG q).ne' (hσ q).ne'] at h1
    push_cast at h1
    linarith
  have hlogL : ∀ q, Real.log (L q) =
      Real.log (G q) + Real.log (γ q) + Real.log (G (q + 1)) := by
    intro q
    rw [hL, Real.log_mul (mul_pos (hG q) (hγ q)).ne' (hG _).ne',
      Real.log_mul (hG q).ne' (hγ q).ne']
  have key : ∀ n : ℕ, ∑ q ∈ Finset.range n,
      ((((-1) ^ (q + 1) * q : ℤ) : ℝ) / 2 * Real.log (L q) +
        ((-1 : ℝ) ^ (q + 1) - (((-1) ^ (q + 1) * q : ℤ) : ℝ)) / 2 * Real.log (γ q)) =
      ∑ q ∈ Finset.range n, (((-1 : ℤ) ^ (q + 1) : ℤ) : ℝ) * Real.log |M q| +
        (Real.log (G 0) / 2 + Real.log (σ 0) / 2 + (-1) ^ n * (n - 1) / 2 * Real.log (G n) -
          (-1) ^ n / 2 * Real.log (σ n)) := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hlogM, hlogL]
      push_cast
      ring
  have hlog := key N
  rw [hG0, hσ0, hGN, hσN, Real.log_one] at hlog
  refine Real.log_injOn_pos (Finset.prod_pos fun q _ => mul_pos (Real.rpow_pos_of_pos (hLpos q) _)
    (Real.rpow_pos_of_pos (hγ q) _)) (Finset.prod_pos fun q _ => zpow_pos (hMpos q) _) ?_
  rw [Real.log_prod (fun q _ => (mul_pos (Real.rpow_pos_of_pos (hLpos q) _)
    (Real.rpow_pos_of_pos (hγ q) _)).ne'), Real.log_prod (fun q _ => (zpow_pos (hMpos q) _).ne')]
  simp only [Real.log_zpow]
  rw [Finset.sum_congr rfl fun q _ => Real.log_mul (Real.rpow_pos_of_pos (hLpos q) _).ne'
    (Real.rpow_pos_of_pos (hγ q) _).ne']
  simp only [Real.log_rpow (hLpos _), Real.log_rpow (hγ _)]
  rw [hlog]
  ring

/-- Gram determinants are not negative. -/
theorem det_transpose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : 0 ≤ (Xᵀ * X).det := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

section Complex

variable {ι κ β : ℕ → Type*} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] [∀ q, Fintype (κ q)]
  [∀ q, DecidableEq (κ q)] [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  (D : ∀ p q, Matrix (ι p) (ι q) ℝ) (Z : ∀ q, Matrix (ι q) (κ q) ℝ)

/-- The factor of degree `q` of the torsion of the complex with the coboundary matrices `D` and
the harmonic cocycles `Z`, in the form of Ray and Singer. -/
noncomputable def raySingerFactor (q : ℕ) : ℝ :=
  ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ + Z q * (Z q)ᵀ).det ^
      ((((-1) ^ (q + 1) * q : ℤ) : ℝ) / 2) *
    ((Z q)ᵀ * Z q).det ^ (((-1 : ℝ) ^ (q + 1) - (((-1) ^ (q + 1) * q : ℤ) : ℝ)) / 2)

variable {D Z}

/-- **The torsion of Ray and Singer is Milnor's torsion.**  Let `D` be the coboundary matrices of
a complex of real coordinate spaces and let the columns of `Z` be harmonic cocycles whose classes
are a basis of the cohomology.  Let the columns of `b q` be vectors of degree `q - 1` whose
coboundaries are a basis of the coboundaries of degree `q`, and those of `z` cocycles in the same
classes as those of `Z`.  The product of Ray and Singer is the alternating product of the absolute
values of the determinants of the columns of `D q (q - 1) * b q`, `z q` and `b (q + 1)`, whatever
`b`, `z` and the order `e` of these columns. -/
theorem prod_raySingerFactor_eq_prod_abs_det (h0 : D 0 0 = 0)
    (hdd : ∀ q, D (q + 1) q * D q (q - 1) = 0) (hDZ : ∀ q, D (q + 1) q * Z q = 0)
    (hZ : ∀ q, (D q (q - 1))ᵀ * Z q = 0)
    (hdet : ∀ q, ((D (q + 1) q)ᵀ * D (q + 1) q + D q (q - 1) * (D q (q - 1))ᵀ +
      Z q * (Z q)ᵀ).det ≠ 0) (hγ : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0)
    {b : ∀ q, Matrix (ι (q - 1)) (β q) ℝ} {z : ∀ q, Matrix (ι q) (κ q) ℝ}
    (hb : ∀ q, Function.Injective (D q (q - 1) * b q).mulVec)
    (hb' : ∀ q, ∃ R : Matrix (β q) (ι (q - 1)) ℝ, D q (q - 1) * b q * R = D q (q - 1))
    (hz : ∀ q, ∃ u : Matrix (ι (q - 1)) (κ q) ℝ, z q = Z q + D q (q - 1) * u)
    (e : ∀ q, ι q ≃ (β q ⊕ κ q) ⊕ β (q + 1)) {m : ℕ} (hm : IsEmpty (ι m)) :
    ∏ q ∈ Finset.range m, raySingerFactor D Z q =
      ∏ q ∈ Finset.range m,
        |((fromCols (fromCols (D q (q - 1) * b q) (z q)) (b (q + 1))).submatrix id (e q)).det| ^
          ((-1 : ℤ) ^ (q + 1)) := by
  have hDz : ∀ q, D (q + 1) q * z q = 0 := fun q => by
    obtain ⟨u, hu⟩ := hz q
    rw [hu, Matrix.mul_add, hDZ, ← Matrix.mul_assoc, hdd, Matrix.zero_mul, add_zero]
  have hZz : ∀ q, (Z q)ᵀ * z q = (Z q)ᵀ * Z q := fun q => by
    obtain ⟨u, hu⟩ := hz q
    rw [hu, Matrix.mul_add, ← Matrix.mul_assoc, transpose_mul_eq_zero_comm (hZ q), Matrix.zero_mul,
      add_zero]
  choose B hB1 hB2 hB3 hB4 using fun q =>
    exists_orthonormal_columns_of_basis (D q (q - 1)) (b q) (hb q) (hb' q)
  have key := fun q => exists_inverse_and_det_laplacian (hdd q) (hDZ q) (hZ q) (hdet q) (hγ q)
    (hB1 q) (hB2 q) (hB3 q) (hB1 (q + 1)) (hB2 (q + 1)) (hB3 (q + 1))
  -- there are no coboundaries in the degrees `0` and `m`
  have hempty : ∀ q, D q (q - 1) = 0 → IsEmpty (β q) := fun q h => by
    refine ⟨fun j => ?_⟩
    have h1 := hb q (a₁ := Pi.single j 1) (a₂ := 0) (by
      rw [h, Matrix.zero_mul, Matrix.zero_mulVec, Matrix.zero_mulVec])
    exact one_ne_zero (α := ℝ) (by simpa using congrFun h1 j)
  have he0 : IsEmpty (β 0) := hempty 0 h0
  have hem : IsEmpty (β m) := hempty m (Matrix.ext fun i => (hm.false i).elim)
  refine prod_rpow_eq_prod_abs_zpow
    (fun q => ((D q (q - 1) * B q)ᵀ * (D q (q - 1) * B q)).det) (fun q => ((B q)ᵀ * b q).det ^ 2)
    (fun q => ((Z q)ᵀ * Z q).det) _ _
    (fun q => lt_of_le_of_ne (det_transpose_mul_self_nonneg _) (key q).1.symm)
    (fun q => sq_pos_of_ne_zero (hB4 q))
    (fun q => lt_of_le_of_ne (det_transpose_mul_self_nonneg _) (hγ q).symm) det_isEmpty
    (by rw [det_isEmpty, one_pow]) (fun q => (key q).2.2.2) (fun q => ?_) m det_isEmpty
    (by rw [det_isEmpty, one_pow])
  exact sq_det_adapted (w₁ := b q) (w₂ := b (q + 1)) (hdd q) (hDZ q) (hZ q) (hdet q) (hγ q) (hB1 q)
    (hB2 q) (hB3 q) (hB1 (q + 1)) (hB2 (q + 1)) (hB3 (q + 1)) (hDz q) (hZz q) (e q)

end Complex

end Torsion
