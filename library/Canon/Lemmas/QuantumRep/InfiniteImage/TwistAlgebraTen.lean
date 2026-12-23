/-
The algebra of two disc twists on a three-dimensional block, for the level ten.
-/
import Canon.Lemmas.QuantumRep.InfiniteOrder

/-!
# Two disc twists on a three-dimensional block: the algebra of the level ten

Let `a` be a nonzero complex number.  In the skein module of a handlebody, the full twist along a
separating disc met by two strands of the multicurve `u v₁` and the full twist along a
non-separating disc met by three strands of the multicurve `v₁ v₁' v₂` act on the span of the
multicurves `u v₁`, `v₁ v₁' v₂`, `v₂` by the matrices

`!![a⁸, 0, 0; a⁶ - a², 1, 0; 0, 0, 1]` and `!![-a³, a⁵ - a¹³, 0; 0, -a¹⁵, 0; 0, s, -a³]`

(the columns are the images), or by the same matrices with `a⁻¹` in place of `a`, according to
the handedness of the twist.  The line of `v₂` is invariant, and on the quotient by it the
product `M` of the first twist and the second twist of the opposite handedness satisfies
`(tr M)² = det M * (c + 2) * (c - 1)⁴`, `c = a⁴ + a⁻⁴`, for every `a`.  When `a⁴` is a primitive
tenth root of unity no positive power of such a matrix is a scalar, whatever the entry `s` is.
This file contains these facts, which do not involve topology.

## Main results

* `QuantumRep.submatrix_castSucc_pow`: the upper left block of a power of a three-by-three
  matrix whose last column vanishes above the diagonal.
* `QuantumRep.bridgeMatrixThree_mul_inv`: the matrix of the twist of three strands for `a⁻¹` is,
  for a suitable entry `s`, the inverse of the matrix for `a`.
* `QuantumRep.trace_sq_neckBlock_mul_bridgeBlock`: the relation between trace and determinant on
  the quotient block.
* `QuantumRep.neckMatrixThree_mul_bridgeMatrixThree_pow_ne`: no positive power of the product of
  the two twists of opposite handedness is a scalar matrix when `a⁴` is a primitive tenth root of
  unity.
* `QuantumRep.exists_mul_pow_ne_of_twistMatricesThree`: the same for twists of either handedness.
* `QuantumRep.det_gramThree_ne_zero`: the matrix of the Kauffman brackets of the three
  multicurves alone and with two circles outside the handlebody is invertible.
-/

open Matrix

namespace QuantumRep

variable {R : Type*} [CommRing R]

/-- The upper left two-by-two block of a product of three-by-three matrices is the product of
the blocks, when the last column of the first factor vanishes above the diagonal. -/
theorem submatrix_castSucc_mul (X Y : Matrix (Fin 3) (Fin 3) R)
    (hX : ∀ i : Fin 2, X i.castSucc 2 = 0) :
    (X * Y).submatrix Fin.castSucc Fin.castSucc =
      X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_three, hX i]

/-- The last column of a product of three-by-three matrices vanishes above the diagonal when
the last columns of both factors do. -/
theorem mul_apply_castSucc_last (X Y : Matrix (Fin 3) (Fin 3) R)
    (hX : ∀ i : Fin 2, X i.castSucc 2 = 0)
    (hY : ∀ i : Fin 2, Y i.castSucc 2 = 0) (i : Fin 2) :
    (X * Y) i.castSucc 2 = 0 := by
  have h0 : Y 0 2 = 0 := hY 0
  have h1 : Y 1 2 = 0 := hY 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, hX i, h0, h1]

/-- The upper left two-by-two block of a power of a three-by-three matrix whose last column
vanishes above the diagonal is the power of the block, and the last column of the power vanishes
above the diagonal. -/
theorem submatrix_castSucc_pow (X : Matrix (Fin 3) (Fin 3) R)
    (hX : ∀ i : Fin 2, X i.castSucc 2 = 0) (m : ℕ) :
    (∀ i : Fin 2, (X ^ m) i.castSucc 2 = 0) ∧
      (X ^ m).submatrix Fin.castSucc Fin.castSucc = X.submatrix Fin.castSucc Fin.castSucc ^ m := by
  induction m with
  | zero =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [pow_zero]
      exact Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne
    · rw [pow_zero, pow_zero]
      ext i j
      simp [Matrix.one_apply]
  | succ m ih =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [pow_succ]
      exact mul_apply_castSucc_last _ _ ih.1 hX i
    · rw [pow_succ, pow_succ, submatrix_castSucc_mul _ _ ih.1, ih.2]

/-- If a positive power of a three-by-three matrix whose last column vanishes above the diagonal
is a scalar matrix, the same power of its upper left two-by-two block is the same scalar. -/
theorem submatrix_castSucc_pow_eq_smul_one {X : Matrix (Fin 3) (Fin 3) R}
    (hX : ∀ i : Fin 2, X i.castSucc 2 = 0) {m : ℕ} {t : R}
    (h : X ^ m = t • (1 : Matrix (Fin 3) (Fin 3) R)) :
    X.submatrix Fin.castSucc Fin.castSucc ^ m = t • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [← (submatrix_castSucc_pow X hX m).2, h]
  ext i j
  simp [Matrix.one_apply]

/-- The matrices `!![-a³, a⁵ - a¹³, 0; 0, -a¹⁵, 0; 0, s, -a³]` of the full twist of three strands
along the non-separating disc for `a`, with the entry `s`, and for `a⁻¹`, with the entry
`-s a⁻¹⁸`, are inverse to each other. -/
theorem bridgeMatrixThree_mul_inv {a : ℂ} (ha : a ≠ 0) (s : ℂ) :
    (!![-a ^ 3, a ^ 5 - a ^ 13, 0; 0, -a ^ 15, 0; 0, s, -a ^ 3] : Matrix (Fin 3) (Fin 3) ℂ) *
      !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, -(s * a⁻¹ ^ 18), -a⁻¹ ^ 3] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- **Trace and determinant on the quotient block.**  For every nonzero `a` the product `M` of
the matrix `!![a⁸, 0; a⁶ - a², 1]` of the twist along the separating disc and the matrix
`!![-a⁻³, a⁻⁵ - a⁻¹³; 0, -a⁻¹⁵]` of the twist of three strands of the opposite handedness along
the non-separating disc satisfies `(tr M)² = det M * (c + 2) * (c - 1)⁴`, `c = a⁴ + a⁻⁴`. -/
theorem trace_sq_neckBlock_mul_bridgeBlock {a : ℂ} (ha : a ≠ 0) :
    ((!![a ^ 8, 0; a ^ 6 - a ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13; 0, -a⁻¹ ^ 15]).trace ^ 2 =
      ((!![a ^ 8, 0; a ^ 6 - a ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13; 0, -a⁻¹ ^ 15]).det *
      ((a ^ 4 + (a ^ 4)⁻¹ + 2) * (a ^ 4 + (a ^ 4)⁻¹ - 1) ^ 4) := by
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- **No power of the product of the two twists is a scalar.**  Let `a⁴` be a primitive tenth
root of unity.  No positive power of the product of the matrix of the full twist along the
separating disc for `a` and the matrix of the full twist of three strands along the
non-separating disc for `a⁻¹`, with any entry `s`, is a scalar matrix. -/
theorem neckMatrixThree_mul_bridgeMatrixThree_pow_ne {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) 10)
    (s : ℂ) {m : ℕ} (hm : 0 < m) (t : ℂ) :
    ((!![a ^ 8, 0, 0; a ^ 6 - a ^ 2, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) *
      !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, s, -a⁻¹ ^ 3]) ^ m ≠
      t • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 := hζ.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by norm_num)] at h0
    exact zero_ne_one h0
  intro h
  set X : Matrix (Fin 3) (Fin 3) ℂ := !![a ^ 8, 0, 0; a ^ 6 - a ^ 2, 1, 0; 0, 0, 1] with hXdef
  set Y : Matrix (Fin 3) (Fin 3) ℂ :=
    !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, s, -a⁻¹ ^ 3] with hYdef
  have hX : ∀ i : Fin 2, X i.castSucc 2 = 0 := by
    intro i
    fin_cases i <;> simp [hXdef]
  have hY : ∀ i : Fin 2, Y i.castSucc 2 = 0 := by
    intro i
    fin_cases i <;> simp [hYdef]
  have hXb : X.submatrix Fin.castSucc Fin.castSucc = !![a ^ 8, 0; a ^ 6 - a ^ 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hYb : Y.submatrix Fin.castSucc Fin.castSucc =
      !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13; 0, -a⁻¹ ^ 15] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 := submatrix_castSucc_pow_eq_smul_one (mul_apply_castSucc_last X Y hX hY) h
  rw [submatrix_castSucc_mul X Y hX, hXb, hYb] at h2
  refine pow_ne_smul_one_of_trace_sq_eq_ten hζ _ ?_ (trace_sq_neckBlock_mul_bridgeBlock ha) hm t
    h2
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  have h8 : a ^ 8 ≠ 0 := pow_ne_zero 8 ha
  have h15 : a⁻¹ ^ 15 ≠ 0 := pow_ne_zero 15 (inv_ne_zero ha)
  have h3 : a⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero ha)
  have h0 : (a ^ 8 * 1 - 0 * (a ^ 6 - a ^ 2)) *
      (-a⁻¹ ^ 3 * -a⁻¹ ^ 15 - (a⁻¹ ^ 5 - a⁻¹ ^ 13) * 0) = a ^ 8 * (a⁻¹ ^ 3 * a⁻¹ ^ 15) := by
    ring
  rw [h0]
  exact mul_ne_zero h8 (mul_ne_zero h3 h15)

/-- **The twists of either handedness on the three-dimensional block.**  Let `a⁴` be a primitive
tenth root of unity, and let `Ma` and `Mb` be the matrices of a full twist along the separating
disc and of a full twist of three strands along the non-separating disc, each for `a` or for
`a⁻¹`, the second with any entry `s`.  Then no positive power of `Ma * Mb⁻¹` is a scalar matrix,
or no positive power of `Ma * Mb` is: the first when the two twists have the same handedness,
the second when they have not. -/
theorem exists_mul_pow_ne_of_twistMatricesThree {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) 10)
    {Ma Mb : Matrix (Fin 3) (Fin 3) ℂ}
    (hMa : Ma = !![a ^ 8, 0, 0; a ^ 6 - a ^ 2, 1, 0; 0, 0, 1] ∨
      Ma = !![a⁻¹ ^ 8, 0, 0; a⁻¹ ^ 6 - a⁻¹ ^ 2, 1, 0; 0, 0, 1])
    (hMb : (∃ s : ℂ, Mb = !![-a ^ 3, a ^ 5 - a ^ 13, 0; 0, -a ^ 15, 0; 0, s, -a ^ 3]) ∨
      ∃ s : ℂ, Mb = !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, s, -a⁻¹ ^ 3]) :
    (∀ m : ℕ, 0 < m → ∀ t : ℂ, (Ma * Mb⁻¹) ^ m ≠ t • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∨
      ∀ m : ℕ, 0 < m → ∀ t : ℂ, (Ma * Mb) ^ m ≠ t • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 := hζ.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by norm_num)] at h0
    exact zero_ne_one h0
  have hζ' : IsPrimitiveRoot (a⁻¹ ^ 4) 10 := by
    rw [inv_pow]
    exact hζ.inv
  have hinv : ∀ s : ℂ,
      (!![-a ^ 3, a ^ 5 - a ^ 13, 0; 0, -a ^ 15, 0; 0, s, -a ^ 3] : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ =
        !![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, -(s * a⁻¹ ^ 18), -a⁻¹ ^ 3] :=
    fun s => Matrix.inv_eq_right_inv (bridgeMatrixThree_mul_inv ha s)
  have hinv' : ∀ s : ℂ,
      (!![-a⁻¹ ^ 3, a⁻¹ ^ 5 - a⁻¹ ^ 13, 0; 0, -a⁻¹ ^ 15, 0; 0, s, -a⁻¹ ^ 3] :
        Matrix (Fin 3) (Fin 3) ℂ)⁻¹ =
        !![-a ^ 3, a ^ 5 - a ^ 13, 0; 0, -a ^ 15, 0; 0, -(s * a ^ 18), -a ^ 3] := by
    intro s
    refine Matrix.inv_eq_right_inv ?_
    have h := bridgeMatrixThree_mul_inv (inv_ne_zero ha) s
    rwa [inv_inv] at h
  have key := fun (s : ℂ) m (hm : 0 < m) t =>
    neckMatrixThree_mul_bridgeMatrixThree_pow_ne hζ s (m := m) hm t
  have key' := fun (s : ℂ) m (hm : 0 < m) t =>
    neckMatrixThree_mul_bridgeMatrixThree_pow_ne hζ' s (m := m) hm t
  simp only [inv_inv] at key'
  rcases hMa with rfl | rfl <;> rcases hMb with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left
    rw [hinv]
    exact key _
  · right
    exact key s
  · right
    exact key' s
  · left
    rw [hinv']
    exact key' _

/-- **The brackets of the three-dimensional block are independent.**  Let `δ = -a² - a⁻²` and
`λ = -a⁴ - a⁻⁴`.  The matrix `!![δ², δ³, δ; δ² λ, δ λ³, δ λ; δ λ², δ² λ², δ²]` of the Kauffman
brackets of the multicurves `u v₁`, `v₁ v₁' v₂`, `v₂` alone, with a circle round the
non-separating disc and with a circle linking `u`, `v₁` and `v₁'` has the determinant
`-δ³ λ (δ² - λ²)²`; it is invertible if `a⁴ ≠ ±1`, `a⁸ ≠ -1` and `a¹² ≠ 1`. -/
theorem det_gramThree_ne_zero {a : ℂ} (ha : a ≠ 0) (h1 : a ^ 4 ≠ 1) (h2 : a ^ 4 ≠ -1)
    (h3 : a ^ 8 ≠ -1) (h4 : a ^ 12 ≠ 1) :
    (!![(-a ^ 2 - a⁻¹ ^ 2) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 3, -a ^ 2 - a⁻¹ ^ 2;
        (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4),
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 3,
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4);
        (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 2,
          (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 2] :
      Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := by
  have h5 : (!![(-a ^ 2 - a⁻¹ ^ 2) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 3, -a ^ 2 - a⁻¹ ^ 2;
        (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4),
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 3,
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4);
        (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 2,
          (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 2] :
      Matrix (Fin 3) (Fin 3) ℂ).det =
      -((a ^ 4 + 1) ^ 3 * (a ^ 8 + 1) * (a ^ 12 - 1) ^ 2 * (a ^ 4 - 1) ^ 2) / a ^ 26 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp
    ring
  rw [h5]
  have h6 : a ^ 4 + 1 ≠ 0 := fun h0 => h2 (by linear_combination h0)
  have h7 : a ^ 8 + 1 ≠ 0 := fun h0 => h3 (by linear_combination h0)
  have h8 : a ^ 12 - 1 ≠ 0 := sub_ne_zero.2 h4
  have h9 : a ^ 4 - 1 ≠ 0 := sub_ne_zero.2 h1
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h6) h7)
    (pow_ne_zero 2 h8)) (pow_ne_zero 2 h9))) (pow_ne_zero 26 ha)

/-- The matrix of the Kauffman brackets of the three-dimensional block is invertible when `a⁴`
is a primitive tenth root of unity. -/
theorem det_gramThree_ne_zero_of_isPrimitiveRoot {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) 10) :
    (!![(-a ^ 2 - a⁻¹ ^ 2) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 3, -a ^ 2 - a⁻¹ ^ 2;
        (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4),
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 3,
          (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4);
        (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 2,
          (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 4 - a⁻¹ ^ 4) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 2] :
      Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 := hζ.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by norm_num)] at h0
    exact zero_ne_one h0
  have hne : ∀ k : ℕ, 0 < k → k < 10 → (a ^ 4) ^ k ≠ 1 := fun k hk hk10 h =>
    absurd (Nat.le_of_dvd hk (hζ.dvd_of_pow_eq_one k h)) (by omega)
  refine det_gramThree_ne_zero ha (by simpa using hne 1 (by norm_num) (by norm_num)) ?_ ?_ ?_
  · intro h
    exact hne 2 (by norm_num) (by norm_num) (by rw [h]; norm_num)
  · intro h
    refine hne 4 (by norm_num) (by norm_num) ?_
    have h' : (a ^ 4) ^ 4 = (a ^ 8) ^ 2 := by ring
    rw [h', h]
    norm_num
  · intro h
    refine hne 3 (by norm_num) (by norm_num) ?_
    rw [← h]
    ring

end QuantumRep
