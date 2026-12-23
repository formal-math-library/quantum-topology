import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Matrices of spins and of Majorana operators

The Pauli matrices, the Pauli operators of two spins 1/2 on the tensor product of two planes,
and matrices of two sites with the relations of the Majorana operators `b_j^x`, `b_j^y`,
`b_j^z`, `c_j`: four anticommuting matrices of square `1` for each site, built from the Pauli
matrices by tensor products.
-/

namespace SpinLattice

open Matrix Kronecker

/-- The Pauli matrices `σ^x`, `σ^y`, `σ^z`. -/
def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Each Pauli matrix has square `1`. -/
theorem pauliMatrix_sq (α : Fin 3) : pauliMatrix α * pauliMatrix α = 1 := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `σ^x σ^y` is `i σ^z`. -/
theorem pauliMatrix_xy : pauliMatrix 0 * pauliMatrix 1 = Complex.I • pauliMatrix 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `σ^y σ^z` is `i σ^x`. -/
theorem pauliMatrix_yz : pauliMatrix 1 * pauliMatrix 2 = Complex.I • pauliMatrix 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `σ^z σ^x` is `i σ^y`. -/
theorem pauliMatrix_zx : pauliMatrix 2 * pauliMatrix 0 = Complex.I • pauliMatrix 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli operators of two spins 1/2, on the tensor product of two planes: `σ^α ⊗ 1` for
the site `0` and `1 ⊗ σ^α` for the site `1`. -/
def twoSpins : Fin 2 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![fun α => pauliMatrix α ⊗ₖ 1, fun α => 1 ⊗ₖ pauliMatrix α]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Tensor products `A ⊗ B` and `A' ⊗ B'` anticommute if `A`, `A'` anticommute and `B`, `B'`
commute. -/
theorem kronecker_anticomm_left {A A' : Matrix m m ℂ} {B B' : Matrix n n ℂ}
    (hA : A * A' = -(A' * A)) (hB : B * B' = B' * B) :
    A ⊗ₖ B * A' ⊗ₖ B' = -(A' ⊗ₖ B' * A ⊗ₖ B) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kroneckerMap_apply]

/-- Tensor products `A ⊗ B` and `A' ⊗ B'` anticommute if `A`, `A'` commute and `B`, `B'`
anticommute. -/
theorem kronecker_anticomm_right {A A' : Matrix m m ℂ} {B B' : Matrix n n ℂ}
    (hA : A * A' = A' * A) (hB : B * B' = -(B' * B)) :
    A ⊗ₖ B * A' ⊗ₖ B' = -(A' ⊗ₖ B' * A ⊗ₖ B) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kroneckerMap_apply]

/-- Two different Pauli matrices anticommute. -/
theorem pauliMatrix_anticomm : ∀ {α β : Fin 3}, α ≠ β →
    pauliMatrix α * pauliMatrix β = -(pauliMatrix β * pauliMatrix α) := by
  intro α β h
  fin_cases α <;> fin_cases β <;> first
    | exact absurd rfl h
    | (ext i j
       fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- The product `σ^x σ^z` is `-i σ^y`. -/
theorem pauliMatrix_xz : pauliMatrix 0 * pauliMatrix 2 = -Complex.I • pauliMatrix 1 := by
  rw [pauliMatrix_anticomm (by decide : (0 : Fin 3) ≠ 2), pauliMatrix_zx, neg_smul]

/-- Four Majorana operators of one site, on the tensor product of two planes: `σ^x ⊗ 1`,
`σ^y ⊗ 1`, `σ^z ⊗ σ^x`, `σ^z ⊗ σ^y`. -/
def gamma : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauliMatrix 0 ⊗ₖ 1, pauliMatrix 1 ⊗ₖ 1, pauliMatrix 2 ⊗ₖ pauliMatrix 0,
    pauliMatrix 2 ⊗ₖ pauliMatrix 1]

/-- The operator `σ^z ⊗ σ^z`, which anticommutes with the four Majorana operators of the
site. -/
def parity : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliMatrix 2 ⊗ₖ pauliMatrix 2

/-- Each of the four Majorana operators of the site has square `1`. -/
theorem gamma_sq : ∀ i, gamma i * gamma i = 1
  | 0 => by
    change pauliMatrix 0 ⊗ₖ 1 * pauliMatrix 0 ⊗ₖ 1 = 1
    rw [← mul_kronecker_mul, pauliMatrix_sq, Matrix.mul_one, one_kronecker_one]
  | 1 => by
    change pauliMatrix 1 ⊗ₖ 1 * pauliMatrix 1 ⊗ₖ 1 = 1
    rw [← mul_kronecker_mul, pauliMatrix_sq, Matrix.mul_one, one_kronecker_one]
  | 2 => by
    change pauliMatrix 2 ⊗ₖ pauliMatrix 0 * pauliMatrix 2 ⊗ₖ pauliMatrix 0 = 1
    rw [← mul_kronecker_mul, pauliMatrix_sq, pauliMatrix_sq, one_kronecker_one]
  | 3 => by
    change pauliMatrix 2 ⊗ₖ pauliMatrix 1 * pauliMatrix 2 ⊗ₖ pauliMatrix 1 = 1
    rw [← mul_kronecker_mul, pauliMatrix_sq, pauliMatrix_sq, one_kronecker_one]

/-- Two Majorana operators of the site with indices `i < j` anticommute. -/
theorem gamma_anticomm_of_lt : ∀ i j, i < j → gamma i * gamma j = -(gamma j * gamma i)
  | 0, 1, _ => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) rfl
  | 0, 2, _ => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 0, 3, _ => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 1, 2, _ => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 1, 3, _ => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 2, 3, _ => kronecker_anticomm_right rfl (pauliMatrix_anticomm (by decide))
  | 0, 0, h | 1, 0, h | 1, 1, h | 2, 0, h | 2, 1, h | 2, 2, h | 3, 0, h | 3, 1, h | 3, 2, h
  | 3, 3, h => absurd h (by decide)

/-- Two different Majorana operators of the site anticommute. -/
theorem gamma_anticomm {i j : Fin 4} (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact gamma_anticomm_of_lt i j h
  · rw [gamma_anticomm_of_lt j i h, neg_neg]

/-- The operator `σ^z ⊗ σ^z` has square `1`. -/
theorem parity_sq : parity * parity = 1 := by
  rw [parity, ← mul_kronecker_mul, pauliMatrix_sq, one_kronecker_one]

/-- Each Majorana operator of the site anticommutes with `σ^z ⊗ σ^z`. -/
theorem gamma_parity : ∀ i, gamma i * parity = -(parity * gamma i)
  | 0 => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 1 => kronecker_anticomm_left (pauliMatrix_anticomm (by decide)) (by simp)
  | 2 => kronecker_anticomm_right rfl (pauliMatrix_anticomm (by decide))
  | 3 => kronecker_anticomm_right rfl (pauliMatrix_anticomm (by decide))

/-- The Majorana operators of two sites, on the tensor product of the spaces of the sites:
`γ_i ⊗ 1` for the site `0` and `(σ^z ⊗ σ^z) ⊗ γ_i` for the site `1`. -/
def majorana : Fin 2 → Fin 4 →
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  ![fun i => gamma i ⊗ₖ 1, fun i => parity ⊗ₖ gamma i]

/-- Each Majorana operator of the two sites has square `1`. -/
theorem majorana_sq : ∀ j i, majorana j i * majorana j i = 1
  | 0, i => by
    change gamma i ⊗ₖ 1 * gamma i ⊗ₖ 1 = 1
    rw [← mul_kronecker_mul, gamma_sq, Matrix.mul_one, one_kronecker_one]
  | 1, i => by
    change parity ⊗ₖ gamma i * parity ⊗ₖ gamma i = 1
    rw [← mul_kronecker_mul, gamma_sq, parity_sq, one_kronecker_one]

/-- Two different Majorana operators of the two sites anticommute. -/
theorem majorana_anticomm : ∀ j k i l, j ≠ k ∨ i ≠ l →
    majorana j i * majorana k l = -(majorana k l * majorana j i)
  | 0, 0, i, l, h =>
    kronecker_anticomm_left (gamma_anticomm (h.resolve_left fun h => h rfl)) rfl
  | 0, 1, i, l, _ => kronecker_anticomm_left (gamma_parity i) (by simp)
  | 1, 0, i, l, _ =>
    kronecker_anticomm_left (by rw [gamma_parity, neg_neg]) (by simp)
  | 1, 1, i, l, h =>
    kronecker_anticomm_right rfl (gamma_anticomm (h.resolve_left fun h => h rfl))

/-- The operators `b_j^x`, `b_j^y`, `b_j^z` of the two sites. -/
def majoranaB (j : Fin 2) (α : Fin 3) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  majorana j α.castSucc

/-- The operators `c_j` of the two sites. -/
def majoranaC (j : Fin 2) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  majorana j 3

/-- The product of the third Majorana operator of the site and `σ^z ⊗ σ^z` is
`-i (1 ⊗ σ^y)`. -/
theorem gamma_two_mul_parity : gamma 2 * parity = -Complex.I • (1 ⊗ₖ pauliMatrix 1) := by
  change pauliMatrix 2 ⊗ₖ pauliMatrix 0 * pauliMatrix 2 ⊗ₖ pauliMatrix 2 = _
  rw [← mul_kronecker_mul, pauliMatrix_sq, pauliMatrix_xz, kronecker_smul]

/-- The product of the last two Majorana operators of the site is `i (1 ⊗ σ^z)`. -/
theorem gamma_two_mul_gamma_three : gamma 2 * gamma 3 = Complex.I • (1 ⊗ₖ pauliMatrix 2) := by
  change pauliMatrix 2 ⊗ₖ pauliMatrix 0 * pauliMatrix 2 ⊗ₖ pauliMatrix 1 = _
  rw [← mul_kronecker_mul, pauliMatrix_sq, pauliMatrix_xy, kronecker_smul]

/-- For the Majorana operators of two sites,
`b_0^z b_1^z c_0 c_1 = (1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)`. -/
theorem majoranaB_mul_majoranaB_mul_majoranaC :
    majoranaB 0 2 * majoranaB 1 2 * majoranaC 0 * majoranaC 1 =
      (1 ⊗ₖ pauliMatrix 2) ⊗ₖ (1 ⊗ₖ pauliMatrix 2) := by
  have h : gamma 2 * parity * gamma 3 * parity = -(gamma 2 * gamma 3) := by
    rw [mul_assoc (gamma 2), ← neg_neg (parity * gamma 3), ← gamma_parity, mul_neg, neg_mul,
      mul_assoc, mul_assoc, parity_sq, mul_one]
  change gamma 2 ⊗ₖ 1 * parity ⊗ₖ gamma 2 * gamma 3 ⊗ₖ 1 * parity ⊗ₖ gamma 3 = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [h, gamma_two_mul_gamma_three, ← neg_smul, smul_kronecker, kronecker_smul, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- For the Majorana operators of two sites, in the other order,
`b_1^z b_0^z c_1 c_0 = (1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)`. -/
theorem majoranaB_mul_majoranaB_mul_majoranaC_symm :
    majoranaB 1 2 * majoranaB 0 2 * majoranaC 1 * majoranaC 0 =
      (1 ⊗ₖ pauliMatrix 2) ⊗ₖ (1 ⊗ₖ pauliMatrix 2) := by
  have h : parity * gamma 2 * parity * gamma 3 = -(gamma 2 * gamma 3) := by
    rw [← neg_neg (parity * gamma 2), ← gamma_parity, neg_mul, neg_mul, mul_assoc (gamma 2),
      parity_sq, mul_one]
  change parity ⊗ₖ gamma 2 * gamma 2 ⊗ₖ 1 * parity ⊗ₖ gamma 3 * gamma 3 ⊗ₖ 1 = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  rw [h, gamma_two_mul_gamma_three, ← neg_smul, smul_kronecker, kronecker_smul, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-! ### Adjoints -/

/-- The Pauli matrices are Hermitian. -/
theorem pauliMatrix_isHermitian (α : Fin 3) : (pauliMatrix α).IsHermitian := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.conjTranspose_apply]

/-- The operator `σ^z ⊗ σ^z` is Hermitian. -/
theorem parity_isHermitian : parity.IsHermitian := by
  rw [Matrix.IsHermitian, parity, conjTranspose_kronecker, (pauliMatrix_isHermitian 2).eq]

/-- The four Majorana operators of one site are Hermitian. -/
theorem gamma_isHermitian : ∀ i, (gamma i).IsHermitian
  | 0 => by
    change (pauliMatrix 0 ⊗ₖ 1)ᴴ = pauliMatrix 0 ⊗ₖ 1
    rw [conjTranspose_kronecker, (pauliMatrix_isHermitian 0).eq, conjTranspose_one]
  | 1 => by
    change (pauliMatrix 1 ⊗ₖ 1)ᴴ = pauliMatrix 1 ⊗ₖ 1
    rw [conjTranspose_kronecker, (pauliMatrix_isHermitian 1).eq, conjTranspose_one]
  | 2 => by
    change (pauliMatrix 2 ⊗ₖ pauliMatrix 0)ᴴ = pauliMatrix 2 ⊗ₖ pauliMatrix 0
    rw [conjTranspose_kronecker, (pauliMatrix_isHermitian 2).eq, (pauliMatrix_isHermitian 0).eq]
  | 3 => by
    change (pauliMatrix 2 ⊗ₖ pauliMatrix 1)ᴴ = pauliMatrix 2 ⊗ₖ pauliMatrix 1
    rw [conjTranspose_kronecker, (pauliMatrix_isHermitian 2).eq, (pauliMatrix_isHermitian 1).eq]

/-- The Majorana operators of the two sites are Hermitian. -/
theorem majorana_isHermitian : ∀ j i, (majorana j i).IsHermitian
  | 0, i => by
    change (gamma i ⊗ₖ 1)ᴴ = gamma i ⊗ₖ 1
    rw [conjTranspose_kronecker, (gamma_isHermitian i).eq, conjTranspose_one]
  | 1, i => by
    change (parity ⊗ₖ gamma i)ᴴ = parity ⊗ₖ gamma i
    rw [conjTranspose_kronecker, (gamma_isHermitian i).eq, parity_isHermitian.eq]

/-! ### The products of the four operators of a site -/

/-- The product of the four Majorana operators of one site is `-σ^z ⊗ σ^z`. -/
theorem gamma_prod : gamma 0 * gamma 1 * gamma 2 * gamma 3 = -parity := by
  change pauliMatrix 0 ⊗ₖ 1 * pauliMatrix 1 ⊗ₖ 1 * pauliMatrix 2 ⊗ₖ pauliMatrix 0 *
    pauliMatrix 2 ⊗ₖ pauliMatrix 1 = -(pauliMatrix 2 ⊗ₖ pauliMatrix 2)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc (pauliMatrix 0 * pauliMatrix 1), pauliMatrix_sq,
    Matrix.mul_one, pauliMatrix_xy, smul_kronecker, kronecker_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul]

/-- For the Majorana operators of two sites, the product `b^x b^y b^z c` of the site `0` is
`-(σ^z ⊗ σ^z) ⊗ 1`. -/
theorem majorana_prod_zero :
    majoranaB 0 0 * majoranaB 0 1 * majoranaB 0 2 * majoranaC 0 = -(parity ⊗ₖ 1) := by
  change gamma 0 ⊗ₖ 1 * gamma 1 ⊗ₖ 1 * gamma 2 ⊗ₖ 1 * gamma 3 ⊗ₖ 1 = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, gamma_prod]
  simp only [Matrix.mul_one]
  ext x y
  simp [kroneckerMap_apply]

/-- For the Majorana operators of two sites, the product `b^x b^y b^z c` of the site `1` is
`-1 ⊗ (σ^z ⊗ σ^z)`. -/
theorem majorana_prod_one :
    majoranaB 1 0 * majoranaB 1 1 * majoranaB 1 2 * majoranaC 1 = -(1 ⊗ₖ parity) := by
  change parity ⊗ₖ gamma 0 * parity ⊗ₖ gamma 1 * parity ⊗ₖ gamma 2 * parity ⊗ₖ gamma 3 = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, gamma_prod, parity_sq,
    Matrix.one_mul, parity_sq]
  ext x y
  simp [kroneckerMap_apply]

/-! ### Basis vectors -/

/-- The matrix `σ^z` is diagonal, with the entries `1`, `-1`. -/
theorem pauliMatrix_two : pauliMatrix 2 = Matrix.diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-- The operator `(σ^z ⊗ σ^z) ⊗ 1` multiplies the basis vector of `((a, a'), q)` by the signs
of `a` and `a'`. -/
theorem parity_kronecker_one_mulVec_single (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (parity ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *ᵥ Pi.single x 1 =
      Pi.single x ((![1, -1] : Fin 2 → ℂ) x.1.1 * ![1, -1] x.1.2) := by
  rw [parity, pauliMatrix_two, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, diagonal_mulVec_single]
  simp

/-- The operator `1 ⊗ (σ^z ⊗ σ^z)` multiplies the basis vector of `(q, (a, a'))` by the signs
of `a` and `a'`. -/
theorem one_kronecker_parity_mulVec_single (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ parity) *ᵥ Pi.single x 1 =
      Pi.single x ((![1, -1] : Fin 2 → ℂ) x.2.1 * ![1, -1] x.2.2) := by
  rw [parity, pauliMatrix_two, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, diagonal_mulVec_single]
  simp

/-- The operator `(1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)` multiplies the basis vector of `((a, a'), (b, b'))` by
the signs of `a'` and `b'`. -/
theorem one_kronecker_pauliMatrix_two_mulVec_single (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatrix 2) ⊗ₖ
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatrix 2)) *ᵥ Pi.single x 1 =
      Pi.single x ((![1, -1] : Fin 2 → ℂ) x.1.2 * ![1, -1] x.2.2) := by
  rw [pauliMatrix_two, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, diagonal_mulVec_single]
  simp

end SpinLattice
