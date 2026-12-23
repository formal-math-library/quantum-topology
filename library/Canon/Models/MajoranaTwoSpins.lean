import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Complex.Basic

open Complex Matrix Kronecker

noncomputable section

namespace MajoranaTwoSpins

/-- The square matrices on the Fock space `ℂ⁴` of two modes. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

/-- The square matrices on `ℂ⁴ ⊗ ℂ⁴`, the Fock space of four modes. -/
abbrev M16 := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- The Jordan–Wigner annihilation operator `e ⊗ 1`, `e = |0⟩⟨1|`, of the first mode on `ℂ⁴`. -/
def aX : M4 := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The Jordan–Wigner annihilation operator `σᶻ ⊗ e`, `e = |0⟩⟨1|`, of the second mode on
`ℂ⁴`. -/
def aZ : M4 := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

/-- The matrix `diag(-1, 1, 1, -1)`: minus the fermion parity of two modes, and the gauge
operator of one spin. -/
def DD : M4 := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- The two annihilation operators of one spin's modes on `ℂ⁴`. -/
def jw : Fin 2 → M4 := ![aX, aZ]

/-- The annihilation operators of the four modes of two spins: `(0, k) ↦ a_k ⊗ 1` and
`(1, k) ↦ P ⊗ a_k` with `P = diag(-1, 1, 1, -1)`. -/
def modeA (p : Fin 2 × Fin 2) : M16 :=
  if p.1 = 0 then jw p.2 ⊗ₖ 1 else DD ⊗ₖ jw p.2

/-- The modes of spin `0` are `a_k ⊗ 1`. -/
lemma modeA_zero (m : Fin 2) : modeA (0, m) = jw m ⊗ₖ 1 := if_pos rfl

/-- The modes of spin `1` are `P ⊗ a_k`. -/
lemma modeA_one (m : Fin 2) : modeA (1, m) = DD ⊗ₖ jw m := by simp [modeA]

/-- The two modes of one spin anticommute. -/
lemma jw_anticomm (m n : Fin 2) : jw m * jw n + jw n * jw m = 0 := by
  fin_cases m <;> fin_cases n <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
       simp [jw, aX, aZ]))

/-- The two modes of one spin obey `a_m a_n† + a_n† a_m = δ_mn`. -/
lemma jw_anticomm_star (m n : Fin 2) :
    jw m * star (jw n) + star (jw n) * jw m = if m = n then 1 else 0 := by
  fin_cases m <;> fin_cases n <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply]
       simp [jw, aX, aZ]))

/-- The string `P` is Hermitian. -/
lemma DD_star : star DD = DD := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [DD])

/-- The string `P` squares to `1`. -/
lemma DD_sq : DD * DD = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [DD])

/-- Each mode of one spin anticommutes with the string `P`. -/
lemma jw_DD (m : Fin 2) : jw m * DD + DD * jw m = 0 := by
  fin_cases m <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
       simp [jw, DD, aX, aZ]))

/-- Each creation operator of one spin anticommutes with the string `P`. -/
lemma DD_jw_star (m : Fin 2) : DD * star (jw m) + star (jw m) * DD = 0 := by
  have h := congrArg star (jw_DD m)
  rwa [star_add, star_mul, star_mul, DD_star, star_zero] at h

/-- The Kronecker product is additive in its left factor: differences. -/
lemma sub_kron (X Y Z : M4) : (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [sub_mul]

/-- The Kronecker product is additive in its right factor: differences. -/
lemma kron_sub (X Y Z : M4) : X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [mul_sub]

/-- The adjoint of a Kronecker product is the Kronecker product of the adjoints. -/
lemma star_kron (X Y : M4) : star (X ⊗ₖ Y) = star X ⊗ₖ star Y := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

/-- The modes of two spins anticommute: `a_p a_q + a_q a_p = 0`. -/
theorem modeA_anticomm : ∀ p q, modeA p * modeA q + modeA q * modeA p = 0 := by
  rintro ⟨j, m⟩ ⟨k, n⟩
  revert j k
  simp only [Fin.forall_fin_two, modeA_zero, modeA_one, ← mul_kronecker_mul, one_mul, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← add_kronecker, jw_anticomm, zero_kronecker]
  · rw [← add_kronecker, jw_DD, zero_kronecker]
  · rw [← add_kronecker, add_comm, jw_DD, zero_kronecker]
  · rw [← kronecker_add, jw_anticomm, kronecker_zero]

/-- The modes of two spins obey `a_p a_q† + a_q† a_p = δ_pq`. -/
theorem modeA_anticomm_star :
    ∀ p q, modeA p * star (modeA q) + star (modeA q) * modeA p = if p = q then 1 else 0 := by
  rintro ⟨j, m⟩ ⟨k, n⟩
  revert j k
  simp only [Fin.forall_fin_two, modeA_zero, modeA_one, star_kron, star_one, DD_star,
    ← mul_kronecker_mul, one_mul, mul_one, DD_sq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← add_kronecker, jw_anticomm_star]
    by_cases h : m = n <;> simp [h]
  · rw [← add_kronecker, jw_DD, zero_kronecker]
    simp
  · rw [← add_kronecker, DD_jw_star, zero_kronecker]
    simp
  · rw [← kronecker_add, jw_anticomm_star]
    by_cases h : m = n <;> simp [h]

/-- The Majorana operators `c_(k,0) = a_k + a_k†`, `c_(k,1) = -i (a_k - a_k†)` of one spin's two
modes on `ℂ⁴`. -/
def maj1 (p : Fin 2 × Fin 2) : M4 :=
  ![jw p.1 + star (jw p.1), (-I) • (jw p.1 - star (jw p.1))] p.2

/-- The Majorana operators `c_(p,0) = a_p + a_p†`, `c_(p,1) = -i (a_p - a_p†)` of the four modes
of two spins on `ℂ⁴ ⊗ ℂ⁴`. -/
def maj (p : (Fin 2 × Fin 2) × Fin 2) : M16 :=
  ![modeA p.1 + star (modeA p.1), (-I) • (modeA p.1 - star (modeA p.1))] p.2

/-- The Majorana operators of spin `0` are those of one spin, tensored with `1`. -/
lemma maj_zero (m l : Fin 2) : maj ((0, m), l) = maj1 (m, l) ⊗ₖ 1 := by
  fin_cases l
  · change modeA (0, m) + star (modeA (0, m)) = (jw m + star (jw m)) ⊗ₖ 1
    rw [modeA_zero, star_kron, star_one, add_kronecker]
  · change (-I) • (modeA (0, m) - star (modeA (0, m))) = ((-I) • (jw m - star (jw m))) ⊗ₖ 1
    rw [modeA_zero, star_kron, star_one, smul_kronecker, sub_kron]

/-- The Majorana operators of spin `1` are those of one spin, preceded by the string `P`. -/
lemma maj_one (m l : Fin 2) : maj ((1, m), l) = DD ⊗ₖ maj1 (m, l) := by
  fin_cases l
  · change modeA (1, m) + star (modeA (1, m)) = DD ⊗ₖ (jw m + star (jw m))
    rw [modeA_one, star_kron, DD_star, kronecker_add]
  · change (-I) • (modeA (1, m) - star (modeA (1, m))) = DD ⊗ₖ ((-I) • (jw m - star (jw m)))
    rw [modeA_one, star_kron, DD_star, kronecker_smul, kron_sub]

/-- `b^x = σˣ ⊗ 1` on `ℂ⁴`. -/
def BX : M4 := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
/-- `b^y = σʸ ⊗ 1` on `ℂ⁴`. -/
def BY : M4 := !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0]
/-- `b^z = σᶻ ⊗ σˣ` on `ℂ⁴`. -/
def BZ : M4 := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
/-- `c = σᶻ ⊗ σʸ` on `ℂ⁴`. -/
def CC : M4 := !![0, -I, 0, 0; I, 0, 0, 0; 0, 0, 0, I; 0, 0, -I, 0]

/-- The first Majorana operator of one spin is `b^x`. -/
lemma maj1_00 : maj1 (0, 0) = BX := by
  change aX + star aX = BX
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])
/-- The second Majorana operator of one spin is `b^y`. -/
lemma maj1_01 : maj1 (0, 1) = BY := by
  change (-I) • (aX - star aX) = BY
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])
/-- The third Majorana operator of one spin is `b^z`. -/
lemma maj1_10 : maj1 (1, 0) = BZ := by
  change aZ + star aZ = BZ
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])
/-- The fourth Majorana operator of one spin is `c`. -/
lemma maj1_11 : maj1 (1, 1) = CC := by
  change (-I) • (aZ - star aZ) = CC
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

/-- The Majorana operators `b^x_j, b^y_j, b^z_j` (`α = 0, 1, 2`) of spin `j`. -/
def bOp (j : Fin 2) (α : Fin 3) : M16 := maj (![((j, 0), 0), ((j, 0), 1), ((j, 1), 0)] α)

/-- The fourth Majorana operator `c_j` of spin `j`. -/
def cOp (j : Fin 2) : M16 := maj ((j, 1), 1)

/-- The gauge operator `D_j = b^x_j b^y_j b^z_j c_j`. -/
def gauge (j : Fin 2) : M16 := bOp j 0 * bOp j 1 * bOp j 2 * cOp j

/-- The Pauli representative `σ̃^α_j = i b^α_j c_j`. -/
def pauliOp (j : Fin 2) (α : Fin 3) : M16 := I • (bOp j α * cOp j)

/-- The single-spin Majorana operators `b^x, b^y, b^z` on `ℂ⁴`. -/
def B1 : Fin 3 → M4 := ![BX, BY, BZ]

/-- The operators `b^α_0` are `b^α ⊗ 1`. -/
lemma bOp_zero (α : Fin 3) : bOp 0 α = B1 α ⊗ₖ 1 := by
  fin_cases α
  · exact (maj_zero 0 0).trans (by rw [maj1_00]; rfl)
  · exact (maj_zero 0 1).trans (by rw [maj1_01]; rfl)
  · exact (maj_zero 1 0).trans (by rw [maj1_10]; rfl)

/-- The operators `b^α_1` are `P ⊗ b^α`. -/
lemma bOp_one (α : Fin 3) : bOp 1 α = DD ⊗ₖ B1 α := by
  fin_cases α
  · exact (maj_one 0 0).trans (by rw [maj1_00]; rfl)
  · exact (maj_one 0 1).trans (by rw [maj1_01]; rfl)
  · exact (maj_one 1 0).trans (by rw [maj1_10]; rfl)

/-- The operator `c_0` is `c ⊗ 1`. -/
lemma cOp_zero : cOp 0 = CC ⊗ₖ 1 := (maj_zero 1 1).trans (by rw [maj1_11])

/-- The operator `c_1` is `P ⊗ c`. -/
lemma cOp_one : cOp 1 = DD ⊗ₖ CC := (maj_one 1 1).trans (by rw [maj1_11])

/-- The product `b^x b^y` is diagonal. -/
lemma BXBY : BX * BY = Matrix.diagonal ![I, I, -I, -I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BY, Matrix.diagonal])
/-- The product `b^z c` is diagonal. -/
lemma BZCC : BZ * CC = Matrix.diagonal ![I, -I, I, -I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, CC, Matrix.diagonal])

/-- The gauge operator of one spin is `b^x b^y b^z c = diag(-1, 1, 1, -1)`. -/
lemma gauge1 : BX * BY * BZ * CC = DD := by
  rw [mul_assoc (BX * BY), BXBY, BZCC, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [DD, Matrix.diagonal]

/-- The gauge operator of spin `0` is `D ⊗ 1`, with `D = diag(-1, 1, 1, -1)`. -/
theorem gauge_zero : gauge 0 = DD ⊗ₖ 1 := by
  simp only [gauge, bOp_zero, cOp_zero, ← mul_kronecker_mul, mul_one]
  rw [show B1 0 * B1 1 * B1 2 * CC = DD from gauge1]

/-- The gauge operator of spin `1` is `1 ⊗ D`: the strings `P` cancel in pairs. -/
theorem gauge_one : gauge 1 = 1 ⊗ₖ DD := by
  simp only [gauge, bOp_one, cOp_one, ← mul_kronecker_mul, DD_sq, one_mul]
  rw [show B1 0 * B1 1 * B1 2 * CC = DD from gauge1]

/-- On one spin, each product `b^α c` commutes with the gauge operator. -/
lemma B1CC_DD (α : Fin 3) : Commute (B1 α * CC) DD := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [B1, BX, BY, BZ, CC, DD]))

/-- The Pauli representatives of spin `0` are `i b^α c ⊗ 1`. -/
lemma pauliOp_zero (α : Fin 3) : pauliOp 0 α = (I • (B1 α * CC)) ⊗ₖ 1 := by
  rw [pauliOp, bOp_zero, cOp_zero, ← mul_kronecker_mul, mul_one, smul_kronecker]

/-- The Pauli representatives of spin `1` are `1 ⊗ i b^α c`: the strings cancel. -/
lemma pauliOp_one (α : Fin 3) : pauliOp 1 α = 1 ⊗ₖ (I • (B1 α * CC)) := by
  rw [pauliOp, bOp_one, cOp_one, ← mul_kronecker_mul, DD_sq, kronecker_smul]

/-- Every Pauli representative `σ̃^α_j` commutes with every gauge operator `D_k`. -/
theorem pauliOp_commute_gauge (j k : Fin 2) (α : Fin 3) : Commute (pauliOp j α) (gauge k) := by
  have h := (B1CC_DD α).smul_left I
  fin_cases j <;> fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, pauliOp_zero, gauge_zero]
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, pauliOp_zero, gauge_one]
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
      mul_one, one_mul]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, pauliOp_one, gauge_zero]
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
      mul_one, one_mul]
  · simp only [Fin.isValue, Fin.mk_one, pauliOp_one, gauge_one]
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq]

/-- The gauge operator of spin `0` is not the identity. -/
theorem gauge_zero_ne_one : gauge 0 ≠ 1 := by
  rw [gauge_zero]
  intro h
  have := congr_fun (congr_fun h (0, 0)) (0, 0)
  simp [DD] at this
  norm_num at this

/-- The gauge operators of the two spins differ. -/
theorem gauge_zero_ne_gauge_one : gauge 0 ≠ gauge 1 := by
  rw [gauge_zero, gauge_one]
  intro h
  have := congr_fun (congr_fun h (0, 1)) (0, 1)
  simp [DD] at this
  norm_num at this

/-- The naive modes `(0, k) ↦ a_k ⊗ 1`, `(1, k) ↦ 1 ⊗ a_k`, without the string. -/
def naiveA (p : Fin 2 × Fin 2) : M16 :=
  if p.1 = 0 then jw p.2 ⊗ₖ 1 else 1 ⊗ₖ jw p.2

/-- The naive modes `(0, 0)` and `(1, 0)` do not anticommute. -/
theorem naiveA_not_anticomm :
    naiveA (0, 0) * naiveA (1, 0) + naiveA (1, 0) * naiveA (0, 0) ≠ 0 := by
  have h0 : naiveA (0, 0) = aX ⊗ₖ 1 := if_pos rfl
  have h1 : naiveA (1, 0) = 1 ⊗ₖ aX := by simp [naiveA, jw]
  rw [h0, h1, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul]
  intro h
  have := congr_fun (congr_fun h (0, 0)) (2, 2)
  simp [aX] at this

end MajoranaTwoSpins

end
