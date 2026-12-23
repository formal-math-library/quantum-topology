/-
The block forms of the R-matrix are exchanged families.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Gauge

/-!
# The exchanged families of blocks of the R-matrix

The two block forms `R` and `R₂₁⁻¹` at one vertex satisfy `R S₂ S₁ = S₁ S₂ R`, singly and, in one
order, together.

* `QuantumGroup.QuiverFrobenius.vertexFamily`: a matrix at one vertex, `1` at the others.
* `QuantumGroup.QuiverFrobenius.glBlock_exchange_true`, `glBlock_exchange_false`,
  `glBlock_exchange_mixed`: the exchanges.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ}

section VertexFamily

variable {V : Type*} [DecidableEq V] (d : V → ℕ) {B : Type*} [Ring B] (v : V)

/-- The matrix `M` at the vertex `v` and `1` at every other vertex. -/
def vertexFamily (M : Matrix (Fin (d v)) (Fin (d v)) B) (w : V) :
    Matrix (Fin (d w)) (Fin (d w)) B :=
  if h : w = v then M.submatrix (Fin.cast (congrArg d h)) (Fin.cast (congrArg d h)) else 1

@[simp]
theorem vertexFamily_self (M : Matrix (Fin (d v)) (Fin (d v)) B) :
    vertexFamily d v M v = M := by
  ext i j
  simp [vertexFamily]

theorem vertexFamily_ne (M : Matrix (Fin (d v)) (Fin (d v)) B) {w : V} (h : w ≠ v) :
    vertexFamily d v M w = 1 := dif_neg h

theorem isExchangeFamily_vertexFamily [Algebra k B] {M M' : Matrix (Fin (d v)) (Fin (d v)) B}
    (h : Exch (rMat q (d v)) (rMat q⁻¹ (d v)) M M' M M') :
    IsExchangeFamily d q (vertexFamily d v M) (vertexFamily d v M') := by
  refine ⟨fun w => ?_, fun w => ?_, fun a b => ?_⟩
  · by_cases hw : w = v
    · subst hw; simp [h.t_mul]
    · simp [vertexFamily_ne d v _ hw]
  · by_cases hw : w = v
    · subst hw; simp [h.t'_mul]
    · simp [vertexFamily_ne d v _ hw]
  · by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb
      simpa only [vertexFamily_self, vertexRMatrix_self] using h.exch
    · subst ha
      simp [vertexRMatrix_ne q d (Ne.symm hb), vertexFamily_ne d _ _ hb]
    · subst hb
      simp [vertexRMatrix_ne q d ha, vertexFamily_ne d _ _ ha]
    · simp [vertexFamily_ne d v _ ha, vertexFamily_ne d v _ hb]

end VertexFamily

section Numerical

variable {N : ℕ}

/-- A matrix on pairs read as a matrix in the second factor with values in matrices of the
first. -/
def toBlock (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k) :=
  Matrix.of fun i j => Matrix.of fun x y => M (x, i) (y, j)

theorem toBlock_mul (A C : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    toBlock (A * C) = toBlock A * toBlock C := by
  ext i j x y
  simp only [toBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem toBlock_one : toBlock (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) k) = 1 := by
  ext i j x y
  by_cases h : i = j <;> simp [toBlock, Matrix.one_apply, h]

/-- A matrix on two legs with entries in matrices, as a matrix on three legs. -/
def threeLeg (Z : Matrix (Fin N × Fin N) (Fin N × Fin N) (Matrix (Fin N) (Fin N) k)) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) k :=
  Matrix.of fun x y => Z x.2 y.2 x.1 y.1

theorem threeLeg_mul
    (A C : Matrix (Fin N × Fin N) (Fin N × Fin N) (Matrix (Fin N) (Fin N) k)) :
    threeLeg (A * C) = threeLeg A * threeLeg C := by
  ext x y
  simp only [threeLeg, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type
    fun p : Fin N × (Fin N × Fin N) => A x.2 p.2 x.1 p.1 * C p.2 y.2 p.1 y.1).symm

omit [CommRing k] in
theorem threeLeg_injective : Function.Injective (threeLeg (k := k) (N := N)) := fun A C h => by
  ext a b x y
  exact congrFun (congrFun h (x, a)) (y, b)

theorem threeLeg_legOne (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    threeLeg (legOne (toBlock M) N) = leg12 M := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  by_cases h : j = b <;> simp [threeLeg, toBlock, leg12, kroneckerMap_apply, Matrix.one_apply, h]

theorem threeLeg_legTwo (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    threeLeg (legTwo N (toBlock M)) = leg13 M := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  by_cases h : i = a <;> simp [threeLeg, toBlock, leg13, kroneckerMap_apply, Matrix.one_apply, h]

theorem threeLeg_rMat (q : kˣ) :
    threeLeg (rMat q N : Matrix _ _ (Matrix (Fin N) (Fin N) k)) = leg23 (glRMatrix q N) := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  by_cases h : x = y <;> simp [threeLeg, leg23, Matrix.algebraMap_matrix_apply, h]

theorem leg12_mul (A C : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    leg12 (A * C) = leg12 A * leg12 C := by
  rw [← threeLeg_legOne, ← threeLeg_legOne, ← threeLeg_legOne, ← threeLeg_mul, toBlock_mul,
    kronecker_one_mul]

theorem leg13_mul (A C : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    leg13 (A * C) = leg13 A * leg13 C := by
  rw [← threeLeg_legTwo, ← threeLeg_legTwo, ← threeLeg_legTwo, ← threeLeg_mul, toBlock_mul,
    one_kronecker_mul]

theorem leg12_one : leg12 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) k) = 1 := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  simp [leg12, Matrix.one_apply]
  grind

theorem leg13_one : leg13 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) k) = 1 := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  simp [leg13, Matrix.one_apply]
  grind

variable (q N)

/-- The R-matrix `R₂₁`, over the ground ring. -/
abbrev glR21 : Matrix (Fin N × Fin N) (Fin N × Fin N) k :=
  (glRMatrix q N).submatrix Prod.swap Prod.swap

theorem glR21_mul_inv : glR21 q N * glR21 q⁻¹ N = 1 := by
  rw [glR21, glR21, ← Equiv.coe_prodComm, submatrix_mul_equiv, glRMatrix_mul_inv,
    submatrix_one_equiv]

theorem glBlock_true : glBlock q N true = toBlock (glRMatrix q N) := rfl

theorem glBlock_false : glBlock q N false = toBlock (glR21 q⁻¹ N) := rfl

theorem glBlock_mul_inv (σ : Bool) : glBlock q N σ * glBlock q⁻¹ N σ = 1 := by
  cases σ
  · rw [glBlock_false, glBlock_false, ← toBlock_mul, glR21_mul_inv, toBlock_one]
  · rw [glBlock_true, glBlock_true, ← toBlock_mul, glRMatrix_mul_inv, toBlock_one]

theorem glBlock_inv_mul (σ : Bool) : glBlock q⁻¹ N σ * glBlock q N σ = 1 := by
  simpa using glBlock_mul_inv q⁻¹ N σ

theorem glBlock_exchange_true :
    rMat q N * legTwo N (glBlock q N true) * legOne (glBlock q N true) N =
      legOne (glBlock q N true) N * legTwo N (glBlock q N true) * rMat q N := by
  apply threeLeg_injective
  simp only [glBlock_true, threeLeg_mul, threeLeg_legOne, threeLeg_legTwo, threeLeg_rMat]
  exact (glRMatrix_yangBaxter q).symm

theorem glBlock_exchange_false :
    rMat q N * legTwo N (glBlock q N false) * legOne (glBlock q N false) N =
      legOne (glBlock q N false) N * legTwo N (glBlock q N false) * rMat q N := by
  apply threeLeg_injective
  simp only [glBlock_false, threeLeg_mul, threeLeg_legOne, threeLeg_legTwo, threeLeg_rMat]
  let σ : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
    ⟨fun x => (x.2.1, x.2.2, x.1), fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩
  have h1 : (leg12 (glRMatrix q N)).submatrix σ σ = leg23 (glRMatrix q N) := by
    ext x y; simp [leg12, leg23, σ]
  have h2 : (leg13 (glRMatrix q N)).submatrix σ σ = leg12 (glR21 q N) := by
    ext x y; simp [leg12, leg13, glR21, σ]
  have h3 : (leg23 (glRMatrix q N)).submatrix σ σ = leg13 (glR21 q N) := by
    ext x y; simp [leg13, leg23, glR21, σ]
  have e := congrArg (fun M => M.submatrix σ σ) (glRMatrix_yangBaxter q (N := N))
  simp only [← submatrix_mul_equiv _ _ σ σ σ, h1, h2, h3] at e
  exact exch_inv e (by rw [← leg13_mul, glR21_mul_inv, leg13_one])
    (by rw [← leg13_mul]; simpa using congrArg leg13 (glR21_mul_inv q⁻¹ N) |>.trans leg13_one)
    (by rw [← leg12_mul, glR21_mul_inv, leg12_one])
    (by rw [← leg12_mul]; simpa using congrArg leg12 (glR21_mul_inv q⁻¹ N) |>.trans leg12_one)

/-- The mixed exchange `R S⁺₂ S⁻₁ = S⁻₁ S⁺₂ R`. -/
theorem glBlock_exchange_mixed :
    rMat q N * legTwo N (glBlock q N true) * legOne (glBlock q N false) N =
      legOne (glBlock q N false) N * legTwo N (glBlock q N true) * rMat q N := by
  apply threeLeg_injective
  simp only [glBlock_true, glBlock_false, threeLeg_mul, threeLeg_legOne, threeLeg_legTwo,
    threeLeg_rMat]
  let σ : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
    ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩
  have h1 : (leg12 (glRMatrix q N)).submatrix σ σ = leg12 (glR21 q N) := by
    ext x y; simp [leg12, glR21, σ]
  have h2 : (leg13 (glRMatrix q N)).submatrix σ σ = leg23 (glRMatrix q N) := by
    ext x y; simp [leg13, leg23, σ]
  have h3 : (leg23 (glRMatrix q N)).submatrix σ σ = leg13 (glRMatrix q N) := by
    ext x y; simp [leg13, leg23, σ]
  have e := congrArg (fun M => M.submatrix σ σ) (glRMatrix_yangBaxter q (N := N))
  simp only [← submatrix_mul_equiv _ _ σ σ σ, h1, h2, h3] at e
  have a₁ : leg12 (glR21 q⁻¹ N) * leg12 (glR21 q N) = 1 := by
    rw [← leg12_mul]; simpa using congrArg leg12 (glR21_mul_inv q⁻¹ N) |>.trans leg12_one
  have a₂ : leg12 (glR21 q N) * leg12 (glR21 q⁻¹ N) = 1 := by
    rw [← leg12_mul, glR21_mul_inv, leg12_one]
  calc leg23 (glRMatrix q N) * leg13 (glRMatrix q N) * leg12 (glR21 q⁻¹ N)
      = leg12 (glR21 q⁻¹ N) * (leg12 (glR21 q N) * leg23 (glRMatrix q N) *
          leg13 (glRMatrix q N)) * leg12 (glR21 q⁻¹ N) := by
        rw [← mul_assoc, ← mul_assoc, a₁, one_mul]
    _ = _ := by
        rw [e]
        simp only [mul_assoc, a₂, mul_one]

end Numerical

end QuantumGroup.QuiverFrobenius
