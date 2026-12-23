/-
The cup product matrix of the standard presentation of a surface group in an orthogonal
representation.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Canon.Lemmas.SymplecticVolume.PairingDet

/-!
# The cup product matrix of a surface group

Orthogonal matrices `a (i, 0)`, `a (i, 1)` whose product of commutators is `1` give the twisted
cochain complex `ℝⁿ → ℝ^(2gn) → ℝⁿ` of the polygon with the sides `∏ [aᵢ, bᵢ]`.  The cup
product on its fundamental class is a matrix that is triangular in the handles, has determinant
`±1`, and exchanges the complex with its transpose.  Hence the determinant of the cup product
pairing on the first cohomology is the quotient of the determinants of the two differentials.

## Main statements

* `SymplecticVolume.coboundary₁_mul_coboundary₀`: the differentials compose to zero.
* `SymplecticVolume.abs_det_cupMatrix`: the cup product matrix has determinant `±1`.
* `SymplecticVolume.cupMatrix_add_transpose`: it is skew on cocycles.
* `SymplecticVolume.sq_det_frame_eq_abs_det_cupPairing`: the symplectic volume is the torsion.
-/

open Matrix

namespace SymplecticVolume

variable {g : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
  (a : Fin g × Fin 2 → Matrix ν ν ℝ)

/-- The conjugate `a b aᵀ` of the second generator of a handle by the first. -/
def handleConj (i : Fin g) : Matrix ν ν ℝ :=
  a (i, 0) * a (i, 1) * (a (i, 0))ᵀ

/-- The commutator of the two generators of a handle. -/
def handleComm (i : Fin g) : Matrix ν ν ℝ :=
  handleConj a i * (a (i, 1))ᵀ

/-- The product of the commutators of the handles before the `k`-th. -/
def prefixProd (k : ℕ) : Matrix ν ν ℝ :=
  ((List.ofFn (handleComm a)).take k).prod

/-- The derivative of the commutator of a handle in each of its two generators. -/
def handleDeriv (i : Fin g) : Fin 2 → Matrix ν ν ℝ :=
  ![1 - handleConj a i, a (i, 0) - handleComm a i]

/-- The cup product inside one handle. -/
def handleCup (i : Fin g) : Fin 2 → Fin 2 → Matrix ν ν ℝ :=
  ![![1 - handleConj a i, a (i, 0) - handleComm a i + (a (i, 1))ᵀ],
    ![-(a (i, 1) * (a (i, 0))ᵀ), 1 - a (i, 1) * (a (i, 0))ᵀ * (a (i, 1))ᵀ]]

/-- The cup product between two generators. -/
def cupBlock (p q : Fin g × Fin 2) : Matrix ν ν ℝ :=
  if p.1 < q.1 then
    (prefixProd a p.1 * handleDeriv a p.1 p.2)ᵀ * (prefixProd a q.1 * handleDeriv a q.1 q.2)
  else if p.1 = q.1 then handleCup a p.1 p.2 q.2 else 0

/-- The coboundary of a vector: `ξ ↦ ξ - a x ξ` at the generator `x`. -/
def coboundary₀ : Matrix ((Fin g × Fin 2) × ν) ν ℝ :=
  Matrix.of fun p c => (1 - a p.1) p.2 c

/-- The value at the relator of the cocycle with given values at the generators. -/
def coboundary₁ : Matrix ν ((Fin g × Fin 2) × ν) ℝ :=
  Matrix.of fun c p => (prefixProd a p.1.1 * handleDeriv a p.1.1 p.1.2) c p.2

/-- The matrix of the cup product on the fundamental class of the polygon. -/
def cupMatrix : Matrix ((Fin g × Fin 2) × ν) ((Fin g × Fin 2) × ν) ℝ :=
  Matrix.of fun p q => cupBlock a p.1 q.1 p.2 q.2

variable {a}

/-- The empty prefix is `1`. -/
theorem prefixProd_zero : prefixProd a 0 = 1 := by
  simp [prefixProd]

/-- The next prefix is the present one times the next commutator. -/
theorem prefixProd_succ (i : Fin g) :
    prefixProd a (i + 1) = prefixProd a i * handleComm a i := by
  rw [prefixProd, prefixProd, List.take_succ_eq_append_getElem (by simp), List.prod_append]
  simp

variable (ha : ∀ x, a x * (a x)ᵀ = 1)
include ha

/-- The commutators are orthogonal. -/
theorem handleComm_mul_transpose (i : Fin g) : handleComm a i * (handleComm a i)ᵀ = 1 := by
  have h₀ : (a (i, 0))ᵀ * a (i, 0) = 1 := mul_eq_one_comm.1 (ha _)
  have h₁ : (a (i, 1))ᵀ * a (i, 1) = 1 := mul_eq_one_comm.1 (ha _)
  simp only [handleComm, handleConj, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (a (i, 1))ᵀ, h₁, Matrix.one_mul, ← Matrix.mul_assoc (a (i, 0))ᵀ, h₀,
    Matrix.one_mul, ← Matrix.mul_assoc (a (i, 1)), ha, Matrix.one_mul, ha]

/-- The prefixes are orthogonal. -/
theorem transpose_prefixProd_mul (k : ℕ) : (prefixProd a k)ᵀ * prefixProd a k = 1 := by
  induction k with
  | zero => simp [prefixProd_zero]
  | succ k ih =>
    by_cases hk : k < g
    · rw [prefixProd_succ ⟨k, hk⟩, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (prefixProd a k)ᵀ, ih, Matrix.one_mul]
      exact mul_eq_one_comm.1 (handleComm_mul_transpose ha _)
    · have : prefixProd a (k + 1) = prefixProd a k := by
        rw [prefixProd, prefixProd, List.take_of_length_le (by simp; omega),
          List.take_of_length_le (by simp; omega)]
      rwa [this]

/-- In one handle the derivative of the commutator takes the coboundary to `1` minus the
commutator. -/
theorem handleDeriv_mul_coboundary (i : Fin g) :
    ∑ x, handleDeriv a i x * (1 - a (i, x)) = 1 - handleComm a i := by
  have h₀ : (a (i, 0))ᵀ * a (i, 0) = 1 := mul_eq_one_comm.1 (ha _)
  have h₁ : (a (i, 1))ᵀ * a (i, 1) = 1 := mul_eq_one_comm.1 (ha _)
  have hC : handleConj a i * a (i, 0) = a (i, 0) * a (i, 1) := by
    rw [handleConj, Matrix.mul_assoc, h₀, Matrix.mul_one]
  have hK : handleComm a i * a (i, 1) = handleConj a i := by
    rw [handleComm, Matrix.mul_assoc, h₁, Matrix.mul_one]
  simp [handleDeriv, Matrix.sub_mul, Matrix.mul_sub, hC, hK]
  abel

/-- In one handle the coboundary, paired by the cup product, gives the derivative of the
commutator. -/
theorem coboundary_mul_handleCup (i : Fin g) (y : Fin 2) :
    ∑ x, (1 - a (i, x))ᵀ * handleCup a i x y = handleDeriv a i y := by
  have h₀ : (a (i, 0))ᵀ * a (i, 0) = 1 := mul_eq_one_comm.1 (ha _)
  have h₁ : (a (i, 1))ᵀ * a (i, 1) = 1 := mul_eq_one_comm.1 (ha _)
  have e₁ : ∀ W, (a (i, 0))ᵀ * (a (i, 0) * W) = W := fun W => by
    rw [← Matrix.mul_assoc, h₀, Matrix.one_mul]
  have e₂ : ∀ W, (a (i, 1))ᵀ * (a (i, 1) * W) = W := fun W => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  fin_cases y <;>
    simp [handleCup, handleDeriv, handleComm, handleConj, transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, h₀, e₁, e₂] <;>
    abel

/-- The cup product in one handle is skew modulo the square of the derivative of the
commutator. -/
theorem handleCup_add_transpose (i : Fin g) (x y : Fin 2) :
    handleCup a i x y + (handleCup a i y x)ᵀ = (handleDeriv a i x)ᵀ * handleDeriv a i y := by
  have h₀ : (a (i, 0))ᵀ * a (i, 0) = 1 := mul_eq_one_comm.1 (ha _)
  have h₁ : (a (i, 1))ᵀ * a (i, 1) = 1 := mul_eq_one_comm.1 (ha _)
  have e₁ : ∀ W, (a (i, 0))ᵀ * (a (i, 0) * W) = W := fun W => by
    rw [← Matrix.mul_assoc, h₀, Matrix.one_mul]
  have e₂ : ∀ W, (a (i, 1))ᵀ * (a (i, 1) * W) = W := fun W => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have e₃ : ∀ W, a (i, 0) * ((a (i, 0))ᵀ * W) = W := fun W => by
    rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
  have e₄ : ∀ W, a (i, 1) * ((a (i, 1))ᵀ * W) = W := fun W => by
    rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
  fin_cases x <;> fin_cases y <;>
    simp [handleCup, handleDeriv, handleComm, handleConj, transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, h₀, ha, e₁, e₂, e₃] <;>
    abel

omit ha in
/-- An orthogonal matrix has determinant `±1`. -/
theorem abs_det_eq_one {A : Matrix ν ν ℝ} (h : A * Aᵀ = 1) : |A.det| = 1 := by
  have h' := congrArg det h
  rw [det_mul, det_transpose, det_one] at h'
  rcases mul_self_eq_one_iff.1 h' with e | e <;> simp [e]

/-- The cup product of one handle has determinant `±1`. -/
theorem abs_det_handleCup (i : Fin g) :
    |(fromBlocks (handleCup a i 0 0) (handleCup a i 0 1) (handleCup a i 1 0)
      (handleCup a i 1 1)).det| = 1 := by
  set A := a (i, 0)
  set B := a (i, 1)
  have hA : A * Aᵀ = 1 := ha _
  have h₀ : Aᵀ * A = 1 := mul_eq_one_comm.1 hA
  have h₁ : Bᵀ * B = 1 := mul_eq_one_comm.1 (ha _)
  have e₁ : ∀ W, Aᵀ * (A * W) = W := fun W => by rw [← Matrix.mul_assoc, h₀, Matrix.one_mul]
  have key : fromBlocks (handleCup a i 0 0) (handleCup a i 0 1) (handleCup a i 1 0)
      (handleCup a i 1 1) * fromBlocks 1 (A * Bᵀ - Bᵀ) 0 1 =
        fromBlocks (handleCup a i 0 0) (A * Bᵀ) (handleCup a i 1 0) 0 := by
    simp [fromBlocks_multiply, handleCup, handleComm, handleConj, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, e₁, A, B, ha (i, 1)]
    abel
  have h' := congrArg (fun N => |det N|) key
  simp only [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one] at h'
  rw [h']
  have hswap : (fromBlocks (handleCup a i 0 0) (A * Bᵀ) (handleCup a i 1 0) 0).submatrix id
      (Equiv.sumComm ν ν) = fromBlocks (A * Bᵀ) (handleCup a i 0 0) 0 (handleCup a i 1 0) := by
    ext (r | r) (c | c) <;> simp
  have h'' := congrArg (fun N => |det N|) hswap
  simp only [det_permute', det_fromBlocks_zero₂₁, abs_mul] at h''
  have hs : |((Equiv.Perm.sign (Equiv.sumComm ν ν) : ℤˣ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.sumComm ν ν)) with e | e <;> simp [e]
  rw [hs, one_mul] at h''
  rw [h'', det_mul, abs_mul, det_transpose, abs_det_eq_one hA, abs_det_eq_one (ha _)]
  have h₁₀ : |(handleCup a i 1 0).det| = 1 := by
    simp [handleCup, det_neg, abs_mul, det_mul, det_transpose, abs_det_eq_one (ha _)]
  rw [h₁₀]
  norm_num

/-- The cup product matrix has determinant `±1`. -/
theorem abs_det_cupMatrix : |(cupMatrix a).det| = 1 := by
  have hbt : (cupMatrix a).BlockTriangular fun p => p.1.1 := by
    intro p q hpq
    simp [cupMatrix, cupBlock, not_lt.2 hpq.le, (ne_of_lt hpq).symm]
  rw [hbt.det_fintype, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  let e : ν ⊕ ν ≃ {p : (Fin g × Fin 2) × ν // p.1.1 = i} :=
    { toFun := fun s => s.elim (fun c => ⟨((i, 0), c), rfl⟩) fun c => ⟨((i, 1), c), rfl⟩
      invFun := fun p => if p.1.1.2 = 0 then Sum.inl p.1.2 else Sum.inr p.1.2
      left_inv := by rintro (c | c) <;> simp
      right_inv := by
        rintro ⟨⟨⟨j, x⟩, c⟩, rfl⟩
        fin_cases x <;> simp }
  rw [← det_submatrix_equiv_self e]
  have : ((cupMatrix a).toSquareBlock (fun p => p.1.1) i).submatrix e e =
      fromBlocks (handleCup a i 0 0) (handleCup a i 0 1) (handleCup a i 1 0)
        (handleCup a i 1 1) := by
    ext (r | r) (c | c) <;> simp [e, toSquareBlock_def, cupMatrix, cupBlock]
  rw [this]
  exact abs_det_handleCup ha i

/-- The coboundary, transposed, times the cup product is the evaluation at the relator. -/
theorem transpose_coboundary₀_mul_cupMatrix :
    (coboundary₀ a)ᵀ * cupMatrix a = coboundary₁ a := by
  have key : ∀ q : Fin g × Fin 2, ∑ p, (1 - a p)ᵀ * cupBlock a p q =
      prefixProd a q.1 * handleDeriv a q.1 q.2 := by
    rintro ⟨j, y⟩
    set W := prefixProd a j * handleDeriv a j y with hW
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i : Fin g, ∑ x, (1 - a (i, x))ᵀ * cupBlock a (i, x) (j, y) =
        (if i < j then (prefixProd a i - prefixProd a (i + 1))ᵀ * W else 0) +
          if i = j then handleDeriv a j y else 0 := by
      intro i
      rcases lt_trichotomy i j with h | h | h
      · simp only [cupBlock, if_pos h, if_neg h.ne, add_zero, prefixProd_succ, ← hW]
        rw [show prefixProd a i - prefixProd a i * handleComm a i =
            prefixProd a i * ∑ x, handleDeriv a i x * (1 - a (i, x)) by
          rw [handleDeriv_mul_coboundary ha, Matrix.mul_sub, Matrix.mul_one]]
        simp only [Matrix.mul_sum, transpose_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
      · subst h
        simp only [cupBlock, lt_irrefl, if_false, if_true, coboundary_mul_handleCup ha, zero_add]
      · simp [cupBlock, not_lt.2 h.le, h.ne']
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq'
      Finset.univ j fun _ => handleDeriv a j y]
    simp only [Finset.mem_univ, if_true]
    have hfilter : (∑ i : Fin g,
        if i < j then (prefixProd a i - prefixProd a (i + 1))ᵀ * W else 0) =
        (1 - prefixProd a j)ᵀ * W := by
      rw [← prefixProd_zero (a := a), ← Finset.sum_range_sub' (prefixProd a) j, transpose_sum,
        Matrix.sum_mul, Finset.sum_range]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => ⟨k, k.2.trans j.2⟩) (fun _ _ _ => by simp)
        (fun _ _ _ _ _ _ h => Fin.ext (by simpa using h)) (fun i _ hi => ?_) fun k _ _ => ?_
      · have hij : i < j := by by_contra h; simp [h] at hi
        exact ⟨⟨i, hij⟩, by simp, by simpa [hij] using hi, rfl⟩
      · simp [show (⟨k, k.2.trans j.2⟩ : Fin g) < j from k.2]
    rw [hfilter, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, hW,
      ← Matrix.mul_assoc, transpose_prefixProd_mul ha, Matrix.one_mul, sub_add_cancel]
  ext c ⟨q, d⟩
  show _ = (prefixProd a q.1 * handleDeriv a q.1 q.2) c d
  rw [← key q, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ => rfl

/-- The cup product matrix is skew modulo the square of the evaluation at the relator. -/
theorem cupMatrix_add_transpose :
    cupMatrix a + (cupMatrix a)ᵀ = (coboundary₁ a)ᵀ * coboundary₁ a := by
  ext ⟨⟨i, x⟩, c⟩ ⟨⟨j, y⟩, d⟩
  have key : cupBlock a (i, x) (j, y) + (cupBlock a (j, y) (i, x))ᵀ =
      (prefixProd a i * handleDeriv a i x)ᵀ * (prefixProd a j * handleDeriv a j y) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [cupBlock, h, not_lt.2 h.le, h.ne']
    · subst h
      simp only [cupBlock, lt_irrefl, if_false, if_true, handleCup_add_transpose ha,
        transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (prefixProd a i)ᵀ, transpose_prefixProd_mul ha, Matrix.one_mul]
    · simp [cupBlock, h, not_lt.2 h.le, h.ne']
  exact congrFun₂ key c d

variable (hrel : prefixProd a g = 1)
include hrel

/-- The differentials of the cochain complex compose to zero. -/
theorem coboundary₁_mul_coboundary₀ : coboundary₁ a * coboundary₀ a = 0 := by
  have key : ∑ p : Fin g × Fin 2, prefixProd a p.1 * handleDeriv a p.1 p.2 * (1 - a p) = 0 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i : Fin g, ∑ x, prefixProd a i * handleDeriv a i x * (1 - a (i, x)) =
        prefixProd a i - prefixProd a (i + 1) := by
      intro i
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_sum, handleDeriv_mul_coboundary ha, prefixProd_succ, Matrix.mul_sub,
        Matrix.mul_one]
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      ← Finset.sum_range fun k => prefixProd a k - prefixProd a (k + 1),
      Finset.sum_range_sub', hrel, prefixProd_zero, sub_self]
  ext c d
  rw [← key]
  simp only [mul_apply, coboundary₁, coboundary₀, of_apply, Matrix.sum_apply]
  exact Fintype.sum_prod_type _

/-- The cup product times the coboundary is minus the transposed evaluation at the relator. -/
theorem cupMatrix_mul_coboundary₀ :
    cupMatrix a * coboundary₀ a = -(coboundary₁ a)ᵀ := by
  rw [eq_sub_of_add_eq (cupMatrix_add_transpose ha), Matrix.sub_mul, Matrix.mul_assoc,
    coboundary₁_mul_coboundary₀ ha hrel, Matrix.mul_zero, zero_sub,
    ← transpose_coboundary₀_mul_cupMatrix ha, transpose_mul, transpose_transpose]

/-- **The symplectic volume is the torsion.** For cocycles `h` and a right inverse `s` of the
evaluation at the relator, the square of the determinant of the coboundaries, `h` and `s` together
is the absolute value of the determinant of the cup product pairing of the columns of `h`. -/
theorem sq_det_frame_eq_abs_det_cupPairing {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : Matrix ((Fin g × Fin 2) × ν) κ ℝ) (s : Matrix ((Fin g × Fin 2) × ν) ν ℝ)
    (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν)
    (hh : coboundary₁ a * h = 0) (hs : coboundary₁ a * s = 1) :
    ((fromCols (fromCols (coboundary₀ a) h) s).submatrix id e.symm).det ^ 2 =
      |(hᵀ * cupMatrix a * h).det| :=
  sq_det_frame_eq_abs_det_cocyclePairing _ _ _ h s e (coboundary₁_mul_coboundary₀ ha hrel)
    (transpose_coboundary₀_mul_cupMatrix ha) (cupMatrix_mul_coboundary₀ ha hrel)
    (abs_det_cupMatrix ha) hh hs

end SymplecticVolume
