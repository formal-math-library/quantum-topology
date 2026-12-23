import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The characteristic polynomial of a block companion matrix

For a matrix in block companion form with first block column `a 0, …, a (m - 1)`, the
characteristic polynomial is the determinant of the monic matrix polynomial
`X ^ m - ∑ i, X ^ (m - 1 - i) • a i`. For the slice at a nilpotent matrix with two equal Jordan
blocks this describes the fibres of the adjoint quotient by monic `2 × 2` matrix polynomials.
-/

open Matrix Finset Polynomial

namespace Symplectic.NilpotentSlice

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The characteristic polynomial of a block companion matrix is the determinant of the monic
matrix polynomial of its first block column. -/
theorem charpoly_eq_det_matrixPolynomial
    (y : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R)
    (hy : ∀ (i j : Fin (n + 1)) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0) :
    y.charpoly = det (Matrix.of fun a b : ι => (if a = b then X ^ (n + 1) else 0) -
      ∑ i : Fin (n + 1), X ^ (n - (i : ℕ)) * C (y (i, a) (0, b))) := by
  -- the partial Horner sums of the matrix polynomial
  let P : ℕ → Matrix ι ι R[X] := fun k => Matrix.of fun a b => (if a = b then X ^ k else 0) -
    ∑ i : Fin (n + 1), if (i : ℕ) < k then X ^ (k - 1 - (i : ℕ)) * C (y (i, a) (0, b)) else 0
  have hP0 : P 0 = 1 := by
    ext a b
    simp [P, one_apply]
  have hPtop : P (n + 1) = Matrix.of fun a b : ι => (if a = b then X ^ (n + 1) else 0) -
      ∑ i : Fin (n + 1), X ^ (n - (i : ℕ)) * C (y (i, a) (0, b)) := by
    refine Matrix.ext fun a b => ?_
    simp [P, Fin.is_le]
  have hPsucc : ∀ (i : Fin (n + 1)) a b,
      P ((i : ℕ) + 1) a b = X * P i a b - C (y (i, a) (0, b)) := by
    intro i a b
    have h1 : ∀ k : Fin (n + 1),
        (if (k : ℕ) < (i : ℕ) + 1 then X ^ ((i : ℕ) + 1 - 1 - k) * C (y (k, a) (0, b)) else 0) =
        X * (if (k : ℕ) < (i : ℕ) then X ^ ((i : ℕ) - 1 - k) * C (y (k, a) (0, b)) else 0) +
          (if k = i then C (y (i, a) (0, b)) else 0) := by
      intro k
      rcases lt_trichotomy (k : ℕ) i with h | h | h
      · rw [if_pos (h.trans (Nat.lt_succ_self _)), if_pos h,
          if_neg (fun hk => h.ne (congrArg Fin.val hk)), add_zero, ← mul_assoc, ← pow_succ']
        congr 2
        omega
      · obtain rfl := Fin.ext h
        simp
      · rw [if_neg (by omega), if_neg (by omega), mul_zero, zero_add,
          if_neg (fun hk => h.ne' (congrArg Fin.val hk))]
    simp only [P, of_apply]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), ← Finset.mul_sum, mul_sub]
    split <;> ring
  -- the unipotent matrix that clears the first block column
  let Q : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R[X] := Matrix.of fun p q =>
    if q.1 = 0 then P p.1 p.2 q.2 else if p = q then 1 else 0
  have hQdet : Q.det = 1 := by
    have hQ : Q.BlockTriangular (fun p => OrderDual.toDual p.1) := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      have hlt : i < j := h
      simp only [Q, of_apply]
      rw [if_neg (fun h0 : j = 0 => by subst h0; exact Fin.not_lt_zero _ hlt),
        if_neg (fun h0 => hlt.ne (congrArg Prod.fst h0))]
    rw [hQ.det_fintype]
    refine Finset.prod_eq_one fun k _ => ?_
    suffices hk : Q.toSquareBlock (fun p => OrderDual.toDual p.1) k = 1 by rw [hk, det_one]
    ext ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩
    have hij : i = j := OrderDual.toDual.injective (hi.trans hj.symm)
    subst hij
    simp only [toSquareBlock_def, Q, of_apply, one_apply, Subtype.mk.injEq, Prod.mk.injEq,
      true_and]
    split_ifs with h0 h1 h1 <;> simp_all
  let M := y.charmatrix * Q
  have hcol : ∀ (i : Fin (n + 1)) a b, M (i, a) (0, b) =
      if (i : ℕ) = n then P (n + 1) a b else 0 := by
    intro i a b
    have hterm : ∀ q : Fin (n + 1) × ι, y.charmatrix (i, a) q * Q q (0, b) =
        (if (i, a) = q then X * P i a b else 0) - C (y (i, a) q) * P q.1 q.2 b := by
      intro q
      simp only [Q, of_apply, if_pos, charmatrix_apply, diagonal_apply, sub_mul, ite_mul,
        zero_mul]
      congr 1
      split
      next h => subst h; rfl
      next h => rfl
    simp only [M, mul_apply]
    rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_sub_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), Fintype.sum_prod_type, Fin.sum_univ_succ]
    have h0 : ∑ c, C (y (i, a) (0, c)) * P (0 : Fin (n + 1)) c b = C (y (i, a) (0, b)) := by
      simp [hP0, one_apply]
    rw [h0]
    have hrest : ∀ k : Fin n, ∑ c, C (y (i, a) (k.succ, c)) * P k.succ c b =
        if (k : ℕ) = i then P ((i : ℕ) + 1) a b else 0 := by
      intro k
      split
      next hk =>
        rw [Finset.sum_eq_single a]
        · rw [hy _ _ _ _ (by simp), if_pos ⟨by simp [hk], rfl⟩, map_one, one_mul]
          simp [hk]
        · intro c _ hc
          rw [hy _ _ _ _ (by simp), if_neg (fun h => hc h.2.symm), map_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      next hk =>
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hy _ _ _ _ (by simp), if_neg (fun h => hk (by simp at h; omega)), map_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun k _ => hrest k), ← sub_sub, ← hPsucc]
    split
    next hi => rw [hi, Finset.sum_eq_zero fun k _ => if_neg (by omega), sub_zero]
    next hi =>
      rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin n)]
      · simp
      · exact fun k _ hk => if_neg fun h => hk (Fin.ext h)
      · exact fun h => absurd (Finset.mem_univ _) h
  have hoff : ∀ (i j : Fin (n + 1)) a b, j ≠ 0 → M (i, a) (j, b) =
      if a = b then (if i = j then X else 0) - (if (i : ℕ) + 1 = j then 1 else 0) else 0 := by
    intro i j a b hj
    have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp only [M, mul_apply, Q, of_apply, if_neg hj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, charmatrix_apply, diagonal_apply,
      hy _ _ _ _ hj', Prod.mk.injEq]
    by_cases h1 : i = j <;> by_cases h2 : a = b <;> by_cases h3 : (i : ℕ) + 1 = j <;>
      simp [h1, h2, h3]
  -- move the last block row to the top
  let τ : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm
  let σ : Equiv.Perm (Fin (n + 1) × ι) := Equiv.prodCongrLeft fun _ => τ
  have hτ0 : (τ 0 : ℕ) = n := by
    have : τ 0 = Fin.last n := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp [this]
  have hτ : ∀ i : Fin (n + 1), i ≠ 0 → (τ i : ℕ) + 1 = i := by
    intro i hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    have : τ k.succ = k.castSucc := by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    simp [this]
  have hσ : ∀ p : Fin (n + 1) × ι, σ p = (τ p.1, p.2) := fun p => rfl
  have hσdet : (M.submatrix σ id).det = (-1 : R[X]) ^ (n * Fintype.card ι) * M.det := by
    rw [det_permute]
    congr 1
    rw [show Equiv.Perm.sign σ = ((-1 : ℤˣ) ^ n) ^ Fintype.card ι by
      simp [σ, τ, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_symm, sign_finRotate]]
    simp [← pow_mul]
  have hT : (M.submatrix σ id).BlockTriangular fun p => -p.1 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hlt : -j < -i := h
    simp only [submatrix_apply, hσ, id_eq]
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hlt
    by_cases hj : j = 0
    · subst hj
      rw [hcol, if_neg]
      have := hτ i hi
      omega
    · rw [hoff _ _ _ _ hj]
      have hij : (i : ℕ) < j := by
        have e1 := Fin.val_neg' i
        have e2 := Fin.val_neg' j
        have hlt' : ((-j : Fin (n + 1)) : ℕ) < (-i : Fin (n + 1)) := hlt
        have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        rw [Nat.mod_eq_of_lt (by omega)] at e1 e2
        omega
      have := hτ i hi
      rw [if_neg (fun h : τ i = j => by rw [h] at this; omega), if_neg (fun h : (τ i : ℕ) + 1 = j => by omega)]
      simp
  have hblock : ∀ k : Fin (n + 1),
      ((M.submatrix σ id).toSquareBlock (fun p => -p.1) k).det =
        if k = 0 then (P (n + 1)).det else (-1 : R[X]) ^ Fintype.card ι := by
    intro k
    let e : ι ≃ {p : Fin (n + 1) × ι // -p.1 = k} :=
      { toFun := fun a => ⟨(-k, a), neg_neg k⟩
        invFun := fun p => p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨i, a⟩, hp⟩ => by
          subst hp
          simp }
    rw [← det_submatrix_equiv_self e]
    split
    next hk =>
      subst hk
      congr 1
      ext a b
      simp [e, toSquareBlock_def, hσ, hcol, hτ0]
    next hk =>
      have : ((M.submatrix σ id).toSquareBlock (fun p => -p.1) k).submatrix e e =
          diagonal fun _ => (-1 : R[X]) := by
        ext a b
        simp only [e, toSquareBlock_def, submatrix_apply, Equiv.coe_fn_mk, id_eq, hσ, of_apply]
        rw [hoff _ _ _ _ (neg_ne_zero.2 hk), diagonal_apply, if_pos (hτ _ (neg_ne_zero.2 hk)),
          if_neg (fun h : τ (-k) = -k => by have := hτ _ (neg_ne_zero.2 hk); rw [h] at this; omega)]
        simp
      rw [this, det_diagonal, Finset.prod_const, Finset.card_univ]
  have hMdet : M.det = y.charpoly := by
    simp only [M, det_mul, hQdet, mul_one, Matrix.charpoly]
  have key := hT.det_fintype
  rw [hσdet, Finset.prod_congr rfl (fun k _ => hblock k), Fin.prod_univ_succ, if_pos rfl,
    Finset.prod_congr rfl (fun (k : Fin n) _ => if_neg (Fin.succ_ne_zero k)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (Fintype.card ι) n,
    mul_comm (P (n + 1)).det, hMdet] at key
  rw [← hPtop]
  exact (isUnit_one.neg.pow (n * Fintype.card ι)).mul_left_cancel key

end Symplectic.NilpotentSlice
