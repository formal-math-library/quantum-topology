import Canon.Lemmas.Symplectic.NilpotentSlice.Charpoly
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Eigenspaces of block companion matrices

An eigenvector of a block companion matrix is determined by its first block. The kernel is
isomorphic to that of the last block of the first column; where this block vanishes the matrix
restricts to a block companion matrix of one size less, with the same eigenvalues apart from
`Fintype.card ι` zeros. This is the inductive structure of the slices.
-/

open Matrix Finset Polynomial

namespace Symplectic.NilpotentSlice

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The block rows of a product of a block companion matrix with a vector. -/
theorem mulVec_apply_of_companion (y : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R)
    (hy : ∀ (i j : Fin (n + 1)) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (v : Fin (n + 1) × ι → R) (i : Fin (n + 1)) (a : ι) :
    (y *ᵥ v) (i, a) = ∑ b, y (i, a) (0, b) * v (0, b) +
      if h : (i : ℕ) < n then v (⟨i + 1, Nat.succ_lt_succ h⟩, a) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  have hin : ∀ k : Fin n, ∑ c, y (i, a) (k.succ, c) * v (k.succ, c) =
      if (k : ℕ) = i then v (k.succ, a) else 0 := by
    intro k
    split
    next hk =>
      rw [Finset.sum_eq_single a]
      · rw [hy _ _ _ _ (by simp), if_pos ⟨by simp [hk], rfl⟩, one_mul]
      · intro c _ hc
        rw [hy _ _ _ _ (by simp), if_neg (fun h => hc h.2.symm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    next hk =>
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hy _ _ _ _ (by simp), if_neg (fun h => hk (by simp at h; omega)), zero_mul]
  rw [Finset.sum_congr rfl fun k _ => hin k]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · exact fun k _ hk => if_neg fun h' => hk (Fin.ext h')
    · exact fun hm => absurd (Finset.mem_univ _) hm
  next h => exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

/-- An eigenvector of a block companion matrix with vanishing first block vanishes. -/
theorem eq_zero_of_eigenvector_of_head_eq_zero
    (y : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R)
    (hy : ∀ (i j : Fin (n + 1)) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (μ : R) (v : Fin (n + 1) × ι → R) (hv : y *ᵥ v = μ • v) (h0 : ∀ a, v (0, a) = 0) :
    v = 0 := by
  suffices ∀ (k : ℕ) (hk : k < n + 1) a, v (⟨k, hk⟩, a) = 0 by
    funext ⟨i, a⟩
    exact this i i.isLt a
  intro k
  induction k with
  | zero => exact fun _ a => h0 a
  | succ k ih =>
    intro hk a
    have h := congrFun hv (⟨k, by omega⟩, a)
    rw [mulVec_apply_of_companion y hy, dif_pos (show k < n by omega), Pi.smul_apply,
      smul_eq_mul, ih (by omega) a, mul_zero] at h
    simpa [h0] using h

/-- The kernel of a block companion matrix is isomorphic, by projection to the first block, to
the kernel of the last block of the first column. -/
theorem exists_kernel_equiv (y : Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R)
    (hy : ∀ (i j : Fin (n + 1)) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0) :
    ∃ e : LinearMap.ker y.mulVecLin ≃ₗ[R]
        LinearMap.ker (Matrix.of fun a b => y (Fin.last n, a) (0, b)).mulVecLin,
      ∀ v a, (e v : ι → R) a = (v : Fin (n + 1) × ι → R) (0, a) := by
  let A : Matrix ι ι R := Matrix.of fun a b => y (Fin.last n, a) (0, b)
  let f : LinearMap.ker y.mulVecLin →ₗ[R] LinearMap.ker A.mulVecLin :=
    LinearMap.codRestrict _ ((LinearMap.funLeft R R fun a : ι => ((0 : Fin (n + 1)), a)).comp
      (LinearMap.ker y.mulVecLin).subtype) fun v => by
        rw [LinearMap.mem_ker]
        funext a
        have hv : y *ᵥ (v : Fin (n + 1) × ι → R) = 0 := v.2
        have h := congrFun hv (Fin.last n, a)
        rw [mulVec_apply_of_companion y hy, dif_neg (by simp), add_zero] at h
        exact h
  have hf : Function.Bijective f := by
    constructor
    · refine (injective_iff_map_eq_zero f).2 fun v hv => ?_
      refine Subtype.ext (eq_zero_of_eigenvector_of_head_eq_zero y hy 0 v.1 ?_ ?_)
      · rw [zero_smul]
        exact v.2
      · intro a
        exact congrFun (Subtype.ext_iff.1 hv) a
    · rintro ⟨w, hw⟩
      let v : Fin (n + 1) × ι → R := fun p =>
        if h : p.1 = 0 then w p.2
        else -∑ b, y (⟨(p.1 : ℕ) - 1, by omega⟩, p.2) (0, b) * w b
      have hv : y *ᵥ v = 0 := by
        funext ⟨i, a⟩
        rw [mulVec_apply_of_companion y hy, Pi.zero_apply]
        split
        next h =>
          have hne : (⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ : Fin (n + 1)) ≠ 0 :=
            Fin.ne_of_val_ne (Nat.succ_ne_zero _)
          simp [v, hne]
        next h =>
          have hi : i = Fin.last n := Fin.ext (by simp; omega)
          subst hi
          simpa [v, A, mulVec, dotProduct] using congrFun hw a
      exact ⟨⟨v, hv⟩, Subtype.ext (funext fun a => by simp [f, v, LinearMap.funLeft])⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun v a => rfl⟩

/-- Where the last block of the first column vanishes, leaving out the last block row and column
gives a block companion matrix of one size less whose characteristic polynomial differs by a
power of `X`. -/
theorem charpoly_eq_X_pow_mul_of_last_eq_zero
    (y : Matrix (Fin (n + 2) × ι) (Fin (n + 2) × ι) R)
    (hy : ∀ (i j : Fin (n + 2)) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (hlast : ∀ a b, y (Fin.last (n + 1), a) (0, b) = 0) :
    y.charpoly = X ^ Fintype.card ι *
      (y.submatrix (fun p : Fin (n + 1) × ι => (p.1.castSucc, p.2))
        fun p => (p.1.castSucc, p.2)).charpoly := by
  rw [charpoly_eq_det_matrixPolynomial y hy, charpoly_eq_det_matrixPolynomial (n := n) _
    fun i j a b hj => by simpa using hy i.castSucc j.castSucc a b (by simpa using hj),
    ← det_smul]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [of_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, Fin.castSucc_zero,
    Fin.sum_univ_castSucc (n := n + 1), hlast, map_zero, mul_zero, add_zero, mul_sub, mul_sum,
    mul_ite, ← pow_succ', ← mul_assoc, Fin.val_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.succ_sub (Fin.is_le i)]

end Symplectic.NilpotentSlice
