/-
The symmetry of the quantum Weyl algebra of one arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Vertex

/-!
# Reversing an arrow

Reversing the order of both bases and replacing `q` by `q⁻¹` fixes the R-matrix up to the flip, so
an edge pair `(X, D)` gives the edge pair `(-D, X)` at `q⁻¹` for the reversed arrow.

* `QuantumGroup.QuiverFrobenius.flipRev`: the flip of two legs composed with both reversals.
* `QuantumGroup.QuiverFrobenius.IsEdgePair.symm`: the reversed pair.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The flip of two legs composed with the reversals of both. -/
abbrev flipRev (a b : ℕ) : Fin a × Fin b ≃ Fin b × Fin a :=
  (Equiv.prodComm (Fin a) (Fin b)).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)

theorem glRMatrix_flipRev (q : kˣ) (N : ℕ) :
    (glRMatrix q N).submatrix (flipRev N N) (flipRev N N) = glRMatrix q N := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [glRMatrix, submatrix_apply, Matrix.of_apply, flipRev, Equiv.trans_apply,
    Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map, Prod.swap, Fin.revPerm_apply,
    Prod.mk.injEq, Fin.rev_inj, Fin.rev_lt_rev]
  grind

theorem rMat_flipRev (q : kˣ) (N : ℕ) :
    (rMat q N : Matrix _ _ B).submatrix (flipRev N N) (flipRev N N) = rMat q N := by
  rw [rMat, submatrix_map, glRMatrix_flipRev]

theorem rMat21_flipRev (q : kˣ) (N : ℕ) :
    (rMat21 q N : Matrix _ _ B).submatrix (flipRev N N) (flipRev N N) = rMat21 q N := by
  conv_rhs => rw [rMat21, ← rMat_flipRev q N]
  rfl

theorem flipMat_flipRev (a b : ℕ) :
    (flipMat B a b).submatrix (flipRev b a) (flipRev a b) = flipMat B b a := by
  ext ⟨i, j⟩ ⟨x, y⟩
  simp [flipMat, flipRev, and_comm]

omit [Algebra k B] in
theorem legOne_flipRev (A : Matrix (Fin N) (Fin M) B) (n : ℕ) :
    (legOne A n).submatrix (flipRev n N) (flipRev n M) =
      legTwo n (A.submatrix Fin.rev Fin.rev) := by
  ext ⟨i, j⟩ ⟨x, y⟩
  simp [kroneckerMap_apply, Matrix.one_apply, flipRev]

omit [Algebra k B] in
theorem legTwo_flipRev (A : Matrix (Fin N) (Fin M) B) (n : ℕ) :
    (legTwo n A).submatrix (flipRev N n) (flipRev M n) =
      legOne (A.submatrix Fin.rev Fin.rev) n := by
  ext ⟨i, j⟩ ⟨x, y⟩
  simp [kroneckerMap_apply, Matrix.one_apply, flipRev]

omit [Algebra k B] in
theorem legOne_neg (A : Matrix (Fin N) (Fin M) B) (n : ℕ) : legOne (-A) n = -legOne A n := by
  ext x y
  simp [kroneckerMap_apply]

omit [Algebra k B] in
theorem legTwo_neg (A : Matrix (Fin N) (Fin M) B) (n : ℕ) : legTwo n (-A) = -legTwo n A := by
  ext x y
  simp [kroneckerMap_apply]

/-- The reversed equation of one matrix, at `q⁻¹`. -/
theorem exch_reverse {X : Matrix (Fin N) (Fin M) B}
    (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M) :
    rMat q⁻¹ N * legTwo N (X.submatrix Fin.rev Fin.rev) * legOne (X.submatrix Fin.rev Fin.rev) M =
      legOne (X.submatrix Fin.rev Fin.rev) N * legTwo M (X.submatrix Fin.rev Fin.rev) *
        rMat21 q⁻¹ M := by
  set Y := X.submatrix Fin.rev Fin.rev
  have h' := congrArg (fun T => T.submatrix (flipRev N N) (flipRev M M)) h
  simp only [← submatrix_mul_equiv _ _ _ (flipRev N N) _,
    ← submatrix_mul_equiv _ _ _ (flipRev N M) _, ← submatrix_mul_equiv _ _ _ (flipRev M N) _,
    ← submatrix_mul_equiv _ _ _ (flipRev M M) _, legOne_flipRev, legTwo_flipRev, rMat_flipRev,
    rMat21_flipRev] at h'
  calc rMat q⁻¹ N * legTwo N Y * legOne Y M
      = rMat q⁻¹ N * (legTwo N Y * legOne Y M * rMat21 q M) * rMat21 q⁻¹ M := by
        simp only [Matrix.mul_assoc, rMat21_mul_inv, Matrix.mul_one]
    _ = legOne Y N * legTwo M Y * rMat21 q⁻¹ M := by
        rw [← h']
        simp only [← Matrix.mul_assoc, rMat_inv_mul, Matrix.one_mul]
        rfl

/-- The edge pair of the reversed arrow. -/
theorem IsEdgePair.symm {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    (h : IsEdgePair q X D) :
    IsEdgePair q⁻¹ (-D.submatrix Fin.rev Fin.rev) (X.submatrix Fin.rev Fin.rev) where
  xx := by
    simp only [← legOne.eq_def, ← legTwo.eq_def, legOne_neg, legTwo_neg, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
    exact exch_reverse h.dd
  dd := exch_reverse h.xx
  dx := by
    have h' := congrArg (fun T => T.submatrix (flipRev M N) (flipRev N M)) h.dx
    simp only [submatrix_add, Pi.add_apply, ← submatrix_mul_equiv _ _ _ (flipRev N N) _,
      ← submatrix_mul_equiv _ _ _ (flipRev M M) _, legOne_flipRev, legTwo_flipRev, rMat_flipRev,
      flipMat_flipRev] at h'
    simp only [← legOne.eq_def, ← legTwo.eq_def, legOne_neg, Matrix.mul_neg, Matrix.neg_mul,
      inv_inv, h']
    abel

end QuantumGroup.QuiverFrobenius
