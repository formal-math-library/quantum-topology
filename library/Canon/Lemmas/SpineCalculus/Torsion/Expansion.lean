/-
The torsion of the cone of an expansion.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Cone
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Cones of expansions

Let `f : C' → C` be a chain map of complexes of matrices and `S n` matrices of `σ n` chains of
`C n` such that the columns of `f n`, of `∂ S (n + 1)` and of `S n` form together an invertible
matrix `P n` in every degree (`expansionMat`).  The torsion of the cone of `f` is then the
alternating product of the determinants of the `P n`, up to a sign that only depends on the
index types (`exists_matTorsion_coneMat_expansion`).
-/

open Matrix

namespace SpineCalculus.Torsion

variable {F : Type} [Field F] {ι ι' σ : ℕ → Type} [∀ n, Fintype (ι n)]

/-- The square matrix of the columns of `f n`, of `∂ S (n + 1)` and of `S n`, in the order
given by `e n`. -/
def expansionMat (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι' n) F)
    (S : ∀ n, Matrix (ι n) (σ n) F) (e : ∀ n, ι n ≃ ι' n ⊕ (σ (n + 1) ⊕ σ n)) (n : ℕ) :
    Matrix (ι n) (ι n) F :=
  (fromCols (f n) (fromCols (M n * S (n + 1)) (S n))).submatrix id (e n)

omit [∀ n, Fintype (ι n)] in
/-- The exchange of the two last summands of a sum of three types. -/
def sumRightComm (α β γ : Type) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β :=
  (Equiv.sumAssoc α β γ).trans
    ((Equiv.sumCongr (Equiv.refl α) (Equiv.sumComm β γ)).trans (Equiv.sumAssoc α γ β).symm)

variable [∀ n, Fintype (ι' n)] [∀ n, Fintype (σ n)] [∀ n, DecidableEq (ι n)]
  [∀ n, DecidableEq (ι' n)] [∀ n, DecidableEq (σ n)]

/-- **Expansions.**  The torsion of the cone of an expansion is the alternating product of the
determinants of its matrices `expansionMat`, up to a sign that only depends on the index
types. -/
theorem exists_matTorsion_coneMat_expansion (hσ : IsEmpty (σ 0))
    (e : ∀ n, ι n ≃ ι' n ⊕ (σ (n + 1) ⊕ σ n)) {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F)
      (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι' n) F)
      (S : ∀ n, Matrix (ι n) (σ n) F),
      (∀ n, M n * M (n + 1) = 0) → (∀ n, M' n * M' (n + 1) = 0) →
      (∀ n, M n * f (n + 1) = f n * M' n) → (∀ n, IsUnit (expansionMat M f S e n).det) →
      matTorsion (coneMat M M' f) = ((s : ℤ) : F) *
        ∏ i ∈ Finset.range (m + 1),
          (expansionMat M f S e i).det ^ ((-1 : ℤ) ^ (i + 1)) := by
  have hsum : ∀ i, m < i → IsEmpty (ι' i ⊕ (σ (i + 1) ⊕ σ i)) := fun i hi =>
    (e i).isEmpty_congr.1 (hι i hi)
  have hι' : ∀ i, m < i → IsEmpty (ι' i) := fun i hi =>
    ⟨fun x => (hsum i hi).elim (Sum.inl x)⟩
  have hσ1 : ∀ i, m < i → IsEmpty (σ (i + 1)) := fun i hi =>
    ⟨fun x => (hsum i hi).elim (Sum.inr (Sum.inl x))⟩
  have hτ : ∀ i, m + 1 < i → IsEmpty (σ (i + 1) ⊕ σ i) := fun i hi =>
    ⟨fun x => (hsum i (by omega)).elim (Sum.inr x)⟩
  let G : ∀ n, (ι' n ⊕ shiftIdx ι' n) ⊕ (σ (n + 1) ⊕ σ n) ≃ ι n ⊕ shiftIdx ι' n := fun n =>
    (sumRightComm _ _ _).trans (Equiv.sumCongr (e n).symm (Equiv.refl _))
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_submatrix (F := F) G (isEmpty_sum_shiftIdx hι hι')
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_fromBlocks (F := F)
    (κ := fun n => σ (n + 1) ⊕ σ n) (isEmpty_sum_shiftIdx hι' hι') hτ
  obtain ⟨s₃, hs₃⟩ := exists_matTorsion_coneMat_one (F := F) hι'
  obtain ⟨s₄, hs₄⟩ := exists_matTorsion_elementary (F := F) (κ := fun n => σ (n + 1)) (ι := σ)
    (fun _ => 1) hσ1 hσ (fun n => Equiv.refl _)
  refine ⟨s₁ * s₂ * s₃ * s₄, fun M M' f S hM hM' hf hδ => ?_⟩
  -- the source enlarged by the elementary complex, read in the indices of the target
  let E : ∀ n, Matrix (σ (n + 1) ⊕ σ n) (σ (n + 1 + 1) ⊕ σ (n + 1)) F := fun n =>
    fromBlocks 0 1 0 0
  let M₂ : ∀ n, Matrix (ι n) (ι (n + 1)) F := fun n =>
    (fromBlocks (M' n) 0 0 (E n)).submatrix (e n) (e (n + 1))
  let f₂ : ∀ n, Matrix (ι n) (ι' n) F := fun n =>
    (fromRows (1 : Matrix (ι' n) (ι' n) F) 0).submatrix (e n) id
  have hM₂ : ∀ n, M₂ n * M₂ (n + 1) = 0 := fun n => by
    simp only [M₂, E, submatrix_mul_equiv, fromBlocks_multiply, hM' n]
    simp
  have hf₂ : ∀ n, M₂ n * f₂ (n + 1) = f₂ n * M' n := fun n => by
    rw [submatrix_mul_equiv, fromBlocks_mul_fromRows]
    ext i j
    rw [submatrix_apply, mul_apply]
    cases h : e n i <;> simp [f₂, h, one_apply]
  have hconj := matTorsion_coneMat_conj (M := M) (M₂ := M₂) (M' := M') (M'₂ := M') (f := f)
    (f₂ := f₂) (D := expansionMat M f S e) (D' := fun _ => 1) hδ
    (fun n => by rw [det_one]; exact isUnit_one)
    (fun n => by
      unfold expansionMat
      simp only [M₂, E, submatrix_mul_equiv, fromCols_mul_fromBlocks]
      rw [show M n * (fromCols (f (n + 1)) (fromCols (M (n + 1) * S (n + 1 + 1))
          (S (n + 1)))).submatrix id (e (n + 1)) =
        (M n * fromCols (f (n + 1)) (fromCols (M (n + 1) * S (n + 1 + 1)) (S (n + 1)))).submatrix
          id (e (n + 1)) from rfl]
      rw [mul_fromCols, mul_fromCols, ← Matrix.mul_assoc, hM n, hf n, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]
      simp)
    (fun n => by rw [Matrix.one_mul, Matrix.mul_one])
    (fun n => by
      unfold expansionMat
      simp only [f₂, submatrix_mul_equiv, fromCols_mul_fromRows]
      simp)
    hι hι'
  have hblock : (fun n => (coneMat M₂ M' f₂ n).submatrix (G n) (G (n + 1))) = fun n =>
      fromBlocks (coneMat M' M' (fun _ => 1) n)
        ((coneMat M₂ M' f₂ n).submatrix (G n ∘ Sum.inl) (G (n + 1) ∘ Sum.inr)) 0 (E n) := by
    funext n
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [G, sumRightComm, coneMat, M₂, E, f₂, one_apply]
  have hcomp : ∀ n, (coneMat M₂ M' f₂ n).submatrix (G n) (G (n + 1)) *
      (coneMat M₂ M' f₂ (n + 1)).submatrix (G (n + 1)) (G (n + 1 + 1)) = 0 := fun n => by
    rw [submatrix_mul_equiv, coneMat_mul_eq_zero M₂ M' f₂ hM₂ hM' hf₂ n, submatrix_zero,
      Pi.zero_apply, Pi.zero_apply]
  have h1 := hs₁ (coneMat M₂ M' f₂)
  rw [hblock, hs₂ _ _ _ (fun n => by rw [← congrFun hblock n, ← congrFun hblock (n + 1)]
                                     exact hcomp n)
    (by rw [hs₃ M' hM']; exact intUnit_cast_ne_zero s₃), hs₃ M' hM'] at h1
  have hE : matTorsion E = ((s₄ : ℤ) : F) := by
    rw [← hs₄]
    congr 1
    funext n
    simp [E]
  rw [hE, hconj] at h1
  have hP : (∏ i ∈ Finset.range (m + 1), (expansionMat M f S e i).det ^ ((-1 : ℤ) ^ i)) *
      ∏ i ∈ Finset.range (m + 1), (expansionMat M f S e i).det ^ ((-1 : ℤ) ^ (i + 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_add₀ (hδ i).ne_zero, pow_succ, mul_neg_one, add_neg_cancel, zpow_zero]
  simp only [det_one, _root_.one_zpow, Finset.prod_const_one, mul_one] at h1
  have h2 := congrArg (fun y => y * ∏ i ∈ Finset.range (m + 1),
    (expansionMat M f S e i).det ^ ((-1 : ℤ) ^ (i + 1))) (eq_intUnit_cast_mul h1)
  rw [mul_right_comm, hP, one_mul] at h2
  rw [h2]
  simp only [intUnit_cast_mul]
  ring

end SpineCalculus.Torsion
