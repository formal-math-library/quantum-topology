/-
The torsion of the cone of a map into a matched complex of matrices.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Expansion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Expansions along a matching

The cone of a chain map of complexes of matrices whose rows at the lower indices of a matching
vanish, and whose blocks at the critical indices and blocks of the matching have determinants of
square one, has torsion a sign.

## Main results

* `SpineCalculus.exists_sign_matTorsion_coneMat_of_matching`: the torsion of the cone.
-/

noncomputable section

open Matrix SpineCalculus.Torsion

namespace SpineCalculus

variable {F : Type} [Field F] {ι ι' σ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)] [∀ n, Fintype (σ n)] [∀ n, DecidableEq (σ n)]

/-- **The cone along a matching.** Let `E` split the indices of `M'` into critical, lower and
upper ones, and let the chain map `P` vanish in the lower rows, with the block in the critical
rows and the blocks of the boundary between upper and lower indices of determinants of square
one.  Then the cone of `P` has torsion a sign. -/
theorem exists_sign_matTorsion_coneMat_of_matching (hσ : IsEmpty (σ 0))
    (E : ∀ n, ι n ⊕ (σ (n + 1) ⊕ σ n) ≃ ι' n) {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι' i))
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (P : ∀ n, Matrix (ι' n) (ι n) F) (hP : ∀ n, M' n * P (n + 1) = P n * M n)
    (hlow : ∀ n a j, P n (E n (Sum.inr (Sum.inl a))) j = 0)
    (hkept : ∀ n, ((P n).submatrix (fun i => E n (Sum.inl i)) id).det ^ 2 = 1)
    (hL : ∀ n, ((M' n).submatrix (fun a => E n (Sum.inr (Sum.inl a)))
      fun b => E (n + 1) (Sum.inr (Sum.inr b))).det ^ 2 = 1) :
    ∃ s : ℤˣ, matTorsion (coneMat M' M P) = ((s : ℤ) : F) := by
  classical
  let S : ∀ n, Matrix (ι' n) (σ n) F := fun n =>
    (1 : Matrix (ι' n) (ι' n) F).submatrix id fun b => E n (Sum.inr (Sum.inr b))
  have hd : ∀ n, (expansionMat M' P S (fun n => (E n).symm) n).det ^ 2 = 1 := by
    intro n
    rw [← det_submatrix_equiv_self ((Equiv.sumAssoc (ι n) (σ (n + 1)) (σ n)).trans (E n))]
    have hblocks : (expansionMat M' P S (fun n => (E n).symm) n).submatrix
          ((Equiv.sumAssoc (ι n) (σ (n + 1)) (σ n)).trans (E n))
          ((Equiv.sumAssoc (ι n) (σ (n + 1)) (σ n)).trans (E n)) =
        fromBlocks (fromBlocks ((P n).submatrix (fun i => E n (Sum.inl i)) id)
            ((M' n).submatrix (fun i => E n (Sum.inl i))
              fun b => E (n + 1) (Sum.inr (Sum.inr b))) 0
            ((M' n).submatrix (fun a => E n (Sum.inr (Sum.inl a)))
              fun b => E (n + 1) (Sum.inr (Sum.inr b)))) 0
          ((fromCols (P n) (M' n * S (n + 1))).submatrix
            (fun u => E n (Sum.inr (Sum.inr u))) id) 1 := by
      ext ((i | i) | i) ((j | j) | j) <;>
        simp [expansionMat, S, hlow, Matrix.one_apply, Matrix.mul_apply]
    rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, det_fromBlocks_zero₂₁, mul_pow,
      hkept, hL, one_mul]
  have hu : ∀ n, IsUnit (expansionMat M' P S (fun n => (E n).symm) n).det := fun n =>
    IsUnit.of_mul_eq_one _ ((sq _).symm.trans (hd n))
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_expansion (F := F) hσ (fun n => (E n).symm) hm
  have hsq : matTorsion (coneMat M' M P) ^ 2 = 1 := by
    rw [hs M' M P S hM' hM hP hu, mul_pow, ← Finset.prod_pow, sq ((s : ℤ) : F),
      intUnit_cast_mul_self, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm ((-1 : ℤ) ^ (i + 1)), _root_.zpow_mul,
      zpow_natCast, hd, _root_.one_zpow]
  rcases sq_eq_one_iff.1 hsq with h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨-1, by rw [h]; simp⟩

end SpineCalculus

end
