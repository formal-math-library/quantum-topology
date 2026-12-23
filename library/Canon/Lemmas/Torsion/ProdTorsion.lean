/-
Lemmas only: the torsion of a product of based free complexes.
-/
import Canon.Lemmas.Algebra.Homology.ElementwiseProd
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Lemmas.Torsion.BlockDiagonal
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The torsion of a product of based free complexes

After extension of scalars to a field the torsion of a product of two based free complexes, in
the juxtaposed bases, is up to sign the product of their torsions.

* `Torsion.prodBasis`: the juxtaposed bases.
* `Torsion.exists_acyclicTorsion_extendScalars_prod_eq`: the formula.
-/

open CategoryTheory ChainComplex

namespace Torsion

universe u

variable {R : Type u} [CommRing R] {K : Type u} [Field K] (ι : R →+* K)
  {P Q : ChainComplex (ModuleCat.{u} R) ℕ} {N N' : ℕ → ℕ}
  (b : ∀ n, Module.Basis (Fin (N n)) R (P.X n)) (c : ∀ n, Module.Basis (Fin (N' n)) R (Q.X n))

/-- The juxtaposed bases of a product of two based complexes. -/
noncomputable def prodBasis (n : ℕ) :
    Module.Basis (Fin (N n + N' n)) R ((prodComplex P Q).X n) :=
  ((b n).prod (c n)).reindex finSumFinEquiv

theorem basisMatrix_prodComplex (i : ℕ) :
    basisMatrix (prodComplex P Q) (prodBasis b c) i =
      (Matrix.fromBlocks (basisMatrix P b i) 0 0 (basisMatrix Q c i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold basisMatrix prodBasis
  rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases r with r | r <;> rcases s with s | s <;>
    simp [Module.Basis.prod_apply, LinearMap.toMatrix_apply]

/-- **The torsion of a product** is up to sign the product of the torsions. -/
theorem exists_acyclicTorsion_extendScalars_prod_eq (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (hm' : ∀ i, m < i → N' i = 0) :
    ∃ ε : ℤˣ, acyclicTorsion (ExtendScalars.complex ι (prodComplex P Q))
        (fun n => ExtendScalars.basis ι (prodBasis b c n)) =
      ((ε : ℤ) : K) *
        (acyclicTorsion (ExtendScalars.complex ι P) (fun n => ExtendScalars.basis ι (b n)) *
          acyclicTorsion (ExtendScalars.complex ι Q) (fun n => ExtendScalars.basis ι (c n))) := by
  have hmc : ∀ i, m < i → N i + N' i = 0 := fun i hi => by rw [hm i hi, hm' i hi]
  rw [(acyclicTorsion_extendScalars_eq_matrixComplex ι _ (prodBasis b c) m hmc).2,
    (acyclicTorsion_extendScalars_eq_matrixComplex ι P b m hm).2,
    (acyclicTorsion_extendScalars_eq_matrixComplex ι Q c m hm').2]
  set A := fun i => (basisMatrix P b i).map ι
  set B := fun i => (basisMatrix Q c i).map ι
  have hA : ∀ i, A i * A (i + 1) = 0 := map_mul_map_eq_zero ι (basisMatrix_mul P b)
  have hB : ∀ i, B i * B (i + 1) = 0 := map_mul_map_eq_zero ι (basisMatrix_mul Q c)
  have hAB : ∀ i, Matrix.fromBlocks (A i) 0 0 (B i) *
      Matrix.fromBlocks (A (i + 1)) 0 0 (B (i + 1)) = 0 := fun i => by
    simp [Matrix.fromBlocks_multiply, hA i, hB i]
  have hmul : ∀ i, (Matrix.fromBlocks (A i) 0 0 (B i)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm *
      (Matrix.fromBlocks (A (i + 1)) 0 0 (B (i + 1))).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm = 0 := fun i => by
    rw [Matrix.submatrix_mul_equiv, hAB i, Matrix.submatrix_zero]
    rfl
  have he : (fun i => (basisMatrix (prodComplex P Q) (prodBasis b c) i).map ι) =
      fun i => (Matrix.fromBlocks (A i) 0 0 (B i)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    funext i
    rw [basisMatrix_prodComplex, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
    simp [A, B]
  rw [(acyclicTorsion_matrixComplex_of_eq he _ hmul _).2,
    (acyclicTorsion_matrixComplex_submatrix _ hAB (fun _ => finSumFinEquiv.symm) hmul
      (fun _ => Equiv.refl _) m hmc).2]
  rcases (acyclicTorsion_matrixComplex_fromBlocks A hA B hB hAB
      (fun _ => finSumFinEquiv.symm.symm.trans (Equiv.refl _)) (fun _ => Equiv.refl _)
      (fun _ => Equiv.refl _) m hmc).2 with h | h
  · exact ⟨1, by rw [h]; simp [A, B]⟩
  · exact ⟨-1, by rw [h]; simp [A, B]⟩

end Torsion
