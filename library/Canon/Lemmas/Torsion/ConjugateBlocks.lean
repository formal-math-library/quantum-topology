/-
Torsions of complexes of blocks for conjugate representations of a group.
-/
import Canon.Lemmas.Torsion.BlockHomotopyEquivalence
import Canon.Lemmas.Torsion.UnimodularChange
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Blocks of conjugate representations

A representation of a group gives a ring homomorphism from the group ring to matrices. If two
such homomorphisms are conjugate by a matrix of determinant `±1`, the complexes of their blocks
for the same matrices over the group ring have, up to sign, the same torsion in corresponding
bases of the homology, whatever the orders of the standard bases.

* `Torsion.representationBlocks`: the ring homomorphism of a representation.
* `Torsion.exists_torsion_eq_or_neg_blockMatrix`: the comparison with a complex of blocks over a
  ring that maps to the field.
-/

open CategoryTheory
open scoped Kronecker

namespace Torsion

section Representation

variable {G : Type*} [Monoid G] {R : Type*} [CommRing R] {k : ℕ}

/-- The ring homomorphism from the group ring to matrices of a representation. -/
noncomputable def representationBlocks (r : G →* Matrix (Fin k) (Fin k) R) :
    MonoidAlgebra ℤ G →+* Matrix (Fin k) (Fin k) R :=
  (MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) R) G r).toRingHom

/-- The blocks of a multiple of a group element. -/
theorem representationBlocks_single (r : G →* Matrix (Fin k) (Fin k) R) (g : G) (a : ℤ) :
    representationBlocks r (MonoidAlgebra.single g a) = a • r g :=
  MonoidAlgebra.lift_single r g a

/-- Representations intertwined by a matrix have blocks intertwined by it. -/
theorem representationBlocks_comm {S : Type*} [CommRing S] (φ : S →+* R)
    (r : G →* Matrix (Fin k) (Fin k) S) (r' : G →* Matrix (Fin k) (Fin k) R)
    (Q : Matrix (Fin k) (Fin k) R) (h : ∀ g, (r g).map φ * Q = Q * r' g) (x : MonoidAlgebra ℤ G) :
    (representationBlocks r x).map φ * Q = Q * representationBlocks r' x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Matrix.map_add _ (map_add φ), add_mul, mul_add, ha, hb]
  | single g a =>
    rw [representationBlocks_single, representationBlocks_single, Matrix.mul_smul,
      show (a • r g).map φ = a • (r g).map φ from Matrix.ext fun i j => map_zsmul φ a (r g i j),
      Matrix.smul_mul,
      h g]

end Representation

/-- Reindexing by two bijections changes a determinant at most by a sign. -/
theorem det_submatrix_equiv_eq_or_neg {R : Type*} [CommRing R] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m m R) (e f : n ≃ m) :
    (A.submatrix e f).det = A.det ∨ (A.submatrix e f).det = -A.det := by
  have h : A.submatrix e f = (A.submatrix e e).submatrix id (f.trans e.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm)) with hs | hs <;> rw [hs] <;> simp

/-- The sum defining a block of a product with a block diagonal matrix has one term. -/
theorem comp_map_mul_one_kronecker {R : Type*} [CommRing R] {k : ℕ} {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ (Matrix (Fin k) (Fin k) R)) (Q : Matrix (Fin k) (Fin k) R) :
    Matrix.comp _ _ _ _ R X * ((1 : Matrix κ κ R) ⊗ₖ Q) =
      Matrix.comp _ _ _ _ R (X.map (· * Q)) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.comp_apply, Matrix.map_apply,
    Matrix.kronecker_apply]
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [Matrix.one_apply_ne hq])
    (fun h => absurd (Finset.mem_univ q) h)]
  simp

/-- The sum defining a block of a product of a block diagonal matrix has one term. -/
theorem one_kronecker_mul_comp_map {R : Type*} [CommRing R] {k : ℕ} {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (Q : Matrix (Fin k) (Fin k) R) (X : Matrix ι κ (Matrix (Fin k) (Fin k) R)) :
    ((1 : Matrix ι ι R) ⊗ₖ Q) * Matrix.comp _ _ _ _ R X =
      Matrix.comp _ _ _ _ R (X.map (Q * ·)) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.comp_apply, Matrix.map_apply,
    Matrix.kronecker_apply]
  rw [Finset.sum_eq_single p (fun p' _ hp => by simp [Matrix.one_apply_ne (Ne.symm hp)])
    (fun h => absurd (Finset.mem_univ p) h)]
  simp

section Blocks

universe u

variable {Λ : Type*} [Ring Λ] {R : Type*} [CommRing R] {F : Type u} [Field F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F) (Ψ : Λ →+* Matrix (Fin k) (Fin k) R) (φ : R →+* F)
  {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  (D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ) {a : ℕ → ℕ} (eD : ∀ n, Fin (a n) ≃ ι n)
  (Q : Matrix (Fin k) (Fin k) F)

/-- The chain map from the blocks of one representation to those of a conjugate one. -/
noncomputable def blockChange (n : ℕ) : Matrix (Fin (a n * k)) (ι n × Fin k) F :=
  ((1 : Matrix (ι n) (ι n) F) ⊗ₖ Q).submatrix
    (finProdFinEquiv.symm.trans ((eD n).prodCongr (Equiv.refl _))) id

/-- The blocks of conjugate representations are intertwined by the block diagonal matrices. -/
theorem blockMatrix_mul_blockChange (hQ : ∀ x, (Ψ x).map φ * Q = Q * Φ x) (n : ℕ) :
    (blockMatrix Ψ ((D n).submatrix (eD n) (eD (n + 1)))).map φ * blockChange eD Q (n + 1) =
      blockChange eD Q n * Matrix.comp _ _ _ _ F ((D n).map Φ) := by
  have h : (blockMatrix Ψ ((D n).submatrix (eD n) (eD (n + 1)))).map φ =
      (Matrix.comp _ _ _ _ F ((D n).map fun x => (Ψ x).map φ)).submatrix
        (finProdFinEquiv.symm.trans ((eD n).prodCongr (Equiv.refl _)))
        (finProdFinEquiv.symm.trans ((eD (n + 1)).prodCongr (Equiv.refl _))) :=
    rfl
  rw [h, blockChange, blockChange, Matrix.submatrix_mul_equiv, comp_map_mul_one_kronecker]
  conv_rhs => rw [← Matrix.submatrix_id_id (Matrix.comp _ _ _ _ F ((D n).map Φ)),
    ← Matrix.submatrix_mul _ _ _ id id Function.bijective_id, one_kronecker_mul_comp_map]
  ext x y
  simp [hQ]

variable (hD : ∀ n, D n * D (n + 1) = 0)
  (hDa : ∀ n, (D n).submatrix (eD n) (eD (n + 1)) *
    (D (n + 1)).submatrix (eD (n + 1)) (eD (n + 2)) = 0)

omit [∀ n, DecidableEq (ι n)] in
include hD in
/-- The blocks of a complex have consecutive products zero. -/
theorem comp_map_mul_eq_zero (n : ℕ) :
    Matrix.comp _ _ _ _ F ((D n).map Φ) * Matrix.comp _ _ _ _ F ((D (n + 1)).map Φ) = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have h := congrArg (fun X => Φ (X p q) i j) (hD n)
  simpa [Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type, map_mul] using h

/-- **Comparison with a complex of blocks.** For representations conjugate by a matrix of
determinant `±1`, any order of the standard bases and any basis `h` of the homology of the blocks
of one, the images of `h` are a basis of that of the other with the same torsion up to sign. -/
theorem exists_torsion_eq_or_neg_blockMatrix (hQ : ∀ x, (Ψ x).map φ * Q = Q * Φ x)
    (hdet : Q.det = 1 ∨ Q.det = -1) {N : ℕ → ℕ} (e : ∀ n, ι n × Fin k ≃ Fin (N n))
    {d : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ)) (comp_map_mul_eq_zero Φ D hD)).homology i))
    (m : ℕ) (hm : ∀ i, m < i → a i = 0) :
    ∃ h' : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex
        (fun i => (blockMatrix Ψ ((D i).submatrix (eD i) (eD (i + 1)))).map φ)
        (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Ψ hDa))).homology i),
      (∀ i j, h' i j = (HomologicalComplex.homologyMap
        (matrixComplexMap (hM := comp_map_mul_eq_zero Φ D hD)
          (hM' := map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Ψ hDa))
          (fun n => blockChange eD Q n) (blockMatrix_mul_blockChange Φ Ψ φ D eD Q hQ)) i).hom
          (h i j)) ∧
      (torsion _ (matrixBasis (fun i => (blockMatrix Ψ ((D i).submatrix (eD i) (eD (i + 1)))).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Ψ hDa)) fun _ => Equiv.refl _) h' =
          torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
            (comp_map_mul_eq_zero Φ D hD) e) h ∨
        torsion _ (matrixBasis (fun i =>
            (blockMatrix Ψ ((D i).submatrix (eD i) (eD (i + 1)))).map φ)
          (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Ψ hDa)) fun _ => Equiv.refl _) h' =
          -torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
            (comp_map_mul_eq_zero Φ D hD) e) h) := by
  obtain rfl : N = fun n => a n * k := funext fun n => by
    simpa [Fintype.card_prod, ← Fintype.card_congr (eD n)] using (Fintype.card_congr (e n)).symm
  refine exists_torsion_eq_or_neg_of_det_eq _ _ e (fun _ => Equiv.refl _) (fun n => ?_) h m
    fun i hi => by rw [hm i hi, zero_mul]
  have hK : ((1 : Matrix (ι n) (ι n) F) ⊗ₖ Q).det = Q.det ^ Fintype.card (ι n) := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
  have hunit : ((1 : Matrix (ι n) (ι n) F) ⊗ₖ Q).det = 1 ∨
      ((1 : Matrix (ι n) (ι n) F) ⊗ₖ Q).det = -1 := by
    rw [hK]
    rcases hdet with h1 | h1 <;> rw [h1]
    · exact Or.inl (one_pow _)
    · exact neg_one_pow_eq_or F _
  rw [blockChange, Equiv.refl_symm, Equiv.coe_refl, Matrix.submatrix_submatrix,
    Function.comp_id, Function.id_comp]
  rcases det_submatrix_equiv_eq_or_neg ((1 : Matrix (ι n) (ι n) F) ⊗ₖ Q)
    (finProdFinEquiv.symm.trans ((eD n).prodCongr (Equiv.refl _))) (e n).symm with h1 | h1 <;>
    rcases hunit with h2 | h2 <;> rw [h1, h2] <;> simp

end Blocks

end Torsion
