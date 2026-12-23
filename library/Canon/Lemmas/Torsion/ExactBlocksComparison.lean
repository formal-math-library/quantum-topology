/-
Comparison of the torsions of twisted exact augmented complexes.
-/
import Canon.Lemmas.Torsion.ConjugateBlocks

/-!
# The torsions of two twisted exact augmented complexes

Two exact augmented complexes over a ring, a chain map that keeps the augmentation and a
representation conjugate to one by parity triangular Gaussian matrices give complexes of blocks
with the same torsion up to sign and to the determinants of the chain map on the homology.

* `Torsion.exists_torsion_sq_eq_of_isAugmentedExact`: the comparison.
-/

open CategoryTheory Matrix
open scoped Kronecker

namespace Torsion

variable {Λ : Type*} [Ring Λ] {F : Type} [Field F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F)

/-- The blocks of a chain map commute with the blocks of the differentials. -/
theorem comp_map_comm {ι κ ι' κ' : Type*} [Fintype κ] [Fintype ι'] {A : Matrix ι κ Λ}
    {A' : Matrix ι' κ' Λ} {f : Matrix ι ι' Λ} {f' : Matrix κ κ' Λ} (h : A * f' = f * A') :
    Matrix.comp _ _ _ _ F (A.map Φ) * Matrix.comp _ _ _ _ F (f'.map Φ) =
      Matrix.comp _ _ _ _ F (f.map Φ) * Matrix.comp _ _ _ _ F (A'.map Φ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have h' := congrArg (fun X => Φ (X p q) i j) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type, map_mul] using h'

variable (Ψ : Λ →+* Matrix (Fin k) (Fin k) GaussianInt) (φ : GaussianInt →+* F)
  (Q : Matrix (Fin k) (Fin k) F)

/-- The changes of the blocks carry the blocks of any matrix to those of it. -/
theorem map_blockMatrix_mul_blockChange_eq {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)] {a a' : ℕ → ℕ}
    (eD : ∀ n, Fin (a n) ≃ ι n) (eD' : ∀ n, Fin (a' n) ≃ ι' n)
    (hQ : ∀ x, (Ψ x).map φ * Q = Q * Φ x) (n : ℕ) (f : Matrix (ι n) (ι' n) Λ) :
    (blockMatrix Ψ (f.submatrix (eD n) (eD' n))).map φ * blockChange eD' Q n =
      blockChange eD Q n * Matrix.comp _ _ _ _ F (f.map Φ) := by
  have h : (blockMatrix Ψ (f.submatrix (eD n) (eD' n))).map φ =
      (Matrix.comp _ _ _ _ F (f.map fun x => (Ψ x).map φ)).submatrix
        (finProdFinEquiv.symm.trans ((eD n).prodCongr (Equiv.refl _)))
        (finProdFinEquiv.symm.trans ((eD' n).prodCongr (Equiv.refl _))) :=
    rfl
  rw [h, blockChange, blockChange, Matrix.submatrix_mul_equiv, comp_map_mul_one_kronecker]
  conv_rhs => rw [← Matrix.submatrix_id_id (Matrix.comp _ _ _ _ F (f.map Φ)),
    ← Matrix.submatrix_mul _ _ _ id id Function.bijective_id, one_kronecker_mul_comp_map]
  ext x y
  simp [hQ]

/-- **The torsions of two twisted exact augmented complexes.**  If the blocks of a chain map that
keeps the augmentation carry the homology basis `h'` to the combinations with the coefficients `a`
of the basis `h`, the square of the torsion of `h'` is that of the torsion of `h` by the
alternating product of the determinants. -/
theorem exists_torsion_sq_eq_of_isAugmentedExact {c : Fin k → Bool}
    (hΨ : ∀ x, IsParityTriangular c c (Ψ x)) (hQ : ∀ x, (Ψ x).map φ * Q = Q * Φ x)
    (hdet : Q.det = 1 ∨ Q.det = -1) (ε : Λ →+* ℤ) {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)]
    {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ} {D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) Λ}
    (hD : IsAugmentedExact ε D) (hD' : IsAugmentedExact ε D')
    (f : ∀ n, Matrix (ι n) (ι' n) Λ) (hf : ∀ n, D n * f (n + 1) = f n * D' n)
    (hf0 : ∀ q, ∑ p, ε (f 0 p q) = 1) {N N' : ℕ → ℕ} (e : ∀ n, ι n × Fin k ≃ Fin (N n))
    (e' : ∀ n, ι' n × Fin k ≃ Fin (N' n)) {d : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD.mul_succ)).homology i))
    (h' : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex
      (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
      (comp_map_mul_eq_zero Φ D' hD'.mul_succ)).homology i))
    (a : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F)
    (ha : ∀ i j, (HomologicalComplex.homologyMap
      (matrixComplexMap (hM := comp_map_mul_eq_zero Φ D' hD'.mul_succ)
        (hM' := comp_map_mul_eq_zero Φ D hD.mul_succ)
        (fun n => Matrix.comp _ _ _ _ F ((f n).map Φ)) fun n => comp_map_comm Φ (hf n)) i).hom
          (h' i j) = ∑ l, a i l j • h i l)
    (m : ℕ) (hm : ∀ i, m < i → IsEmpty (ι i)) (hm' : ∀ i, m < i → IsEmpty (ι' i)) :
    torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D' n).map Φ))
        (comp_map_mul_eq_zero Φ D' hD'.mul_succ) e') h' ^ 2 =
      ((∏ i ∈ Finset.range (m + 1), (a i).det ^ ((-1 : ℤ) ^ (i + 1))) *
        torsion _ (matrixBasis (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
          (comp_map_mul_eq_zero Φ D hD.mul_succ) e) h) ^ 2 := by
  let eD : ∀ n, Fin (Fintype.card (ι n)) ≃ ι n := fun n => (Fintype.equivFin (ι n)).symm
  let eD' : ∀ n, Fin (Fintype.card (ι' n)) ≃ ι' n := fun n => (Fintype.equivFin (ι' n)).symm
  have hcard : ∀ i, m < i → Fintype.card (ι i) = 0 :=
    fun i hi => Fintype.card_eq_zero_iff.2 (hm i hi)
  have hcard' : ∀ i, m < i → Fintype.card (ι' i) = 0 :=
    fun i hi => Fintype.card_eq_zero_iff.2 (hm' i hi)
  let B : ∀ n, Matrix (Fin (Fintype.card (ι n))) (Fin (Fintype.card (ι (n + 1)))) Λ :=
    fun n => (D n).submatrix (eD n) (eD (n + 1))
  let B' : ∀ n, Matrix (Fin (Fintype.card (ι' n))) (Fin (Fintype.card (ι' (n + 1)))) Λ :=
    fun n => (D' n).submatrix (eD' n) (eD' (n + 1))
  have hB : IsAugmentedExact ε B := hD.submatrix eD
  have hB' : IsAugmentedExact ε B' := hD'.submatrix eD'
  obtain ⟨g', hg', ht'⟩ := exists_torsion_eq_or_neg_blockMatrix Φ Ψ φ D' eD' Q hD'.mul_succ
    hB'.mul_succ hQ hdet e' h' m hcard'
  obtain ⟨g₀, hg₀, ht₀⟩ := exists_torsion_eq_or_neg_blockMatrix Φ Ψ φ D eD Q hD.mul_succ
    hB.mul_succ hQ hdet e h m hcard
  have hfB : ∀ n, B n * (f (n + 1)).submatrix (eD (n + 1)) (eD' (n + 1)) =
      (f n).submatrix (eD n) (eD' n) * B' n := fun n => by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hf]
  obtain ⟨g, hg, ht⟩ := exists_torsion_eq_or_neg_of_isAugmentedExact hΨ φ ε hB hB'
    (fun n => (f n).submatrix (eD n) (eD' n)) hfB
    (fun q => (Equiv.sum_comp (eD 0) fun p => ε (f 0 p (eD' 0 q))).trans (hf0 _))
    g' m hcard hcard'
  have key : ∀ i j, g i j = ∑ l, a i l j • g₀ i l := by
    intro i j
    rw [hg i j, hg' i j]
    simp only [hg₀, ← map_smul, ← map_sum, ← ha i j]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp]
    congr 3
    ext n x
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [matrixComplexMap_f_apply _ (fun n => map_blockMatrix_comm φ (hfB n)),
      matrixComplexMap_f_apply, matrixComplexMap_f_apply, matrixComplexMap_f_apply,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      map_blockMatrix_mul_blockChange_eq Φ Ψ φ Q eD eD' hQ n (f n)]
  have hdetEq : ∀ i, (g₀ i).det (g i) = (a i).det := fun i => by
    rw [Module.Basis.det_apply]
    congr 1
    ext l j
    rw [Module.Basis.toMatrix_apply, key, Module.Basis.repr_sum_self]
  have hchange := torsion_homology_basis_change _
    (matrixBasis (fun i => (blockMatrix Ψ (B i)).map φ)
      (map_mul_map_eq_zero φ (blockMatrix_mul_eq_zero Ψ hB.mul_succ)) fun _ => Equiv.refl _)
    g₀ g m (fun i hi => by simp [hcard i hi])
  rw [Finset.prod_congr rfl fun i _ => by rw [hdetEq i]] at hchange
  have hsq : ∀ {x y : F}, x = y ∨ x = -y → x ^ 2 = y ^ 2 := by
    rintro x y (rfl | rfl)
    · rfl
    · exact neg_sq y
  rw [← hsq ht', ← hsq ht, hchange, mul_pow, mul_pow, hsq ht₀]

end Torsion
