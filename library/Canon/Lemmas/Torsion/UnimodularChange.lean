/-
The torsion with based homology after a change of bases of determinant plus or minus one.
-/
import Canon.Lemmas.Torsion.Expansion
import Canon.Lemmas.Torsion.MappingCone

/-!
# Changes of bases of determinant `±1`

Two complexes of matrices that are intertwined by square matrices of determinant `±1` in chosen
orders of the standard bases have, up to sign, the same torsion in corresponding bases of the
homology.

* `Torsion.matrixComplexMap`: the chain map given by intertwining matrices.
* `Torsion.exists_torsion_eq_or_neg_of_det_eq`: the invariance.
-/

open CategoryTheory

namespace Torsion

universe u

variable {F : Type u} [Field F] {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)] {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
  {hM : ∀ n, M n * M (n + 1) = 0} {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F}
  {hM' : ∀ n, M' n * M' (n + 1) = 0}

omit [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)] in
/-- Matrices that commute with the differentials give a chain map. -/
theorem mulVecLin_comm (P : ∀ n, Matrix (ι' n) (ι n) F)
    (hP : ∀ n, M' n * P (n + 1) = P n * M n) (n : ℕ) (x : ι (n + 1) → F) :
    (P n).mulVecLin ((M n).mulVec x) = (M' n).mulVec ((P (n + 1)).mulVecLin x) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP n]

/-- The chain map given by intertwining matrices. -/
noncomputable def matrixComplexMap (P : ∀ n, Matrix (ι' n) (ι n) F)
    (hP : ∀ n, M' n * P (n + 1) = P n * M n) : matrixComplex M hM ⟶ matrixComplex M' hM' :=
  matrixComplexHom M hM M' hM' (fun n => (P n).mulVecLin) (mulVecLin_comm P hP)

omit [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)] in
/-- The chain map given by intertwining matrices multiplies by them. -/
theorem matrixComplexMap_f_apply (P : ∀ n, Matrix (ι' n) (ι n) F)
    (hP : ∀ n, M' n * P (n + 1) = P n * M n) (n : ℕ) (x : ι n → F) :
    ((matrixComplexMap (hM := hM) (hM' := hM') P hP).f n).hom x = (P n).mulVec x :=
  rfl

omit [∀ n, DecidableEq (ι' n)] in
/-- **Invariance under changes of bases of determinant `±1`.** -/
theorem exists_torsion_eq_or_neg_of_det_eq (P : ∀ n, Matrix (ι' n) (ι n) F)
    (hP : ∀ n, M' n * P (n + 1) = P n * M n) {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    (e' : ∀ n, ι' n ≃ Fin (N n))
    (hdet : ∀ n, ((P n).submatrix (e' n).symm (e n).symm).det = 1 ∨
      ((P n).submatrix (e' n).symm (e n).symm).det = -1)
    {k : ℕ → ℕ} (h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M hM).homology i))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ∃ h' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i),
      (∀ i j, h' i j = (HomologicalComplex.homologyMap
        (matrixComplexMap (hM := hM) (hM' := hM') P hP) i).hom (h i j)) ∧
      (torsion _ (matrixBasis M' hM' e') h' = torsion _ (matrixBasis M hM e) h ∨
        torsion _ (matrixBasis M' hM' e') h' = -torsion _ (matrixBasis M hM e) h) := by
  let f := matrixComplexMap (hM := hM) (hM' := hM') P hP
  let c := matrixBasis M hM e
  let c' := matrixBasis M' hM' e'
  let s : ∀ i, Fin 0 → (matrixComplex M' hM').X i := fun i => Fin.elim0
  have hseq : ∀ i, bracket (c' i) (expansionSeq f c s i) =
      ((P i).submatrix (e' i).symm (e i).symm).det := by
    intro i
    unfold bracket
    rw [dif_pos (by simp), Module.Basis.det_apply]
    congr 1
    ext a b
    have hb : Fin.cast (by simp : N i = N i + (0 + 0)) b = Fin.castAdd (0 + 0) b := Fin.ext rfl
    rw [Module.Basis.toMatrix_apply]
    simp only [Function.comp_apply, hb, expansionSeq, Fin.append_left]
    refine (matrixBasis_repr M' hM' e' i _ a).trans ?_
    change (P i).mulVec (matrixBasis M hM e i b) _ = _
    rw [matrixBasis_apply]
    exact congrFun (Matrix.mulVec_single_one (P i) ((e i).symm b)) _
  have hne : ∀ i, bracket (c' i) (expansionSeq f c s i) ≠ 0 := fun i => by
    rw [hseq i]
    rcases hdet i with h1 | h1 <;> rw [h1] <;> simp
  obtain ⟨h', hh⟩ := exists_basis_homologyMap_of_expansion f c c' s rfl hne h
  obtain ⟨r, -, -, hτ⟩ := torsion_eq_mul_of_expansion f c c' s rfl
    (fun i => ((P i).submatrix (e' i).symm (e i).symm).det)
    (fun i => (hseq i) ▸ hne i) hseq h h' hh m hm
  refine ⟨h', hh, ?_⟩
  rw [hτ]
  have hsign : ∀ S : Finset ℕ, (∏ i ∈ S, ((-1 : F) ^ (0 * (k i + r i)) *
      ((P i).submatrix (e' i).symm (e i).symm).det) ^ ((-1 : ℤ) ^ (i + 1))) = 1 ∨
      (∏ i ∈ S, ((-1 : F) ^ (0 * (k i + r i)) *
      ((P i).submatrix (e' i).symm (e i).symm).det) ^ ((-1 : ℤ) ^ (i + 1))) = -1 := by
    intro S
    induction S using Finset.induction with
    | empty => exact Or.inl Finset.prod_empty
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, zero_mul, pow_zero, one_mul]
      rcases hdet i with h1 | h1 <;> rcases neg_one_pow_eq_or ℤ (i + 1) with h2 | h2 <;>
        rcases ih with h3 | h3 <;> rw [h1, h2, h3] <;> simp
  rcases hsign (Finset.range (m + 1)) with h1 | h1 <;> rw [h1]
  · exact Or.inl (one_mul _)
  · exact Or.inr (neg_one_mul _)

end Torsion
