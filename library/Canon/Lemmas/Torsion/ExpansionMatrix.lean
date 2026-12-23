/-
Expansions of complexes of matrices with unimodular determinants.
-/
import Canon.Lemmas.Torsion.Expansion
import Canon.Lemmas.Torsion.MatrixComplex
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Expansions of complexes of matrices

A chain map `P` of complexes of matrices with columns `S` such that the square matrices made of
the columns of `P n`, of the boundaries of `S (n + 1)` and of `S n` have determinants of square
`1` does not change the acyclicity and the absolute value of the torsion.

* `Torsion.abs_bracket_matrixBasis`: the determinant of a sequence of vectors in the standard
  basis, listed by any bijection.
* `Torsion.det_eq_prod_diag_of_rank`: a matrix that is triangular for a rank function has the
  product of its diagonal as determinant.
* `Torsion.det_mul_self_eq_one_of_rank`: a matrix that is triangular for a rank function and has
  signs on the diagonal has determinant of square `1`.
* `Torsion.abs_acyclicTorsion_eq_of_expansion_matrix`.
-/

open CategoryTheory

namespace Torsion

universe u

section Rank

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

/-- A square matrix whose entries off the diagonal lie only in rows of higher rank than their
columns has as determinant the product of its diagonal. -/
theorem det_eq_prod_diag_of_rank (A : Matrix m m R) (b : m → ℕ)
    (h : ∀ y x, y ≠ x → A y x ≠ 0 → b x < b y) : A.det = ∏ x, A x x := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    by_cases h0 : ∀ i, A (σ i) i ≠ 0
    · exfalso
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra hc
        push Not at hc
        exact hσ (Equiv.ext hc)
      have hle : ∀ j, b j ≤ b (σ j) := fun j => by
        by_cases hj : σ j = j
        · rw [hj]
        · exact (h _ _ hj (h0 j)).le
      have := Finset.sum_lt_sum (fun j _ => hle j)
        ⟨i, Finset.mem_univ i, h _ _ hi (h0 i)⟩
      rw [Equiv.sum_comp σ b] at this
      exact lt_irrefl _ this
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      rw [show (∏ j, A (σ j) j) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) hi, smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

/-- A square matrix whose entries off the diagonal lie only in rows of higher rank than their
columns, and whose diagonal entries have square `1`, has a determinant of square `1`. -/
theorem det_mul_self_eq_one_of_rank (A : Matrix m m R) (b : m → ℕ)
    (h : ∀ y x, y ≠ x → A y x ≠ 0 → b x < b y) (hd : ∀ x, A x x * A x x = 1) :
    A.det * A.det = 1 := by
  rw [det_eq_prod_diag_of_rank A b h, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ => hd x

/-- The determinant of a sequence of vectors whose coordinates, outside the diagonal, lie only
at higher ranks is the product of the diagonal coordinates. -/
theorem bracket_eq_prod_of_rank {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {n N : ℕ} (c : Module.Basis (Fin n) K V) (v : Fin N → V) (hN : n = N) (b : Fin n → ℕ)
    (h : ∀ y x, y ≠ x → c.repr (v (Fin.cast hN x)) y ≠ 0 → b x < b y) :
    bracket c v = ∏ x, c.repr (v (Fin.cast hN x)) x := by
  unfold bracket
  rw [dif_pos hN, Module.Basis.det_apply]
  exact det_eq_prod_diag_of_rank _ b h

end Rank

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The determinant of a sequence of vectors in the standard basis is up to the sign the
determinant of the square matrix of their coordinates, for any listing `κ` of the vectors. -/
theorem abs_bracket_matrixBasis {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0) {N : ℕ → ℕ}
    (e : ∀ n, ι n ≃ Fin (N n)) (n : ℕ) {L : ℕ} (κ : ι n ≃ Fin L)
    (v : Fin L → (matrixComplex M hM).X n) :
    |bracket (matrixBasis M hM e n) v| =
      |(Matrix.of fun (y x : ι n) => (v (κ x) : ι n → F) y).det| := by
  have hL : N n = L := by simpa using (Fintype.card_congr ((e n).symm.trans κ))
  unfold bracket
  rw [dif_pos hL, Module.Basis.det_apply]
  have hA : (matrixBasis M hM e n).toMatrix (v ∘ Fin.cast hL) =
      (Matrix.of fun (y x : ι n) => (v (κ x) : ι n → F) y).submatrix (e n).symm
        ((finCongr hL).trans κ.symm) := by
    ext k l
    rw [Module.Basis.toMatrix_apply]
    refine (matrixBasis_repr M hM e n ((v ∘ Fin.cast hL) l) k).trans ?_
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply]
    change _ = (v (κ (κ.symm (Fin.cast hL l))) : ι n → F) ((e n).symm k)
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hA, Matrix.abs_det_submatrix_equiv_equiv]

/-- **Expansions of complexes of matrices.**  Let `P n` commute with the differentials and let
`S n` be columns, none in degree `0`, such that the matrix of the columns of `P n`, of
`M' n * S (n + 1)` and of `S n` has determinant of square `1` in every degree.  Then the two
complexes are acyclic together, and their torsions have the same absolute value. -/
theorem abs_acyclicTorsion_eq_of_expansion_matrix {ι ι' τ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)] [∀ n, Fintype (τ n)]
    [IsEmpty (τ 0)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (P : ∀ n, Matrix (ι' n) (ι n) F) (hP : ∀ n, M' n * P (n + 1) = P n * M n)
    (S : ∀ n, Matrix (ι' n) (τ n) F) (E : ∀ n, ι n ⊕ (τ (n + 1) ⊕ τ n) ≃ ι' n)
    (hdet : ∀ n, ((Matrix.fromCols (P n) (Matrix.fromCols (M' n * S (n + 1)) (S n))).submatrix
        id (E n).symm).det *
      ((Matrix.fromCols (P n) (Matrix.fromCols (M' n * S (n + 1)) (S n))).submatrix
        id (E n).symm).det = 1)
    {N N' : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (e' : ∀ n, ι' n ≃ Fin (N' n)) (m : ℕ)
    (hm : ∀ i, m < i → N' i = 0) :
    ((matrixComplex M' hM').Acyclic ↔ (matrixComplex M hM).Acyclic) ∧
      ((matrixComplex M hM).Acyclic →
        |acyclicTorsion (matrixComplex M' hM') (matrixBasis M' hM' e')| =
          |acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e)|) := by
  classical
  let f : matrixComplex M hM ⟶ matrixComplex M' hM' :=
    { f := fun i => ModuleCat.ofHom (Matrix.mulVecLin (P i))
      comm' := by
        intro i j hij
        obtain rfl : j + 1 = i := hij
        rw [matrixComplex_d, matrixComplex_d]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        change (M' j).mulVec ((P (j + 1)).mulVec x) = (P j).mulVec ((M j).mulVec x)
        exact (Matrix.mulVec_mulVec (M := M' j) (N := P (j + 1)) x).trans
          ((congrArg (fun A => A.mulVec x) (hP j)).trans
            (Matrix.mulVec_mulVec (M := P j) (N := M j) x).symm) }
  let a : ∀ n, τ n ≃ Fin (Fintype.card (τ n)) := fun n => Fintype.equivFin (τ n)
  let s : ∀ n, Fin (Fintype.card (τ n)) → (matrixComplex M' hM').X n :=
    fun n p => (S n).col ((a n).symm p)
  let κ : ∀ n, ι' n ≃ Fin (N n + (Fintype.card (τ (n + 1)) + Fintype.card (τ n))) := fun n =>
    (E n).symm.trans
      (((e n).sumCongr (((a (n + 1)).sumCongr (a n)).trans finSumFinEquiv)).trans finSumFinEquiv)
  have hbr : ∀ n, |bracket (matrixBasis M' hM' e' n)
      (expansionSeq f (matrixBasis M hM e) s n)| = 1 := by
    intro n
    rw [abs_bracket_matrixBasis M' hM' e' n (κ n)]
    have hA : (Matrix.of fun (y x : ι' n) =>
        (expansionSeq f (matrixBasis M hM e) s n (κ n x) : ι' n → F) y) =
        (Matrix.fromCols (P n) (Matrix.fromCols (M' n * S (n + 1)) (S n))).submatrix
          id (E n).symm := by
      ext y x
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, κ, Equiv.trans_apply]
      rcases (E n).symm x with q | q | q
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
          Matrix.fromCols_apply_inl, expansionSeq, Fin.append_left, matrixBasis_apply,
          Equiv.symm_apply_apply]
        change (P n).mulVec (Pi.single q 1) y = _
        rw [Matrix.mulVec_single_one]
        rfl
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, expansionSeq, Fin.append_right, s]
        refine (congrFun (Fin.append_left (α := (matrixComplex M' hM').X n) _ _ _) y).trans ?_
        simp only [boundarySeq, Equiv.symm_apply_apply]
        exact congrFun (matrixComplex_d_apply M' hM' n ((S (n + 1)).col q)) y
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply,
          finSumFinEquiv_apply_right, Matrix.fromCols_apply_inr, expansionSeq, Fin.append_right,
          s]
        refine (congrFun (Fin.append_right (α := (matrixComplex M' hM').X n) _ _ _) y).trans ?_
        simp only [Equiv.symm_apply_apply]
        rfl
    rw [hA]
    rcases mul_self_eq_one_iff.1 (hdet n) with h | h <;> rw [h] <;> simp
  have hne : ∀ n, bracket (matrixBasis M' hM' e' n)
      (expansionSeq f (matrixBasis M hM e) s n) ≠ 0 := fun n h => by
    have := hbr n
    rw [h, abs_zero] at this
    exact zero_ne_one this
  have hσ : Fintype.card (τ 0) = 0 := Fintype.card_eq_zero
  have hiff := acyclic_iff_of_expansion f (matrixBasis M hM e) (matrixBasis M' hM' e') s hσ hne
  refine ⟨hiff, fun hC => ?_⟩
  have hC' := hiff.2 hC
  obtain ⟨r, -, -, h⟩ := torsion_eq_mul_of_expansion f (matrixBasis M hM e)
    (matrixBasis M' hM' e') s hσ _ hne (fun _ => rfl)
    (emptyHomologyBasis _ hC) (emptyHomologyBasis _ hC') (fun i j => j.elim0) m hm
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC'),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC), h, abs_mul]
  convert one_mul _ using 2
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [abs_zpow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hbr i, one_zpow]

end Torsion
