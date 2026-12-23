/-
S-equivalence and relations closed under congruences and enlargements.
-/
import Canon.LinearAlgebra.Matrix.SEquivalence
import Canon.Lemmas.SEquivalence.Closed
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# S-equivalence as the least closed relation

S-equivalence, carried to all finite index types by a numbering, is closed under congruences and
both enlargements, and every closed relation contains it.

* `Matrix.isSEquivClosed_sEquivalent`: S-equivalence is closed.
* `Matrix.IsSEquivalent.rel`: a closed relation contains S-equivalence.
-/

namespace Matrix

variable {ι κ : Type}

/-- Congruence by the permutation matrix of an equivalence renumbers rows and columns. -/
theorem transpose_submatrix_one_mul_mul [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (e : κ ≃ ι) :
    ((1 : Matrix ι ι ℤ).submatrix id e).transpose * A * (1 : Matrix ι ι ℤ).submatrix id e =
      A.submatrix e e := by
  ext i j
  simp [mul_apply, one_apply]

/-- A closed relation does not see a renumbering. -/
theorem IsSEquivClosed.rel_submatrix
    {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
    (hR : IsSEquivClosed R) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (e : κ ≃ ι) : R A (A.submatrix e e) := by
  have h := hR.congr A ((1 : Matrix ι ι ℤ).submatrix id e) ((1 : Matrix ι ι ℤ).submatrix e id)
    (by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id])
    (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_equiv])
  rwa [transpose_submatrix_one_mul_mul] at h

/-- The enlargement by a row as a block matrix. -/
theorem enlargeRow_eq (A : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    enlargeRow A ξ = fromBlocks A 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0] := by
  ext (i | r) (j | s) <;> try fin_cases r
  all_goals (try fin_cases s)
  all_goals simp [enlargeRow, enlargeCol]

/-- **A closed relation contains S-equivalence.** -/
theorem IsSEquivalent.rel
    {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
    (hR : IsSEquivClosed R) {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (h : IsSEquivalent V W) : R V W := by
  suffices key : ∀ a b, Relation.EqvGen IsSEquivalent.Move a b → R a.2 b.2 from key _ _ h
  intro a b hab
  induction hab with
  | rel a b h =>
    cases h with
    | congr V P hP => exact hR.congr V P P⁻¹ (mul_nonsing_inv _ hP) (nonsing_inv_mul _ hP)
    | column V ξ =>
      exact hR.trans (hR.col V ξ) (hR.rel_submatrix (enlargeCol V ξ) finSumFinEquiv.symm)
    | row V ξ =>
      show R V (((fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0])).reindex
        finSumFinEquiv finSumFinEquiv)
      rw [← enlargeRow_eq]
      exact hR.trans (hR.row V ξ) (hR.rel_submatrix (enlargeRow V ξ) finSumFinEquiv.symm)
  | refl a => exact hR.refl a.2
  | symm a b _ ih => exact hR.symm ih
  | trans a b c _ _ ih₁ ih₂ => exact hR.trans ih₁ ih₂

/-- A renumbering is a congruence. -/
theorem IsSEquivalent.submatrix {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ) (e : Fin b ≃ Fin a) :
    IsSEquivalent A (A.submatrix e e) := by
  obtain rfl : b = a := by simpa using Fintype.card_congr e
  have hdet : IsUnit ((1 : Matrix (Fin b) (Fin b) ℤ).submatrix id e).det := by
    rw [det_permute', det_one, mul_one]
    exact (Equiv.Perm.sign e).isUnit
  have h := Relation.EqvGen.rel _ _ (IsSEquivalent.Move.congr A _ hdet)
  rwa [transpose_submatrix_one_mul_mul] at h

/-- Two numberings give S-equivalent matrices. -/
theorem IsSEquivalent.reindex {a b : ℕ} (A : Matrix ι ι ℤ) (e : ι ≃ Fin a) (f : ι ≃ Fin b) :
    IsSEquivalent (A.submatrix e.symm e.symm) (A.submatrix f.symm f.symm) := by
  convert IsSEquivalent.submatrix (A.submatrix e.symm e.symm) (f.symm.trans e) using 1
  ext i j
  simp

/-- **S-equivalence is closed under the moves**, on all finite index types. -/
theorem isSEquivClosed_sEquivalent :
    IsSEquivClosed fun ι κ [Fintype ι] [Fintype κ] A B =>
      IsSEquivalent (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm)
        (B.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin κ).symm) where
  symm h := Relation.EqvGen.symm _ _ h
  trans h h' := Relation.EqvGen.trans _ _ _ h h'
  congr {ι κ} _ _ _ _ A P Q hPQ hQP := by
    have hcard : Fintype.card κ = Fintype.card ι := by
      simpa using (LinearEquiv.ofLinearMap (toLin' P) (toLin' Q)
        (by rw [← toLin'_mul, hPQ, toLin'_one])
        (by rw [← toLin'_mul, hQP, toLin'_one]) : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ)).finrank_eq
    set e := Fintype.equivFin ι
    obtain ⟨f⟩ : Nonempty (κ ≃ Fin (Fintype.card ι)) :=
      ⟨(Fintype.equivFin κ).trans (finCongr hcard)⟩
    have hdet : IsUnit (P.submatrix e.symm f.symm).det :=
      IsUnit.of_mul_eq_one (Q.submatrix f.symm e.symm).det (by
        rw [← det_mul, submatrix_mul_equiv, hPQ, submatrix_one_equiv, det_one])
    have h := Relation.EqvGen.rel _ _
      (IsSEquivalent.Move.congr (A.submatrix e.symm e.symm) _ hdet)
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv] at h
    exact Relation.EqvGen.trans _ _ _ h
      (IsSEquivalent.reindex (P.transpose * A * P) f (Fintype.equivFin κ))
  col {ι} _ A ξ := by
    set e := Fintype.equivFin ι
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (IsSEquivalent.Move.column (A.submatrix e.symm e.symm) (ξ ∘ e.symm))) ?_
    have hM : (fromBlocks (A.submatrix e.symm e.symm) (of fun i j => ![ξ (e.symm i), 0] j) 0
        !![0, 1; 0, 0]).reindex finSumFinEquiv finSumFinEquiv =
        (enlargeCol A ξ).submatrix
          ((Equiv.sumCongr e (Equiv.refl (Fin 2))).trans finSumFinEquiv).symm
          ((Equiv.sumCongr e (Equiv.refl (Fin 2))).trans finSumFinEquiv).symm := by
      ext i j
      rcases hi : finSumFinEquiv.symm i with x | x <;>
        rcases hj : finSumFinEquiv.symm j with y | y <;> simp [enlargeCol, hi, hj]
    simp only [Function.comp_apply]
    rw [hM]
    exact IsSEquivalent.reindex (enlargeCol A ξ) _ _
  row {ι} _ A ξ := by
    set e := Fintype.equivFin ι
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (IsSEquivalent.Move.row (A.submatrix e.symm e.symm) (ξ ∘ e.symm))) ?_
    have hM : (fromBlocks (A.submatrix e.symm e.symm) 0 (of fun i j => ![ξ (e.symm j), 0] i)
        !![0, 0; 1, 0]).reindex finSumFinEquiv finSumFinEquiv =
        (enlargeRow A ξ).submatrix
          ((Equiv.sumCongr e (Equiv.refl (Fin 2))).trans finSumFinEquiv).symm
          ((Equiv.sumCongr e (Equiv.refl (Fin 2))).trans finSumFinEquiv).symm := by
      ext i j
      rcases hi : finSumFinEquiv.symm i with x | x <;>
        rcases hj : finSumFinEquiv.symm j with y | y <;> simp [enlargeRow_eq, hi, hj]
    simp only [Function.comp_apply]
    rw [hM]
    exact IsSEquivalent.reindex (enlargeRow A ξ) _ _

/-- A closed-relation lemma read on matrices indexed by `Fin n`. -/
theorem IsSEquivalent.of_rel {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSEquivalent (V.submatrix (Fintype.equivFin (Fin n)).symm (Fintype.equivFin (Fin n)).symm)
      (W.submatrix (Fintype.equivFin (Fin m)).symm (Fintype.equivFin (Fin m)).symm)) :
    IsSEquivalent V W :=
  Relation.EqvGen.trans _ _ _ (IsSEquivalent.submatrix V (Fintype.equivFin (Fin n)).symm)
    (Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ (IsSEquivalent.submatrix W (Fintype.equivFin (Fin m)).symm)))

end Matrix
