/-
The Berezinian of two graded bases as that of a matrix with a parity.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.ImageFrame

/-!
# The Berezinian of graded bases in coordinates

The change between two graded bases, repeated on every component, is a matrix on all members with
one block in each degree and component.  However its rows and columns are named inside a parity
and signed, its Berezinian is that of the bases to the number of components.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.basisMatrix`: the matrix of one component.

## Main results

* `QuantisationTheory.BVBFV.GluedState.parityBerezinian_basisMatrix`: its Berezinian.
* `QuantisationTheory.BVBFV.GluedState.parityBerezinian_eq_berezinian_pow`: named rows and columns.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open Module BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] {s : Finset ℤ}
  {ι : Type} [Fintype ι]

/-- The members of a graded basis in the degrees of `s`. -/
abbrev BasisIndex (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] (s : Finset ℤ) :
    Type :=
  Σ g : s, Fin (finrank ℝ (V g.1))

/-- The coefficients of the members of `w` on those of `a`. -/
def basisMatrix (a w : GradedBasis V) (s : Finset ℤ) :
    Matrix (BasisIndex V s) (BasisIndex V s) ℝ :=
  Matrix.blockDiagonal' fun g => ((a g.1).toMatrix (w g.1)).transpose

variable (a w : GradedBasis V) (hs : ∀ g, Nontrivial (V g) → g ∈ s)

include hs in
/-- **The Berezinian of the repeated matrix of a change of bases.** -/
theorem parityBerezinian_basisMatrix :
    parityBerezinian (fun x : BasisIndex V s × ι => (x.1.1.1 : ℤ))
        (Matrix.blockDiagonal fun _ : ι => basisMatrix a w s) =
      |berezinian a w| ^ Fintype.card ι := by
  have hblock : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      |((Matrix.blockDiagonal fun _ : ι => basisMatrix a w s).submatrix
          (fun x : {x : BasisIndex V s × ι // Q x.1.1.1} => x.1) (fun x => x.1)).det| =
        ∏ K : s × ι, if Q K.1.1 then |(a K.1.1).det (w K.1.1)| else 1 := by
    intro Q _
    let E : (Σ K : {K : s × ι // Q K.1.1}, Fin (finrank ℝ (V K.1.1.1))) ≃
        {x : BasisIndex V s × ι // Q x.1.1.1} :=
      { toFun := fun z => ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩
        invFun := fun x => ⟨⟨(x.1.1.1, x.1.2), x.2⟩, x.1.1.2⟩
        left_inv := fun z => rfl
        right_inv := fun x => rfl }
    rw [← Matrix.det_submatrix_equiv_self E,
      show ((Matrix.blockDiagonal fun _ : ι => basisMatrix a w s).submatrix
          (fun x : {x : BasisIndex V s × ι // Q x.1.1.1} => x.1) (fun x => x.1)).submatrix E E =
        Matrix.blockDiagonal' fun K : {K : s × ι // Q K.1.1} =>
          ((a K.1.1.1).toMatrix (w K.1.1.1)).transpose from ?_]
    · let : LinearOrder {K : s × ι // Q K.1.1} :=
        LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
      rw [(Matrix.blockTriangular_blockDiagonal' _).det_fintype, Finset.abs_prod,
        ← Finset.prod_filter, Finset.prod_subtype (Finset.univ.filter fun K : s × ι => Q K.1.1)
          (p := fun K => Q K.1.1) (fun K => by simp) fun K => |(a K.1.1).det (w K.1.1)|]
      refine Finset.prod_congr rfl fun K _ => congrArg _ ?_
      rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype K).symm, Basis.det_apply]
      refine Eq.trans (congrArg Matrix.det (Matrix.ext fun x y => Matrix.blockDiagonal'_apply_eq
        (fun L : {K : s × ι // Q K.1.1} => ((a L.1.1.1).toMatrix (w L.1.1.1)).transpose) K x y))
        (Matrix.det_transpose _)
    · ext ⟨⟨⟨g, i⟩, h⟩, x⟩ ⟨⟨⟨g', i'⟩, h'⟩, y⟩
      show (if i = i' then basisMatrix a w s ⟨g, x⟩ ⟨g', y⟩ else 0) = _
      by_cases hg : g = g'
      · subst hg
        by_cases hi : i = i'
        · subst hi
          rw [if_pos rfl, Matrix.blockDiagonal'_apply_eq, basisMatrix,
            Matrix.blockDiagonal'_apply_eq]
        · rw [if_neg hi, Matrix.blockDiagonal'_apply_ne _ _ _ fun e => hi
            (congrArg (fun K : {K : s × ι // Q K.1.1} => K.1.2) e)]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ fun e => hg
          (congrArg (fun K : {K : s × ι // Q K.1.1} => K.1.1) e), basisMatrix,
          Matrix.blockDiagonal'_apply_ne _ _ _ hg, ite_self]
  rw [parityBerezinian, hblock Even, hblock Odd, berezinian_eq_prod a w hs, Finset.abs_prod,
    ← Finset.prod_div_distrib, Fintype.prod_prod_type, ← Finset.prod_pow, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun g _ => ?_
  refine (Finset.prod_eq_pow_card (b := |(a g.1).det (w g.1) ^ ((g.1.negOnePow : ℤˣ) : ℤ)|)
    fun y _ => ?_).trans (by rw [Finset.card_univ])
  rcases Int.even_or_odd g.1 with h | h
  · simp [h, Int.not_odd_iff_even.2 h, Int.negOnePow_even _ h]
  · simp [h, Int.not_even_iff_odd.2 h, Int.negOnePow_odd _ h, abs_inv]

variable {T : Type} [Fintype T] [DecidableEq T] {d : T → ℤ} (τ η : T ≃ BasisIndex V s × ι)
  {δ ε : T → ℝ}

include hs in
/-- **Rows and columns named inside each parity and signed.** -/
theorem parityBerezinian_eq_berezinian_pow (hτ : ∀ t, Even (d t) ↔ Even ((τ t).1.1 : ℤ))
    (hη : ∀ t, Even (d t) ↔ Even ((η t).1.1 : ℤ)) (hδ : ∀ t, |δ t| = 1) (hε : ∀ t, |ε t| = 1)
    {R : Matrix T T ℝ}
    (hR : ∀ t t', R t t' =
      δ t * ε t' * Matrix.blockDiagonal (fun _ : ι => basisMatrix a w s) (τ t) (η t')) :
    parityBerezinian d R = |berezinian a w| ^ Fintype.card ι := by
  set G := Matrix.blockDiagonal fun _ : ι => basisMatrix a w s with hG
  have hGdeg : ∀ x y, G x y ≠ 0 → x.1.1 = y.1.1 := fun x y h => by
    by_contra hne
    refine h ?_
    rw [hG, Matrix.blockDiagonal_apply, basisMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hne,
      ite_self]
  have hdiag : ∀ u : T → ℝ, (∀ t, |u t| = 1) → parityBerezinian d (Matrix.diagonal u) = 1 :=
    fun u hu => by
      rw [parityBerezinian, Matrix.submatrix_diagonal _ _ Subtype.val_injective,
        Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal,
        Matrix.det_diagonal, Finset.abs_prod, Finset.abs_prod]
      simp [hu]
  have hprod : R = Matrix.diagonal δ * G.submatrix τ η * Matrix.diagonal ε := by
    ext t t'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, hR]
    ring
  have hkeep : ∀ t t', (Matrix.diagonal δ * G.submatrix τ η) t t' ≠ 0 →
      (Even (d t) ↔ Even (d t')) := fun t t' h => by
    rw [Matrix.diagonal_mul, Matrix.submatrix_apply] at h
    rw [hτ, hη, hGdeg _ _ (right_ne_zero_of_mul h)]
  rw [hprod, parityBerezinian_mul hkeep, parityBerezinian_mul (fun t t' h => by
      rw [show t = t' from by_contra fun hne => h (Matrix.diagonal_apply_ne _ hne)]),
    hdiag δ hδ, hdiag ε hε, one_mul, mul_one,
    show G.submatrix τ η = (G.submatrix τ τ).submatrix id (η.trans τ.symm) from
      Matrix.ext fun t t' => by simp,
    parityBerezinian_permute_columns _ _ _ fun t => by
      rw [hτ ((η.trans τ.symm) t), Equiv.trans_apply, Equiv.apply_symm_apply, ← hη],
    parityBerezinian_congr (d' := (fun x : BasisIndex V s × ι => (x.1.1.1 : ℤ)) ∘ τ) hτ,
    parityBerezinian_rename τ, hG, parityBerezinian_basisMatrix a w hs]

end QuantisationTheory.BVBFV.GluedState

end
