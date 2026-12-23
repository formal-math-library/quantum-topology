/-
The based graded complexes over the field with two elements of an oriented code.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.RankTwoHomology
import Canon.Lemmas.Khovanov.RankTwoSpecialisation
import Canon.Lemmas.StatementNotions.KhovanovCharTwo
import Canon.Lemmas.StatementNotions.Mutation.BasedField
import Mathlib.Algebra.Field.ZMod

/-!
# Khovanov homology over the field with two elements determines the complex

Over `𝔽₂` the Khovanov complex of an oriented code is a based graded complex, so the dimensions of
its homology determine it up to homotopy.  The Lee complex over `𝔽₂` is isomorphic to the
Khovanov complex without its quantum degree, by the gauge of
`MutationInvariance.rankTwoMatrix_mul_rootGauge`, so these dimensions determine Lee homology.

## Main results

* `KhovanovB.isHomotopyEquivalent_of_finrank_homology_eq`: equal dimensions give homotopy
  equivalent based complexes.
* `KhovanovB.nonempty_leeHomologyIso_of_finrank_homology_eq`: equal dimensions give isomorphic
  Lee homologies.
-/

open Diagram GradedModule GradedMatrix

namespace KhovanovB

/-- The place and the quantum degree of an enhanced state of an oriented code in its Khovanov
complex. -/
def codeGrading (D : PD) (o : D.Orientation) (x : EnhancedState D) : ℤ × ℤ :=
  (x.height - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
    x.qDegree + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)

/-- The matrix of the Khovanov differential over the field with two elements. -/
def codeMatrix (D : PD) : Matrix (EnhancedState D) (EnhancedState D) (ZMod 2) :=
  Matrix.of fun x y => (incidence D x y : ZMod 2)

variable {D D' : PD}

/-- The matrix of the code squares to zero. -/
theorem codeMatrix_mul_self (D : PD) : codeMatrix D * codeMatrix D = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [codeMatrix, Matrix.of_apply, ← Int.cast_mul, ← Int.cast_sum,
    incidence_comp_self D.isPlanar x z, Int.cast_zero]

/-- The matrix of the code raises the place by one and keeps the quantum degree. -/
theorem isHomogeneous_codeMatrix (o : D.Orientation) :
    IsHomogeneous (trivialGrading (ZMod 2)) (codeGrading D o) (codeGrading D o) 1 (codeMatrix D) :=
  isHomogeneous_trivialGrading_iff.2 fun x y hne => by
    obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar fun h0 =>
      hne (show ((incidence D x y : ℤ) : ZMod 2) = 0 by rw [h0, Int.cast_zero])
    simp only [codeGrading, h1, h2]
    exact Prod.ext (by ring) rfl

/-- A based complex without differential equivalent to that of the code counts its homology. -/
theorem finrank_homology_eq_card {G : Type} [Fintype G] [DecidableEq G] {gr : G → ℤ × ℤ}
    (o : D.Orientation) (h : IsHomotopyEquivalent (trivialGrading (ZMod 2)) (codeGrading D o)
      (codeMatrix D) gr 0) (i j : ℤ) :
    Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      Fintype.card {x // gr x = (i, j)} := by
  refine GradedMatrix.finrank_homology_eq_card h i j _ _ (fun f => ?_) fun f => ?_
  all_goals
    refine forall₂_congr fun x _ => ?_
    simp only [codeGrading, Prod.mk.injEq]
    omega

/-- **Equal dimensions of Khovanov homology give homotopy equivalent complexes.** -/
theorem isHomotopyEquivalent_of_finrank_homology_eq (o : D.Orientation) (o' : D'.Orientation)
    (h : ∀ i j, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) :
    IsHomotopyEquivalent (trivialGrading (ZMod 2)) (codeGrading D o) (codeMatrix D)
      (codeGrading D' o') (codeMatrix D') := by
  obtain ⟨s, hs⟩ := exists_isHomotopyEquivalent_zero _ _ (isHomogeneous_codeMatrix o)
    (codeMatrix_mul_self D)
  obtain ⟨s', hs'⟩ := exists_isHomotopyEquivalent_zero _ _ (isHomogeneous_codeMatrix o')
    (codeMatrix_mul_self D')
  refine hs.trans ((IsHomotopyEquivalent.of_card_eq fun p => ?_).trans hs'.symm)
  rw [← finrank_homology_eq_card o hs p.1 p.2, ← finrank_homology_eq_card o' hs' p.1 p.2, h]

/-- At `h = t = 0` over the field with two elements every sign assignment gives Khovanov's
matrix. -/
theorem rankTwoIncidence_zmod_two {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    Matrix.of (rankTwoIncidence (0 : ZMod 2) 0 D σ hσ) = codeMatrix D := by
  ext x y
  refine Eq.trans ?_ (RankTwo.edgeSum_eq_intCast mulCoeff comulCoeff
    (rankTwoMulCoeff (0 : ZMod 2) 0) (rankTwoComulCoeff (0 : ZMod 2) 0)
    (fun u v w => (RankTwo.table_zero_zero u v w).1)
    (fun u v w => (RankTwo.table_zero_zero u v w).2)
    (rankTwoEdgeCoeff 0 0 D) (fun _ _ _ => rfl) x y)
  rw [Matrix.of_apply, rankTwoIncidence]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rcases hσ.1 x.state c with h | h <;>
    rcases neg_one_pow_eq_or ℤ (Finset.univ.filter fun k => k < c ∧ x.state k = true).card with
      h' | h' <;>
    simp [h, edgeSign, h', ZMod.neg_eq_self_mod_two]

/-- Without its quantum degree the complex of `X² = 1` over the field with two elements is
homotopy equivalent to Khovanov's. -/
theorem isHomotopyEquivalent_lee (o : D.Orientation) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    IsHomotopyEquivalent (trivialGrading (ZMod 2)) (fun x => ((codeGrading D o x).1, 0))
      (Matrix.of (rankTwoIncidence (0 : ZMod 2) 1 D σ hσ)) (fun x => ((codeGrading D o x).1, 0))
      (codeMatrix D) := by
  classical
  let E := MutationInvariance.rootGauge (1 : ZMod 2) D
  let gr : EnhancedState D → ℤ × ℤ := fun x => ((codeGrading D o x).1, 0)
  have hE : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 0 E :=
    isHomogeneous_trivialGrading_iff.2 fun x y hne => by
      have hs : x.state = y.state := by
        by_contra hs
        exact hne (congrArg QuadraticAlgebra.re (RankTwo.shiftTransfer_eq_zero _ hs))
      simp [gr, codeGrading, EnhancedState.height, hs]
  obtain ⟨k, hk⟩ : IsNilpotent (1 - E) :=
    MutationInvariance.isNilpotent_of_lowers MutationInvariance.numX fun x y hne => by
      by_cases hxy : x = y
      · subst hxy
        simp [E, MutationInvariance.rootGauge, MutationInvariance.shiftTransfer_self,
          QuadraticAlgebra.re_one] at hne
      · refine MutationInvariance.numX_lt_of_shiftTransfer_ne_zero
          (MutationInvariance.root (1 : ZMod 2)) (fun h0 => ?_) hxy
        simp [E, MutationInvariance.rootGauge, Matrix.one_apply_ne hxy, h0] at hne
  have hQ : ∀ m, IsHomogeneous (trivialGrading (ZMod 2)) gr gr 0
      (∑ i ∈ Finset.range m, (1 - E) ^ i) := by
    intro m
    induction m with
    | zero => simpa using isHomogeneous_zero
    | succ m ih =>
      rw [geom_sum_succ, sub_eq_add_neg 1 E]
      rw [sub_eq_add_neg 1 E] at ih
      exact ((isHomogeneous_one.add hE.neg).mul ih (add_zero 0)).add isHomogeneous_one
  have hEQ : E * ∑ i ∈ Finset.range k, (1 - E) ^ i = 1 := by
    conv_lhs => arg 1; rw [← sub_sub_cancel 1 E]
    rw [mul_neg_geom_sum, hk, sub_zero]
  have hQE : (∑ i ∈ Finset.range k, (1 - E) ^ i) * E = 1 := by
    conv_lhs => arg 2; rw [← sub_sub_cancel 1 E]
    rw [geom_sum_mul_neg, hk, sub_zero]
  have hME := MutationInvariance.rankTwoMatrix_mul_rootGauge (R := ZMod 2) (by decide) 1 hσ
  rw [rankTwoIncidence_zmod_two hσ] at hME
  refine ⟨E, _, 0, 0, hE, hQ k, isHomogeneous_zero, isHomogeneous_zero, hME, ?_, by simp [hEQ],
    by simp [hQE]⟩
  set Q := ∑ i ∈ Finset.range k, (1 - E) ^ i
  calc codeMatrix D * Q = Q * E * (codeMatrix D * Q) := by rw [hQE, Matrix.one_mul]
    _ = Q * (E * codeMatrix D) * Q := by simp only [Matrix.mul_assoc]
    _ = Q * Matrix.of (rankTwoIncidence (0 : ZMod 2) 1 D σ hσ) := by
        rw [← hME, Matrix.mul_assoc, Matrix.mul_assoc, hEQ, Matrix.mul_one]

/-- A based complex without differential equivalent to the Lee complex gives the dimension of
Lee homology. -/
theorem nonempty_leeHomologyIso_fun {G : Type} [Fintype G] [DecidableEq G] {gr : G → ℤ × ℤ}
    (o : D.Orientation) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (h : IsHomotopyEquivalent (trivialGrading (ZMod 2)) (fun x => ((codeGrading D o x).1, 0))
      (Matrix.of (rankTwoIncidence (0 : ZMod 2) 1 D σ hσ)) gr 0) (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
      ModuleCat.of (ZMod 2) ({x // gr x = (i, 0)} → ZMod 2)) := by
  obtain ⟨hP, hd, ⟨iso⟩⟩ := RankTwo.nonempty_piecesIso (0 : ZMod 2) 1 σ hσ o
  refine ⟨(((HomologicalComplex.homologyMapIso iso i).toLinearEquiv.trans
    (ModuleComplex.ofPiecesHomologyEquiv _ _ hP hd i)).trans
      (LinearEquiv.ofFinrankEq _ _ ?_)).toModuleIso⟩
  rw [Module.finrank_fintype_fun_eq_card]
  refine GradedMatrix.finrank_homology_eq_card h i 0 _ _ (fun f => ?_) fun f => ?_
  all_goals
    rw [RankTwo.mem_span_basisFun_iff]
    refine forall₂_congr fun x _ => ?_
    simp only [codeGrading, Prod.mk.injEq, and_true, Set.mem_ofPred_eq]

/-- **Equal dimensions of Khovanov homology give isomorphic Lee homologies** over the field with
two elements. -/
theorem nonempty_leeHomologyIso_of_finrank_homology_eq (o : D.Orientation) (o' : D'.Orientation)
    (h : ∀ i j, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j))
    {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    {σ' : D'.State → D'.Crossing → ℤ} (hσ' : IsSignAssignment D' σ') (i : ℤ) :
    Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
      (rankTwoComplex (0 : ZMod 2) 1 D' o' σ' hσ').homology i) := by
  obtain ⟨s, hs⟩ := exists_isHomotopyEquivalent_zero _ _ (isHomogeneous_codeMatrix o')
    (codeMatrix_mul_self D')
  have h' := (isHomotopyEquivalent_lee o' hσ').trans hs.forgetDegree
  have h'' := (isHomotopyEquivalent_lee o hσ).trans
    ((isHomotopyEquivalent_of_finrank_homology_eq o o' h).trans hs).forgetDegree
  obtain ⟨e⟩ := nonempty_leeHomologyIso_fun o hσ h'' i
  obtain ⟨e'⟩ := nonempty_leeHomologyIso_fun o' hσ' h' i
  exact ⟨e ≪≫ e'.symm⟩

end KhovanovB
