import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.KLRStrandClasses
import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory

/-!
# Classes of projectives over KLR algebras in the graded quiver Hecke category

The projectives over the KLR algebras map to the idempotent completion of the graded quiver Hecke
category, over any commutative ring. The class of the projective of a sequence of divided powers
goes to the product of the classes of the divided powers, so a relation among the former holds
among the latter.

## Main definitions

* `Canon.gradedQuiverHeckeDividedClass P i r`: the class of a divided power.
* `Canon.KLR.toGradedQuiverHeckeK0 P`: the map of Grothendieck groups.

## Main statements

* `Canon.KLR.toGradedQuiverHeckeK0_of_seqModule`
* `Canon.KLR.sum_dividedWordClass_eq_zero`: relations among the former hold among the latter.
* `Canon.exists_gradedQuiverHecke_algHom`: if combinations of words of divided powers that vanish
  in `_A f` vanish in `K₀(R)`, the assignment of classes is an algebra map from `_A f`.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

open TwoPresentation

/-- The class of the divided power `E i ^ (r)` in the ring of classes of the graded category. -/
def gradedQuiverHeckeDividedClass (i : I) (r : ℕ) :
    (gradedQuiverHeckeCategory P).MonoidalK0Ring :=
  K0.of (gradedQuiverHeckeDividedPower P i r)

namespace QuiverHecke

open Generator

/-- The strands of the graded quiver Hecke category. -/
def klrStrands : (gradedQuiverHeckeCategory P).KLRStrands P where
  letter := id
  dot := dot
  cross := cross
  source_dot _ := rfl
  target_dot _ := rfl
  source_cross _ _ := rfl
  target_cross _ _ := rfl
  degree_dot _ _ := rfl
  degree_cross _ _ _ := rfl
  nilHeckeLeft x i := Congr.of_relation_sub (Relation.nilHeckeLeft x i)
  nilHeckeRight x i := Congr.of_relation_sub (Relation.nilHeckeRight x i)
  dotSlideLeft x _ _ h := Congr.of_relation_sub (Relation.dotSlideLeft x h)
  dotSlideRight x _ _ h := Congr.of_relation_sub (Relation.dotSlideRight x h)
  crossSquare x i j := Congr.of_relation_sub (Relation.crossSquare x i j)
  braid x i j l h := Congr.of_relation_sub (Relation.braid x i j l h)
  braidDifference x _ _ h := Congr.of_relation_sub (Relation.braidDifference x h)

end QuiverHecke

namespace KLR

open scoped Classical

lemma smul_monoidalK0Ring {S : TwoPresentation k I PUnit.{1} ℤ} (t : LaurentPolynomial ℤ)
    (x : TwoPresentation.K0 S PUnit.unit PUnit.unit) :
    t • (show S.MonoidalK0Ring from x) = (show S.MonoidalK0Ring from t • x) :=
  congrArg (· • x) (TwoPresentation.K0.laurentIso.symm_apply_apply t)

/-- The classes of projectives over the KLR algebras, among the classes of the graded quiver
Hecke category. -/
def toGradedQuiverHeckeK0 : K0 P →ₗ[LaurentPolynomial ℤ]
    TwoPresentation.K0 (gradedQuiverHeckeCategory P) PUnit.unit PUnit.unit :=
  DirectSum.toModule _ _ _ fun ν =>
    projectiveClass (S := gradedQuiverHeckeCategory P) (mu := PUnit.unit)
      (fun _ => Subsingleton.elim _ _)
      ((QuiverHecke.klrStrands P).toPathRing PUnit.unit ν)
      ((QuiverHecke.klrStrands P).toPathRing_mem_homogeneous PUnit.unit)

/-- The product of the classes of the divided powers of a word. -/
abbrev dividedWordClass (w : List (I × ℕ)) : (gradedQuiverHeckeCategory P).MonoidalK0Ring :=
  (w.map fun p => gradedQuiverHeckeDividedClass P p.1 p.2).prod

lemma of_seqSummand_eq_dividedWordClass : ∀ (w : List (I × ℕ))
    (h : PUnit.unit + (gradedQuiverHeckeCategory P).quiver.pathWeight
      ((QuiverHecke.klrStrands P).seqPath w) = PUnit.unit),
    (TwoPresentation.K0.of ((QuiverHecke.klrStrands P).seqSummand w h (-seqShift D w)) :
      (gradedQuiverHeckeCategory P).MonoidalK0Ring) = dividedWordClass P w
  | [], _ => by
    refine Eq.trans ?_ (ofPath_eq_pathSummand (S := gradedQuiverHeckeCategory P)
      (lam := PUnit.unit) (mu := PUnit.unit) [] (Subsingleton.elim _ _)).symm
    exact of_pathSummand_homMk (M := ⟨[], Subsingleton.elim _ _, -seqShift D []⟩)
      (N := ⟨[], Subsingleton.elim _ _, 0⟩) (ShiftedPath.ext' rfl (neg_zero (G := ℤ)))
  | (i, m) :: w, h => by
    rw [dividedWordClass, List.map_cons, List.prod_cons]
    rw [← dividedWordClass, ← of_seqSummand_eq_dividedWordClass w (Subsingleton.elim _ _)]
    refine ((QuiverHecke.klrStrands P).of_seqSummand_cons (mu := PUnit.unit) (i, m) w
      (a := -((D.d i : ℤ) * m.choose 2)) (b := -seqShift D w) (by simp [seqShift]; ring)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) h).trans ?_
    refine congrArg (fun z => TwoPresentation.K0.mul (S := gradedQuiverHeckeCategory P)
      PUnit.unit PUnit.unit
      PUnit.unit z _) ?_
    exact ((QuiverHecke.klrStrands P).of_seqSummand_singleton i m
      (b := (D.d i : ℤ) * m.choose 2) (by rw [nsmul_eq_mul, D.dot_self]; ring)
      _ (Subsingleton.elim _ _) (by
        rw [sub_self]
        exact (QuiverHecke.isNilHeckeStrand P.Q_self i).staircaseLongest_mem (fun _ => rfl)
          (fun _ => rfl) PUnit.unit m)).trans rfl

/-- The projective of a sequence of divided powers goes to the product of their classes. -/
theorem toGradedQuiverHeckeK0_of_seqModule (w : List (I × ℕ)) :
    (toGradedQuiverHeckeK0 P (K0.of P (seqModule P w)) :
      (gradedQuiverHeckeCategory P).MonoidalK0Ring) = dividedWordClass P w := by
  rw [K0.of, toGradedQuiverHeckeK0, DirectSum.toModule_lof]
  exact ((QuiverHecke.klrStrands P).projectiveClass_seqModule w _ (Subsingleton.elim _ _)).trans
    (of_seqSummand_eq_dividedWordClass P w _)

/-- A relation among the classes of the projectives of sequences of divided powers holds among
the products of the classes of divided powers. -/
theorem sum_dividedWordClass_eq_zero {c : List (I × ℕ) →₀ LaurentPolynomial ℤ}
    (hc : wordsToK0 P c = 0) :
    Finsupp.linearCombination (LaurentPolynomial ℤ) (dividedWordClass P) c = 0 := by
  have h : ∀ c : List (I × ℕ) →₀ LaurentPolynomial ℤ,
      Finsupp.linearCombination (LaurentPolynomial ℤ) (dividedWordClass P) c =
        (toGradedQuiverHeckeK0 P (wordsToK0 P c) :
          (gradedQuiverHeckeCategory P).MonoidalK0Ring) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]; rfl
    | single w t =>
      simp only [wordsToK0, Finsupp.linearCombination_single, map_smul]
      rw [← toGradedQuiverHeckeK0_of_seqModule]
      exact smul_monoidalK0Ring t _
  rw [h c, hc, map_zero]
  rfl

end KLR

open KLR NegativeHalf in
/-- If the combinations of words of divided powers that vanish in `_A f` vanish in `K₀(R)`, the
classes of divided powers define an algebra map on `_A f`. -/
theorem exists_gradedQuiverHecke_algHom
    (h : ∀ c : List (I × ℕ) →₀ LaurentPolynomial ℤ, wordsToForm D c = 0 → wordsToK0 P c = 0) :
    ∃ φ : integralForm D →ₐ[LaurentPolynomial ℤ]
        (gradedQuiverHeckeCategory P).MonoidalK0Ring,
      ∀ w : List (I × ℕ), φ ⟨dividedWord D w, dividedWord_mem w⟩ = dividedWordClass P w := by
  let ψ : (List (I × ℕ) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ]
      TwoPresentation.K0 (gradedQuiverHeckeCategory P) PUnit.unit PUnit.unit :=
    toGradedQuiverHeckeK0 P ∘ₗ wordsToK0 P
  have hker : LinearMap.ker (wordsToForm D) ≤ LinearMap.ker ψ := fun c hc => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h c hc, map_zero]
  let φ₁ := (LinearMap.ker (wordsToForm D)).liftQ ψ hker ∘ₗ
    ((wordsToForm D).quotKerEquivOfSurjective wordsToForm_surjective).symm.toLinearMap
  let φ₀ : integralForm D →ₗ[LaurentPolynomial ℤ] (gradedQuiverHeckeCategory P).MonoidalK0Ring :=
    { toFun := fun x => φ₁ x
      map_add' := φ₁.map_add
      map_smul' := fun t x => (φ₁.map_smul t x).trans (smul_monoidalK0Ring t _).symm }
  have hw : ∀ w, φ₀ ⟨dividedWord D w, dividedWord_mem w⟩ = dividedWordClass P w := fun w => by
    have e : (⟨dividedWord D w, dividedWord_mem w⟩ : integralForm D) =
        wordsToForm D (Finsupp.single w 1) := by simp [wordsToForm]
    have e' : ((wordsToForm D).quotKerEquivOfSurjective wordsToForm_surjective).symm
        (wordsToForm D (Finsupp.single w 1)) = Submodule.Quotient.mk (Finsupp.single w 1) := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [e, ← toGradedQuiverHeckeK0_of_seqModule]
    show (LinearMap.ker (wordsToForm D)).liftQ ψ hker
      (((wordsToForm D).quotKerEquivOfSurjective wordsToForm_surjective).symm _) = _
    rw [e', Submodule.liftQ_apply]
    simp [ψ, wordsToK0]
  have hone : φ₀ 1 = 1 := by
    have e : (1 : integralForm D) =
        ⟨dividedWord D [], dividedWord_mem []⟩ := Subtype.ext (by simp [dividedWord])
    rw [e, hw]
    exact List.prod_nil
  refine ⟨AlgHom.ofLinearMap φ₀ hone fun x y => ?_, hw⟩
  obtain ⟨c, rfl⟩ := wordsToForm_surjective x
  obtain ⟨c', rfl⟩ := wordsToForm_surjective y
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | single w t =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | single w' t' =>
      simp only [wordsToForm, Finsupp.linearCombination_single, smul_mul_smul_comm, map_smul]
      rw [hw, hw, ← List.prod_append, ← List.map_append, ← dividedWordClass, ← hw]
      exact congrArg (fun z => (t * t') • φ₀ z) (Subtype.ext (by simp [dividedWord]))

end Canon

end
