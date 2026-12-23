/-
The operator of a family of coefficients as a sum over divisions of the list.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Lowering
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.FieldProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor

/-!
# Simple operators as collapsing fields

The operator of a family of coefficients sums over the divisions of a list: the first part
collapses to the product of a coefficient with its fields and the second is left alone.  On
functionals of bounded order finitely many words and powers of `ħ` contribute.

## Main definitions

* `QuantisationTheory.BVBFV.simpleTerm`: the contribution of one word and power of `ħ`.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_eq_splitSum`: the operator as a sum over divisions.
* `QuantisationTheory.BVBFV.exists_finset_simpleTerm`: finitely many words and powers contribute.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Each coefficient of a formal functional with Laurent series as values is formal. -/
theorem coeff_mem_formalFunctionals {f : List W.Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals W (LaurentSeries ℂ)) (m : ℤ) :
    (fun l => (f l).coeff m) ∈ formalFunctionals W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [hf.1 pre post i v v', HahnSeries.coeff_add]
  · simp only [hf.2.1 pre post i c v]
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
      Algebra.smul_def]
  · simp only [hf.2.2 pre post x y, koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul]

end General

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

theorem getD_block_snd (inA : Bool) (x : (compositeSpace n N ι ρ aPart deg).Point) :
    ((CompositeIndex.block? x.1).getD (inA, [])).2 = fieldWord x := by
  rcases x with ⟨r | c, α⟩ <;> rfl

/-- The parameter degree of a composite field on a part. -/
theorem OnPart.degree_eq {inA : Bool} {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) {x : (compositeSpace n N ι ρ aPart deg).Point} (hx : x ∈ S) :
    (compositeSpace n N ι ρ aPart deg).degree x.1 =
      compositeDegree n inA (fieldWord x).length - (fieldDegree x : ℤ) := by
  obtain ⟨I, hI⟩ := hS x hx
  rcases x with ⟨r | ⟨s, J, q⟩, α⟩
  · simp [CompositeIndex.block?] at hI
  · simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq] at hI
    obtain ⟨rfl, -⟩ := hI
    rfl

/-- The sign of moving the parameters of the collapsed fields to the left of a form of degree
`k`. -/
def fieldSign (k : ℕ) (S : List (compositeSpace n N ι ρ aPart deg).Point) : ℤˣ :=
  (formParity ((k, 0) :: S.map fun x =>
    (fieldDegree x, (compositeSpace n N ι ρ aPart deg).degree x.1))).negOnePow

/-- The coefficient of a word, as a form. -/
def coefficientForm (L : OperatorCoefficients n N ι) (inA : Bool) (J : List ι)
    (Is : List (List ι)) (e : ℤ) (b : Bool) : GradedForm n N :=
  ⟨coefficientDegree n ι inA J Is, L inA J Is e b⟩

/-- A multiple of a form. -/
def scaledForm (c : ℝ) (γ : GradedForm n N) : GradedForm n N :=
  ⟨γ.1, c • γ.2⟩

/-- A coefficient of a generator is smooth on its part. -/
theorem coefficientForm_mem {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (inA : Bool) (J : List ι) (Is : List (List ι)) (e : ℤ) (b : Bool) :
    (coefficientForm L inA J Is e b).2 ∈ sideForms n N (bif inA then aPart else aPartᶜ)
      (coefficientForm L inA J Is e b).1 :=
  ((hL inA Is).2 J e b).1

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- The signed value of one coefficient on collapsed fields and other variables, at a power of
`ħ`. -/
def collapsedTerm (inA : Bool) (J : List ι) (γ : GradedForm n N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) : ℂ :=
  ((fieldSign γ.1 S : ℤ) : ℂ) *
    (collapsedValue oN inA J (fieldProduct γ S (γ.1 + (S.map fieldDegree).sum)) F T).coeff m

/-- The contribution of the word `Je.1` and the power `Je.2` to the coefficient of `ħ ^ e`, zero
unless the collapsed variables are fields on the part. -/
def simpleTerm (L : OperatorCoefficients n N ι)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) (e : ℤ) (inA : Bool)
    (Je : List ι × ℤ) (S T : List (compositeSpace n N ι ρ aPart deg).Point) : ℂ :=
  if OnPart inA S then
    collapsedTerm oN inA Je.1 (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 true) F S T
        (e - Je.2) +
      Complex.I *
        collapsedTerm oN inA Je.1 (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 false) F S T
          (e - Je.2)
  else 0

variable {L : OperatorCoefficients n N ι}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- A term of the operator as a term of the division. -/
theorem operatorSign_mul_operatorTerm (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (e : ℤ) (inA : Bool) (A : Finset (Fin l.length)) (Je : List ι × ℤ) (b : Bool) :
    ((operatorSign l inA A Je.1 : ℤ) : ℂ) * operatorTerm oN L F l e inA A Je b =
      ((sortingSign ((((List.finRange l.length).filter fun a => a ∈ A) ++
          (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) : ℤ) : ℂ) *
        collapsedTerm oN inA Je.1 (coefficientForm L inA Je.1
            ((((List.finRange l.length).filter fun a => a ∈ A).map l.get).map fieldWord) Je.2 b)
          F (((List.finRange l.length).filter fun a => a ∈ A).map l.get) (othersThan l A)
          (e - Je.2) := by
  have hW : (((List.finRange l.length).filter fun a => a ∈ A).map l.get).map fieldWord =
      wordsAt inA l A := by
    simp only [wordsAt, List.map_map, Function.comp_def, getD_block_snd]
  have hq : (((List.finRange l.length).filter fun a => a ∈ A).map l.get).map fieldDegree =
      ((List.finRange l.length).filter fun a => a ∈ A).map fun a =>
        (l.get a).1.elim (fun _ => 0) fun c => c.2.2 := by
    rw [List.map_map]
    rfl
  unfold collapsedTerm operatorTerm operatorSign fieldSign
  rw [substitutedValue_eq_collapsedValue, hW, hq, ← mul_assoc]
  simp only [Units.val_mul, Int.cast_mul]
  refine congrArg₂ (· * ·) (congrArg (_ * ·) ?_) rfl
  rw [List.map_map, List.zip_map', List.map_map]
  rfl

/-- **The operator is a sum over the divisions of the list.** -/
theorem seriesOperator_eq_splitSum (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L F l e =
      splitSum (fun S T => ∑ inA : Bool, ∑ᶠ Je, simpleTerm oN L F e inA Je S T) l := by
  rw [seriesOperator_eq_sum_terms, ← splitSum_finset_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [← sum_subsets_eq_splitSum, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  set inside := (List.finRange l.length).filter fun a => a ∈ A
  have hiff : (∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)) ↔
      OnPart inA (inside.map l.get) := by
    simp [OnPart, inside]
  rw [subsetTerm]
  by_cases hA : OnPart inA (inside.map l.get)
  · rw [if_pos (hiff.2 hA), mul_finsum]
    refine finsum_congr fun Je => ?_
    rw [simpleTerm, if_pos hA, mul_add, mul_add, mul_left_comm, mul_left_comm _ Complex.I,
      operatorSign_mul_operatorTerm, operatorSign_mul_operatorTerm]
    rfl
  · rw [if_neg fun h => hA (hiff.1 h)]
    erw [finsum_eq_zero_of_forall_eq_zero fun Je => if_neg hA, mul_zero]

omit [T2Space N] [CompactSpace N] in
/-- The weight of a field in front. -/
theorem listWeight_cons_field (inA : Bool) (J : {J : List ι // J ≠ []}) (q : ℕ)
    (α : (compositeSpace n N ι ρ aPart deg).space (Sum.inr (inA, J, q)))
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    listWeight (⟨Sum.inr (inA, J, q), α⟩ :: T) = J.1.length + listWeight T := by
  simp [listWeight]

/-- Where a coefficient vanishes its term vanishes. -/
theorem collapsedTerm_zero
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) (k : ℕ) (S T : List (compositeSpace n N ι ρ aPart deg).Point)
    (m : ℤ) : collapsedTerm oN inA J ⟨k, 0⟩ F S T m = 0 := by
  rw [collapsedTerm, fieldProduct_zero, collapsedValue_zero hF]
  simp

/-- A term reads orders below the bound only at high powers. -/
theorem collapsedTerm_eq_zero_of_lt {c : ℤ} (hc : VanishesBelow F c) (inA : Bool) (J : List ι)
    (γ : GradedForm n N) (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ)
    (h : 2 * m + J.length + listWeight T < c) : collapsedTerm oN inA J γ F S T m = 0 := by
  refine mul_eq_zero_of_right _ ?_
  unfold collapsedValue
  split_ifs with hJ hσ
  · exact hc _ m (by erw [listWeight_cons_field]; show 2 * m + ((J.length : ℤ) + _) < c; omega)
  · rfl
  · rw [HahnSeries.coeff_smul, hc T m (by simp [not_not.1 hJ] at h; omega), smul_zero]

/-- **Finitely many words and powers contribute**, uniformly in the fields and in the other
variables up to a weight. -/
theorem exists_finset_collapsedTerm (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (inA : Bool) (Is : List (List ι)) (e w : ℤ) :
    ∃ s : Finset (List ι × ℤ), ∀ S T : List (compositeSpace n N ι ρ aPart deg).Point,
      listWeight T ≤ w → ∀ Je ∉ s, ∀ b, collapsedTerm oN inA Je.1
        (coefficientForm L inA Je.1 Is Je.2 b) F S T (e - Je.2) = 0 := by
  set σ : ℤ := (((Is.map List.length).sum : ℕ) : ℤ) with hσ
  refine ⟨(hL inA Is).1.toFinset.biUnion fun J =>
    (Finset.Icc ((-(σ - (J.length : ℕ))) / 2) ((2 * e + w + (J.length : ℕ) - c) / 2)).image
      fun x => (J, x), fun S T hT Je hJe b => ?_⟩
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
    Finset.mem_Icc, not_exists, not_and] at hJe
  by_cases hz : L inA Je.1 Is Je.2 b = 0
  · rw [coefficientForm, hz]
    exact collapsedTerm_zero oN hF _ _ _ _ _ _
  · have hpos := (((hL inA Is).2 Je.1 Je.2 b).2 hz).2.1
    refine collapsedTerm_eq_zero_of_lt oN hc _ _ _ _ _ _ (not_le.1 fun hle => ?_)
    exact hJe Je.1 ⟨_, _, hz⟩ Je.2 ⟨by omega, by omega⟩ rfl

/-- The same for the terms of the operator. -/
theorem exists_finset_simpleTerm (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (inA : Bool) (Is : List (List ι)) (e w : ℤ) :
    ∃ s : Finset (List ι × ℤ), ∀ S T : List (compositeSpace n N ι ρ aPart deg).Point,
      S.map fieldWord = Is → listWeight T ≤ w →
        ∀ Je ∉ s, simpleTerm oN L F e inA Je S T = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_collapsedTerm oN hL hF hc inA Is e w
  refine ⟨s, fun S T hS hT Je hJe => ?_⟩
  rw [simpleTerm, hS, hs S T hT Je hJe, hs S T hT Je hJe, mul_zero, add_zero, ite_self]

section Scaling

variable {inA : Bool} {J : List ι} {γ : GradedForm n N} {m : ℤ}
  (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
include hF

/-- The terms are homogeneous in the coefficient. -/
theorem collapsedTerm_scaled (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    (c : ℝ) (S T : List (compositeSpace n N ι ρ aPart deg).Point) :
    collapsedTerm oN inA J (scaledForm c γ) F S T m = c * collapsedTerm oN inA J γ F S T m := by
  simp only [collapsedTerm, scaledForm, fieldProduct_smul,
    collapsedValue_smul hF inA J (fieldProduct_mem_sideForms hγ S _), HahnSeries.coeff_smul,
    smul_eq_mul]
  ring

end Scaling

end QuantisationTheory.BVBFV
