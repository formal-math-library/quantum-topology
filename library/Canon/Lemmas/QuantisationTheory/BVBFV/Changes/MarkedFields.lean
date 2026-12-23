/-
The form of a face with a mark as a product of the fields with a universal form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.CollapsedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel

/-!
# The fields come out of a face with a mark

With the sign of a collapse of degree zero, the form of a face with a mark on given fields is the
form on constant fields times the fields, with the sign of moving the parameters to the left of
the product.  This is the shape of a simple operator.

## Main results

* `QuantisationTheory.BVBFV.dataSign_subgraphFactorSlots`: the sign of the parameters of a face.
* `QuantisationTheory.BVBFV.markedFaceForm_joinsRelabel`: **the marked form is a product.**
-/

open Set Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {l l' : List (G.variables ι).Point} {inA : Bool}

/-- The data at the places of the internal factors give the sign of the fields. -/
theorem dataSign_subgraphFactorSlots (Q : HalfEdge V G τ l → Option (HalfEdge V G τ l)) :
    dataSign 0 ((subgraphFactorSlots Q).map subgraphData) =
      (((∑ v, V.coeffDegree (τ v) : ℕ) : ℤ) * ((fieldData G l).map Prod.snd).sum +
        fieldExponent (fieldData G l)).negOnePow := by
  let L : List (ℕ × (ℤ × ℕ)) := (List.finRange (boundaryCount G l)).map fun b =>
    (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1,
      ((G.variables ι).degree (l.get ((boundaryPositions G l).get b)).1,
        ((boundaryPositions G l).get b).1))
  let C : List (ℤ × Option (ℤ × ℕ)) :=
    (List.finRange (k' + 1)).map fun v => ((V.coeffDegree (τ v) : ℤ), none)
  let E : List (ℤ × Option (ℤ × ℕ)) :=
    ((insertionList V G τ l).filter (isInternalHead Q)).map fun _ => ((n : ℤ), none)
  have hdata : (subgraphFactorSlots Q).map subgraphData =
      C ++ (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ E) := by
    simp only [subgraphFactorSlots, C, L, E, List.map_append, List.map_map, List.append_assoc]
    refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ rfl)
    erw [List.map_map]
    exact List.map_congr_left fun b _ => rfl
  have hsorted : L.Pairwise fun a b => a.2.2 ≤ b.2.2 := by
    refine List.Pairwise.map _ (fun a b hab => ?_) (List.pairwise_lt_finRange _)
    exact (List.pairwise_iff_get.1
      ((List.pairwise_lt_finRange l.length).filter _) a b hab).le
  obtain ⟨h1, h2⟩ := dataSign_fields hsorted E fun d hd => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hd
    rfl
  rw [hdata]
  refine (dataSign_none_append C _ fun d hd => ?_).1.trans ?_
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd
    rfl
  · rw [h1, h2, ← Int.negOnePow_add]
    simp only [C, L, fieldData, degreeTotal, Fin.sum_univ_def, Nat.cast_list_sum]
    erw [List.map_map, List.map_map, List.map_map, List.map_map, List.map_map, List.map_map]
    rfl

/-- The parameters of composite fields on a part. -/
theorem parameterTotal_eq_fieldData (hl : IsOnPart G inA l) :
    ListSplit.parameterTotal l = ((fieldData G l).map Prod.snd).sum := by
  simp only [ListSplit.parameterTotal, degreeTotal, fieldData, List.map_map]
  rw [← boundaryPositions_of_isOnPart hl]
  conv_lhs => rw [← List.map_get_finRange (boundaryPositions G l), List.map_map]
  erw [List.map_map]
  rfl

/-- The degrees before a mark are those of the coefficients and the fields, and `n` for each
earlier edge. -/
theorem headDegreeSum_eq (Q : HalfEdge V G τ l → Option (HalfEdge V G τ l))
    (h : HalfEdge V G τ l) :
    headDegreeSum Q h = ((∑ v, V.coeffDegree (τ v) : ℕ) : ℤ) +
      ((((fieldData G l).map Prod.fst).sum : ℕ) : ℤ) +
      (n : ℤ) * ((((insertionList V G τ l).filter (isInternalHead Q)).takeWhile
        fun g => g ≠ h).length : ℤ) := by
  classical
  rw [headDegreeSum, subgraphFactorSlots, List.takeWhile_append_of_pos fun z hz => by
    rcases List.mem_append.1 hz with hz | hz <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz <;> simp,
    List.takeWhile_map]
  simp only [List.map_append, List.map_map, List.sum_append]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Fin.sum_univ_def, Nat.cast_list_sum, List.map_map]
    rfl
  · rw [fieldData, Nat.cast_list_sum, List.map_map]
    erw [List.map_map]
    rfl
  · rw [show ((fun z => (subgraphData z).1) ∘ Sum.inr : HalfEdge V G τ l → ℤ) =
      fun _ => (n : ℤ) from rfl]
    simp [Function.comp_def, mul_comm]

variable {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  {Pj : HalfEdge V G τ l → Option (HalfEdge V G τ l)}

/-- The internal heads correspond. -/
theorem isInternalHead_joinsRelabel (h : HalfEdge V G τ l) :
    isInternalHead (joinsRelabel V hf hblock τ Pj) (relabel V hf hblock τ h) =
      isInternalHead Pj h := by
  simp [isInternalHead, joinsRelabel_apply, field_relabel hf hblock h]

open Classical in
/-- The edges before corresponding marks correspond. -/
theorem takeWhile_heads_joinsRelabel (h : HalfEdge V G τ l) :
    (((insertionList V G τ l').filter (isInternalHead (joinsRelabel V hf hblock τ Pj))).takeWhile
        fun g => g ≠ relabel V hf hblock τ h).length =
      (((insertionList V G τ l).filter (isInternalHead Pj)).takeWhile fun g => g ≠ h).length := by
  rw [insertionList_relabel hf hblock, List.filter_map, List.takeWhile_map, List.length_map]
  simp only [Function.comp_def, isInternalHead_joinsRelabel, ne_eq,
    (relabel V hf hblock τ).injective.eq_iff]

/-- The signs of corresponding collapses with a mark differ by the parameters. -/
theorem markCollapseSign_joinsRelabel :
    markCollapseSign (joinsRelabel V hf hblock τ Pj) =
      markCollapseSign Pj *
        (ListSplit.parameterTotal l' - ListSplit.parameterTotal l).negOnePow := by
  have hext : externalTotal (joinsRelabel V hf hblock τ Pj) = externalTotal Pj := by
    simp only [externalTotal, externalInsertions_joinsRelabel hf hblock, List.map_map]
    exact congrArg List.sum
      (List.map_congr_left fun g _ => congrArg _ (field_relabel hf hblock g))
  rw [markCollapseSign, markCollapseSign, hext, boundaryCount_relabel hf, ← Int.negOnePow_add]
  congr 1
  ring

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hl : ∀ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hl' : ∀ x ∈ l', ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hone : ∀ b : Fin (boundaryCount G l), ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ),
    boundaryForm (G := G) ((boundaryPositions G l).get b) y =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1⟩)
  (hPj : IsCollapsedGraph V G τ l inA Pj)
  {lam : P.PairForm q} (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)

include hincl heta hl hl' hone hPj hlam hq

/-- **The marked form is a product**: with the sign of the collapse, the form on given fields is
that on fields equal to one times the fields, with the sign of the parameters. -/
theorem markedFaceForm_joinsRelabel {h h₂ : HalfEdge V G τ l} (hh : isInternalHead Pj h = true)
    (hg : Pj h = some h₂) (oN : Manifold.Orientation (𝓡 n) P.N) (y : P.N) :
    signValue (markCollapseSign (joinsRelabel V hf hblock τ Pj)) •
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (boundaryFaceDegree V G l' τ (joinsRelabel V hf hblock τ Pj) - 1)]→L[ℝ] ℝ from
        markedFaceForm lam (joinsRelabel V hf hblock τ Pj) (relabel V hf hblock τ h) oN inA y) =
      signValue (fieldExponent (fieldData G l') + ((boundaryFaceDegree V G l τ Pj - 1 : ℕ) : ℤ) *
          ((fieldData G l').map Prod.snd).sum).negOnePow •
        wedgeForm (boundaryFaceDegree V G l' τ (joinsRelabel V hf hblock τ Pj) - 1)
          (⟨boundaryFaceDegree V G l τ Pj - 1,
              signValue (markCollapseSign Pj * (((boundaryFaceDegree V G l τ Pj - 1 : ℕ) : ℤ) *
                ((fieldData G l).map Prod.snd).sum).negOnePow) •
                (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G l τ Pj - 1)]→L[ℝ] ℝ
                  from markedFaceForm lam Pj h oN inA y)⟩ ::
            (List.finRange (boundaryCount G l')).map fun b =>
              boundaryForm (G := G) ((boundaryPositions G l').get b) y) := by
  classical
  set Pj' := joinsRelabel V hf hblock τ Pj
  set h' := relabel V hf hblock τ h
  set B := (List.finRange (boundaryCount G l')).map fun b =>
    boundaryForm (G := G) ((boundaryPositions G l').get b) y
  have hg' : Pj' h' = some (relabel V hf hblock τ h₂) := by
    simp [Pj', h', joinsRelabel_apply, hg]
  have hh' : isInternalHead Pj' h' = true := by rw [isInternalHead_joinsRelabel, hh]
  have hj' : IsCollapsedGraph V G τ l' inA Pj' :=
    (isCollapsedGraph_joinsRelabel hf hblock Pj inA).2 hPj
  have hη' : ∀ g, markForms lam h' (relabel V hf hblock τ g) = markForms lam h g := fun g => by
    rcases eq_or_ne g h with rfl | hne
    · simp [markForms, h']
    · simp [markForms, h', update_of_ne hne,
        update_of_ne ((relabel V hf hblock τ).injective.ne hne)]
  by_cases hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)
  swap
  · have h0 : ∀ {S : List (G.variables ι).Point} (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S))
        (g : HalfEdge V G τ S) (r : ℕ), variedFaceForm (markForms lam g) Q oN inA r y = 0 :=
      fun Q g r => if_neg hy
    simp only [markedFaceForm, Pi.smul_apply, h0, smul_zero]
    refine ContinuousAlternatingMap.ext fun v => (mul_zero _).trans (mul_eq_zero_of_right _ ?_).symm
    refine (wedgeForm_apply _ v).trans (_root_.BVBFV.wedgeValue_eq_zero_of_mem
      (q := boundaryFaceDegree V G l τ Pj - 1) (List.mem_cons.2 (Or.inl ?_)) v)
    exact congrArg (Sigma.mk _) (smul_zero _).symm
  have hQ₁ : ((fieldData G l).map Prod.fst).sum = 0 := List.sum_eq_zero fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact fieldData_fst_eq_zero hone hy p hp
  have hc : boundaryCount G l' = boundaryCount G l := boundaryCount_relabel hf
  have hd : boundaryFaceDegree V G l τ Pj =
      (∑ v, V.coeffDegree (τ v)) + internalEdgeCount V G τ l Pj * n -
        (k' * (n + 1) + boundaryCount G l * n) := by
    rw [boundaryFaceDegree, internalDegree_eq_add, hQ₁, Nat.zero_add]
  have hd' : boundaryFaceDegree V G l' τ Pj' = ((fieldData G l').map Prod.fst).sum +
      ((∑ v, V.coeffDegree (τ v)) + internalEdgeCount V G τ l Pj * n) -
        (k' * (n + 1) + boundaryCount G l * n) := by
    rw [boundaryFaceDegree, internalDegree_eq_add, internalEdgeCount_joinsRelabel, hc]
  by_cases hR : k' * (n + 1) + boundaryCount G l * n + 1 ≤
      (∑ v, V.coeffDegree (τ v)) + internalEdgeCount V G τ l Pj * n
  swap
  · -- too few vectors of the fibre: both forms vanish
    have h1 : variedFaceForm (markForms lam h) Pj oN inA (boundaryFaceDegree V G l τ Pj - 1) y =
        0 :=
      variedFaceForm_markForms_eq_zero hincl heta hlam hq hl hPj.1 hh hg
        (by rw [internalDegree_eq_add, hQ₁]; omega) oN y
    have h2 : variedFaceForm (markForms lam h') Pj' oN inA
        (boundaryFaceDegree V G l' τ Pj' - 1) y = 0 := by
      by_cases hlt : boundaryFaceDegree V G l' τ Pj' - 1 < ((fieldData G l').map Prod.fst).sum
      · exact variedFaceForm_eq_zero_of_lt hincl (isSmoothOnTwoPoints_markForms heta hlam h') hl'
          hj'.1 hlt oN y
      · exact variedFaceForm_markForms_eq_zero hincl heta hlam hq hl' hj'.1 hh' hg'
          (by rw [internalDegree_eq_add, internalEdgeCount_joinsRelabel, hc]; omega) oN y
    simp only [markedFaceForm, Pi.smul_apply, h1, h2, smul_zero]
    refine ContinuousAlternatingMap.ext fun v => (mul_zero _).trans (mul_eq_zero_of_right _ ?_).symm
    refine (wedgeForm_apply _ v).trans (_root_.BVBFV.wedgeValue_eq_zero_of_mem
      (q := boundaryFaceDegree V G l τ Pj - 1) (List.mem_cons.2 (Or.inl ?_)) v)
    exact congrArg (Sigma.mk _) (smul_zero _).symm
  have hvar := variedFaceForm_joinsRelabel hf hblock hincl hl hl' hone hPj
    (η := markForms lam h) (η' := markForms lam h') (isSmoothOnTwoPoints_markForms heta hlam h) hη'
    (d := boundaryFaceDegree V G l τ Pj - 1) (d' := boundaryFaceDegree V G l' τ Pj' - 1)
    (by omega) oN y
  simp only [markedFaceForm, Pi.smul_apply]
  have key : ∀ (φ : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G l τ Pj - 1)]→L[ℝ] ℝ)
      (φ' : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G l' τ Pj' - 1)]→L[ℝ] ℝ)
      (a b c e g s : ℝ), φ' = s • wedgeForm _ (⟨_, φ⟩ :: B) → a * b * s = c * (e * g) →
      a • (b • φ') = c • wedgeForm (boundaryFaceDegree V G l' τ Pj' - 1)
        (⟨boundaryFaceDegree V G l τ Pj - 1, e • (g • φ)⟩ :: B) := by
    intro φ φ' a b c e g s hφ hs
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [hφ, ContinuousAlternatingMap.smul_apply, wedgeForm_apply, smul_eq_mul, smul_smul]
    conv_rhs => rw [← List.nil_append (_ :: B), wedgeValue_smul, List.nil_append]
    rw [← mul_assoc, ← mul_assoc, hs]
  refine key _ _ _ _ _ _ _ _ hvar ?_
  rw [← signValue_negOnePow, ← signValue_mul, ← signValue_mul, ← signValue_mul, ← signValue_mul]
  refine congrArg signValue ?_
  rw [actionOrder_collapsedRank_joinsRelabel hf hblock Pj, markCollapseSign_joinsRelabel,
    dataSign_subgraphFactorSlots, dataSign_subgraphFactorSlots, headDegreeSum_eq,
    headDegreeSum_eq, takeWhile_heads_joinsRelabel, parameterTotal_eq_fieldData hl,
    parameterTotal_eq_fieldData hl', hQ₁, fieldExponent_eq_zero (fieldData_fst_eq_zero hone hy),
    sum_snd_fieldData hf hblock hone hy]
  have hperm : ∀ M T a b c d e f g k : ℤˣ, a * b * c * d = e * f * g * k →
      M * a * (T * b * c) * d = e * (M * f * (T * g * k)) := fun M T a b c d e f g k h => by
    calc M * a * (T * b * c) * d = M * T * (a * b * c * d) := by ac_rfl
      _ = M * T * (e * f * g * k) := by rw [h]
      _ = e * (M * f * (T * g * k)) := by ac_rfl
  refine hperm _ _ _ _ _ _ _ _ _ _ ?_
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  push_cast
  refine ⟨-((boundaryFaceDegree V G l τ Pj - 1 : ℕ) : ℤ) * ((fieldData G l').map Prod.snd).sum, ?_⟩
  ring

end QuantisationTheory.BVBFV
