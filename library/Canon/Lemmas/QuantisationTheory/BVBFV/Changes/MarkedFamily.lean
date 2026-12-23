/-
The coefficients of the boundary faces with a mark.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedCoefficients
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedFields

/-!
# The forms of the boundary faces with a mark as coefficients

The forms of the boundary faces with `λ` on an edge, with their signs, are a family of forms with
a marked edge, and so give coefficients of a generator.  On given fields a face gives its constant
times the simple term of its constant and form on fields equal to one.

## Main definitions

* `QuantisationTheory.BVBFV.markFaceSign`: the sign of a face with a mark.
* `QuantisationTheory.BVBFV.markFamily`: the forms of the faces with `λ` on an edge.
* `QuantisationTheory.BVBFV.markedCoefficient`: **the coefficients of the boundary faces with a
  mark.**

## Main results

* `QuantisationTheory.BVBFV.isSimpleGenerator_markedCoefficient`: they are those of a generator.
* `QuantisationTheory.BVBFV.markConstant_mul_collapsedValue`: **a face on given fields.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

open Classical in
/-- The sign of the face of a collapsing subgraph with a mark at the edge with head `h`. -/
def markFaceSign {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (h : HalfEdge V G τ S) : ℤˣ :=
  sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q HalfEdge.position)) *
    dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * (headDegreeSum Q h).negOnePow

open Classical in
/-- **The forms of the faces with `λ` on an edge and `η` on the others.** -/
def markFamily (η : P.PairForm n) (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) : MarkFamily V G := fun inA _ _ _ Q h r y =>
  signValue (markFaceSign V G Q h) • (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
    variedFaceForm (Function.update (fun _ => (⟨n, η⟩ : Σ r, P.PairForm r)) h ⟨q, lam⟩)
      Q oN inA r y)

/-- **The coefficients of the boundary faces with `λ` on an edge.** -/
def markedCoefficient (hA : IsClopen G.aPart) (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) : OperatorCoefficients n P.N ι :=
  markGenerator V G hA (markFamily V G G.eta lam oN)

variable {V G} {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- The form of a face with a mark, in its degree. -/
theorem markedFaceForm_eq {inA : Bool} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {S : List (G.variables ι).Point} (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S))
    (h : HalfEdge V G τ S) {r : ℕ} (hr : boundaryFaceDegree V G S τ Q - 1 = r) :
    (⟨_, fun y => show EuclideanSpace ℝ (Fin n)
        [⋀^Fin (boundaryFaceDegree V G S τ Q - 1)]→L[ℝ] ℝ from
          markedFaceForm lam Q h oN inA y⟩ : GradedForm n P.N) =
      ⟨r, markFamily V G G.eta lam oN inA k' τ S Q h r⟩ := by
  subst hr
  rfl

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) (hA : IsClopen G.aPart)
  (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)

include hincl heta hA hlam hq in
/-- They are smooth on the part and of the degree of the mark. -/
theorem isMarkFamily_markFamily : IsMarkFamily V G (markFamily V G G.eta lam oN) where
  mem {inA k' τ S Q h} r hS hQ _ := Submodule.smul_mem _ _ (variedFaceForm_mem_sideForms hincl
    (isSmoothOnTwoPoints_markForms heta hlam h) hS hQ.1 oN hA r)
  degree {inA k' τ S Q h} r hS hQ hh hne := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hh).1
    funext y
    show signValue (markFaceSign V G Q h) • _ = _
    refine smul_eq_zero_of_right _ ?_
    exact variedFaceForm_markForms_eq_zero hincl heta hlam hq hS hQ.1 hh hg hne oN y

include hincl heta hlam hq in
/-- **The coefficients of the boundary faces with a mark are those of a generator.** -/
theorem isSimpleGenerator_markedCoefficient [Fintype ι] (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V G) :
    IsSimpleGenerator G.aPart (markedCoefficient V G hA lam oN) :=
  isSimpleGenerator_markGenerator hA (isMarkFamily_markFamily hincl heta hA hlam hq) h3 hwords

/-- The constant in degree `r` is that in degree zero with the sign of the parameters. -/
theorem markConstant_eq (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (r : ℕ) :
    markConstant V G inA τ S Q r = markConstant V G inA τ S Q 0 *
      ((((r : ℤ) * ListSplit.parameterTotal S).negOnePow : ℤˣ) : ℤ) := by
  simp [markConstant]

section Relabel

variable {inA : Bool} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  (Pj : HalfEdge V G τ l → Option (HalfEdge V G τ l))

/-- The powers of `ħ` of corresponding collapses agree. -/
theorem collapseExponent_joinsRelabel :
    collapseExponent (joinsRelabel V hf hblock τ Pj) = collapseExponent Pj := by
  have hsum : ∑ b, ((blockAt G l' b).2.length : ℤ) = ∑ b, ((blockAt G l b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr (boundaryCount_relabel hf).symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  simp only [collapseExponent, internalEdgeCount_joinsRelabel, externalWord_joinsRelabel, hsum]

/-- The constants of corresponding collapses with a mark differ by their signs. -/
theorem markConstant_zero_joinsRelabel :
    markConstant V G inA τ l' (joinsRelabel V hf hblock τ Pj) 0 =
      (((markCollapseSign (joinsRelabel V hf hblock τ Pj) * markCollapseSign Pj : ℤˣ) : ℤ) : ℂ) *
        markConstant V G inA τ l Pj 0 := by
  have hsum : ∑ b, ((blockAt G l' b).2.length : ℤ) = ∑ b, ((blockAt G l b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr (boundaryCount_relabel hf).symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  have hprod : ∏ b, blockConstant n (blockAt G l' b).1 (blockAt G l' b).2.length =
      ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length :=
    (Fintype.prod_equiv (finCongr (boundaryCount_relabel hf).symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  have hsq : ((((markCollapseSign Pj : ℤˣ) : ℤ) : ℂ)) * (((markCollapseSign Pj : ℤˣ) : ℤ) : ℂ) =
      1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have he : ∀ {S : List (G.variables ι).Point} (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      collapseExponent Q - 1 = (internalEdgeCount V G τ S Q : ℤ) - ((k' : ℤ) + 1) -
        (∑ b, ((blockAt G S b).2.length : ℤ)) + (externalWord V G τ S Q).length := fun Q => by
    rw [collapseExponent]
    ring
  simp only [markConstant, markedScalar, he, internalEdgeCount_joinsRelabel,
    externalWord_joinsRelabel, hsum, hprod, coeff_coeff_constantCoefficient, and_self, if_true,
    Nat.cast_zero, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, mul_one,
    Units.val_mul, Int.cast_mul]
  linear_combination -((((k' + 1).factorial : ℂ)⁻¹ *
    (((markCollapseSign (joinsRelabel V hf hblock τ Pj) : ℤˣ) : ℤ) : ℂ) * Complex.I ^ (k' + 1) *
      (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ l Pj *
      (blockConstant n inA (externalWord V G τ l Pj).length)⁻¹)) * hsq

end Relabel

/-- The fields of a list on a part by degree and parameter. -/
theorem fieldData_eq_map {inA : Bool} {S : List (G.variables ι).Point} (hS : IsOnPart G inA S) :
    fieldData G S = S.map fun x => (fieldDegree x, (G.variables ι).degree x.1) := by
  refine (map_boundaryPositions hS
    fun z => (variableFormDegree G z.1, (G.variables ι).degree z.1)).trans ?_
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨I, hI⟩ := hS x hx
  rcases x with ⟨r | c, α⟩
  · simp [CompositeIndex.block?] at hI
  · rfl

/-- The fields equal to one have degree zero. -/
theorem sum_fst_fieldData_wordFields (hA : IsClopen G.aPart) (inA : Bool) (Is : List (List ι)) :
    ((fieldData G (wordFields hA inA Is)).map Prod.fst).sum = 0 := by
  rw [fieldData_eq_map (isOnPart_wordFields hA inA), List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨I, rfl⟩ := exists_of_mem_wordFields hA inA hx
  rfl

variable {F : List (G.variables ι).Point → LaurentSeries ℂ}
  (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))

include hincl heta hA hlam hq hF in
/-- **A face with a mark on given fields**: its constant times its value is the constant and the
simple term of the corresponding face on fields equal to one. -/
theorem markConstant_mul_collapsedValue {inA : Bool} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {l S : List (G.variables ι).Point} (hl : IsOnPart G inA l) (hS : IsOnPart G inA S)
    (hl0 : ((fieldData G l).map Prod.fst).sum = 0)
    (hone : ∀ b : Fin (boundaryCount G l), ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ),
      boundaryForm (G := G) ((boundaryPositions G l).get b) y =
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1⟩)
    {f : Fin l.length → Fin S.length}
    (hf : boundaryPositions G S = (boundaryPositions G l).map f)
    (hblock : ∀ a, CompositeIndex.block? (S.get (f a)).1 = CompositeIndex.block? (l.get a).1)
    {Q : HalfEdge V G τ l → Option (HalfEdge V G τ l)} (hQ : IsCollapsedGraph V G τ l inA Q)
    {h : HalfEdge V G τ l} (hh : isInternalHead Q h = true) (J : List ι)
    (T : List (G.variables ι).Point) (m : ℤ) :
    markConstant V G inA τ S (joinsRelabel V hf hblock τ Q) 0 *
        (collapsedValue oN inA J
          (markedFaceForm lam (joinsRelabel V hf hblock τ Q) (relabel V hf hblock τ h) oN inA)
          F T).coeff m =
      markConstant V G inA τ l Q (boundaryFaceDegree V G l τ Q - 1) *
        collapsedTerm oN inA J ⟨_, markFamily V G G.eta lam oN inA k' τ l Q h
          (boundaryFaceDegree V G l τ Q - 1)⟩ F S T m := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hh).1
  set Q' := joinsRelabel V hf hblock τ Q with hQ'
  set d := boundaryFaceDegree V G l τ Q - 1
  set ψ := markFamily V G G.eta lam oN inA k' τ l Q h d
  have hψ : (show (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin d]→L[ℝ] ℝ from ψ) ∈
      sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) d :=
    (isMarkFamily_markFamily hincl heta hA hlam hq).mem d hl hQ hh
  have hdata := fieldData_eq_map hS
  have hforms : ∀ y, ((List.finRange (boundaryCount G S)).map fun b =>
      boundaryForm (G := G) ((boundaryPositions G S).get b) y) =
        S.map fun x => variableForm x y := fun y => by
    refine Eq.trans (List.map_congr_left fun b _ => ?_)
      (map_boundaryPositions hS fun z => variableForm z y)
    rw [boundaryForm]
    rcases S.get ((boundaryPositions G S).get b) with ⟨r | c, α⟩ <;> rfl
  have hsgn : (fieldExponent (fieldData G S) +
      (d : ℤ) * ((fieldData G S).map Prod.snd).sum).negOnePow = fieldSign d S := by
    have hexp : ∀ L : List (ℕ × ℤ), fieldExponent L = formParity L := fun L => by
      induction L with
      | nil => rfl
      | cons a L ih => simp [fieldExponent, formParity, ih]
    rw [fieldSign, hexp, hdata]
    simp [formParity, add_comm]
  set s : ℤˣ := markCollapseSign Q' * fieldSign d S *
    (markCollapseSign Q * ((d : ℤ) * ListSplit.parameterTotal l).negOnePow) with hs
  have hform : markedFaceForm lam Q' (relabel V hf hblock τ h) oN inA =
      signValue s • fieldProduct ⟨d, ψ⟩ S (boundaryFaceDegree V G S τ Q' - 1) := by
    refine form_ext fun y v => ?_
    have hy := markedFaceForm_joinsRelabel hf hblock hincl heta hl hS hone hQ hlam hq hh hg oN y
    have key : ∀ (α β : EuclideanSpace ℝ (Fin n)
        [⋀^Fin (boundaryFaceDegree V G S τ Q' - 1)]→L[ℝ] ℝ) (a : ℝ),
          a * a = 1 → a • α = β → α v = a * β v := fun α β a ha hab => by
      rw [← hab, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, ha, one_mul]
    refine (key _ _ _ (signValue_mul_self _) hy).trans ?_
    rw [ContinuousAlternatingMap.smul_apply, wedgeForm_apply, smul_eq_mul]
    rw [hforms y, ← parameterTotal_eq_fieldData hl, hsgn]
    conv_lhs => rw [← List.nil_append (_ :: List.map _ S), wedgeValue_smul, List.nil_append]
    show _ = signValue s * fieldProduct ⟨d, ψ⟩ S _ y v
    rw [fieldProduct_apply]
    simp only [s, signValue_mul, ← mul_assoc]
    rfl
  have hmem : fieldProduct (⟨d, ψ⟩ : GradedForm n P.N) S (boundaryFaceDegree V G S τ Q' - 1) ∈
      sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) _ :=
    fieldProduct_mem_sideForms (γ := ⟨d, ψ⟩) hψ S _
  have hdeg : ψ ≠ 0 → boundaryFaceDegree V G S τ Q' - 1 = d + (S.map fieldDegree).sum := by
    intro hne
    have hD := not_not.1 fun hne' =>
      hne ((isMarkFamily_markFamily hincl heta hA hlam hq).degree d hl hQ hh hne')
    have h1 := internalDegree_eq_add τ Q
    have h2 := internalDegree_eq_add τ Q'
    rw [hQ', internalEdgeCount_joinsRelabel, hdata, List.map_map] at h2
    rw [hl0] at h1
    simp only [Function.comp_def] at h2
    rw [boundaryFaceDegree, hQ', h2, boundaryCount_relabel hf]
    show _ = d + (S.map fun x => fieldDegree x).sum
    omega
  rw [hform, collapsedValue_smul hF inA J hmem, HahnSeries.coeff_smul, smul_eq_mul,
    markConstant_zero_joinsRelabel, markConstant_eq (r := d), collapsedTerm]
  have hval : collapsedValue oN inA J
        (fieldProduct (⟨d, ψ⟩ : GradedForm n P.N) S (boundaryFaceDegree V G S τ Q' - 1)) F T =
      collapsedValue oN inA J (fieldProduct (⟨d, ψ⟩ : GradedForm n P.N) S
        (d + (S.map fieldDegree).sum)) F T := by
    by_cases hz : ψ = 0
    · rw [hz]
      erw [fieldProduct_zero, fieldProduct_zero, collapsedValue_zero hF, collapsedValue_zero hF]
    · rw [hdeg hz]
  rw [hval]
  simp only [hs, hQ', signValue, Units.val_mul, Int.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  linear_combination (markConstant V G inA τ l Q 0 *
    ((((d : ℤ) * ListSplit.parameterTotal l).negOnePow : ℤˣ) : ℤ) * ((fieldSign d S : ℤ) : ℂ) *
      (collapsedValue oN inA J (fieldProduct (⟨d, ψ⟩ : GradedForm n P.N) S
        (d + (S.map fieldDegree).sum)) F T).coeff m) *
    ((hsq (markCollapseSign Q)) * ((markCollapseSign Q' : ℤ) : ℂ) ^ 2 +
      hsq (markCollapseSign Q'))

end QuantisationTheory.BVBFV
