/-
The coefficients of the faces with a mark along a polynomial family of propagators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelPolynomial

/-!
# The generators of a polynomial family of propagators

The subgraphs with a mark do not see the propagator, and the form of a face with a mark is linear
in the form on each of the other edges, of which there are at most as many as the fields of its
vertices.  So along a polynomial family of propagators the coefficients of the faces with a mark
are the series of a polynomial family of generators.

## Main results

* `QuantisationTheory.BVBFV.markedCoefficient_with_eta`: the coefficients for another propagator.
* `QuantisationTheory.BVBFV.exists_markedCoefficient_polynomial`: **the polynomial family of
  generators.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} (η : P.PairForm n)

section Propagator

variable {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S))

/-- The places of the internal factors do not see the propagator. -/
theorem subgraphFactorSlots_with_eta :
    subgraphFactorSlots (G := { G with eta := η }) Q = subgraphFactorSlots Q :=
  congrArg (fun L : List (HalfEdge V G τ S) => _ ++ L.map Sum.inr)
    (List.filter_congr (l := insertionList V G τ S) fun h _ => isInternalHead_with_eta η h)

/-- The sign of the parameters does not see the propagator. -/
theorem subgraphData_with_eta :
    (subgraphData : GraphSlot V { G with eta := η } τ S → ℤ × Option (ℤ × ℕ)) =
      subgraphData (V := V) (G := G) (τ := τ) (S := S) := by
  funext z
  rcases z with (v | b) | g
  · rfl
  · refine Prod.ext (congrArg Nat.cast (?_ : variableFormDegree { G with eta := η }
        (S.get ((boundaryPositions G S).get b)).1 =
      variableFormDegree G (S.get ((boundaryPositions G S).get b)).1)) rfl
    rcases (S.get ((boundaryPositions G S).get b)).1 with ⟨_ | _, _, r⟩ | c <;> rfl
  · rfl

open Classical in
/-- The sign of a face with a mark does not see the propagator. -/
theorem markFaceSign_with_eta (h : HalfEdge V G τ S) :
    markFaceSign V { G with eta := η } Q h = markFaceSign V G Q h := by
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg sortingSign (collapsedAction_with_eta η))
    (congrArg (dataSign 0) ?_)) (congrArg Int.negOnePow (headDegreeSum_with_eta η h))
  exact congrArg₂ List.map (subgraphData_with_eta (τ := τ) (S := S) η)
    (subgraphFactorSlots_with_eta η Q)

/-- The constant with a mark does not see the propagator. -/
theorem markConstant_with_eta (inA : Bool) (r : ℕ) :
    markConstant V { G with eta := η } inA τ S Q r = markConstant V G inA τ S Q r := by
  have hext : externalTotal (G := { G with eta := η }) Q = externalTotal Q :=
    congrArg List.sum (List.map_congr_left fun (h : HalfEdge V G τ S) _ =>
      congrArg (_root_.BVBFV.fieldDegree n) (field_with_eta η h))
  have hexp : collapseExponent (G := { G with eta := η }) Q = collapseExponent (G := G) Q := by
    simp only [collapseExponent, externalWord_with_eta V G η Q]
    rfl
  have hsign : markCollapseSign (G := { G with eta := η }) Q = markCollapseSign Q := by
    simp only [markCollapseSign, hext]
    rfl
  simp only [markConstant, markedScalar, hexp, hsign, externalWord_with_eta V G η Q]
  rfl

end Propagator

/-- The forms of the faces with a mark do not see the propagator of the data. -/
theorem markFamily_with_eta (η' : P.PairForm n) (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) :
    markFamily V { G with eta := η } η' lam oN = markFamily V G η' lam oN := by
  funext inA k' τ S Q h r y
  exact congrArg₂ (fun (s : ℤˣ) (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) =>
      signValue s • (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from φ y))
    (markFaceSign_with_eta (G := G) η Q h) (variedFaceForm_with_eta (G := G) η _ oN inA r)

/-- **The coefficients of the faces with a mark for another propagator.** -/
theorem markedCoefficient_with_eta (hA : IsClopen G.aPart) (lam : P.PairForm q)
    (oN : Manifold.Orientation (𝓡 n) P.N) :
    markedCoefficient V { G with eta := η } hA lam oN =
      markGenerator V G hA (markFamily V G η lam oN) := by
  classical
  funext inA J Is e b
  refine finsum_congr fun k => ?_
  rw [markFamily_with_eta]
  refine if_congr Iff.rfl (Finset.sum_congr rfl fun τ _ => ?_) rfl
  refine Finset.sum_congr (@Finset.filter_congr _ _ _ (_) (_) _ fun Q _ =>
    isCollapsedGraph_with_eta V G η inA Q) fun Q _ => ?_
  refine Finset.sum_congr (@Finset.filter_congr _ _ _ (_) (_) _ fun h _ => by
    exact Iff.of_eq (congrArg (· = true) (isInternalHead_with_eta (G := G) η h))) fun h _ => ?_
  have hw := externalWord_with_eta V G η Q
  have hexp : collapseExponent (G := { G with eta := η }) Q = collapseExponent (G := G) Q := by
    simp only [collapseExponent, hw]
    rfl
  have hm := markConstant_with_eta (G := G) η Q inA (coefficientDegree n ι inA J Is)
  have hc := if_congr (and_congr (Iff.of_eq (congrArg (· = J) hw))
      (Iff.of_eq (congrArg (fun x : ℤ => x - 1 = e) hexp)))
    (congrArg (fun z : ℂ => bif b then z.re else z.im) hm) (rfl : (0 : ℝ) = 0)
  exact congrArg (· • markFamily V G η lam oN inA k τ (wordFields hA inA Is) Q h
    (coefficientDegree n ι inA J Is)) hc

section Family

variable (hincl : G.incl = P.incl) (hA : IsClopen G.aPart) {lam : P.PairForm q}
  (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (oN : Manifold.Orientation (𝓡 n) P.N)

include hincl hA hlam hq in
/-- The forms with any smooth propagator on the other edges are a family of forms with a mark. -/
theorem isMarkFamily_markFamily_eta (hη : IsSmoothOnTwoPoints P η) :
    IsMarkFamily V G (markFamily V G η lam oN) := by
  have h := isMarkFamily_markFamily (V := V) (G := { G with eta := η }) (oN := oN) hincl hη hA
    hlam hq
  rw [markFamily_with_eta] at h
  refine ⟨fun {inA k' τ S Q g} r hS hQ hg => h.mem r hS
    ((isCollapsedGraph_with_eta V G η inA Q).2 hQ) ((isInternalHead_with_eta η g).trans hg),
    fun {inA k' τ S Q g} r hS hQ hg hne => h.degree r hS
      ((isCollapsedGraph_with_eta V G η inA Q).2 hQ) ((isInternalHead_with_eta η g).trans hg)
        hne⟩

include hincl hlam hq in
open Classical in
/-- **Along a polynomial family of propagators the coefficients of the faces with a mark are the
series of a polynomial family of generators.** -/
theorem exists_markedCoefficient_polynomial [Fintype ι] (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V G) {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) :
    ∃ L : ℕ → OperatorCoefficients n P.N ι, IsPolynomialGenerator G.aPart L ∧
      ∀ t : ℝ, timeCoefficient L t =
        markedCoefficient V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } hA lam oN := by
  choose β hβ hsum using fun (inA : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial)
      (S : List (G.variables ι).Point) (hS : IsOnPart G inA S)
      (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (hQ : IsJoining V G τ S Q)
      (h : HalfEdge V G τ S) (r : ℕ) =>
    exists_variedFaceForm_mark_polynomial (inA := inA) lam hincl hS hQ hlam hA he oN h r
  let ψ : ℕ → MarkFamily V G := fun i inA k' τ S Q h r y =>
    if hc : IsOnPart G inA S ∧ IsCollapsedGraph V G τ S inA Q ∧
        internalDegree V G τ S Q = r + 1 + (k' * (n + 1) + boundaryCount G S * n) ∧
          i ≤ (internalHeads V G τ S Q).card * D then
      signValue (markFaceSign V G Q h) • (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
        β inA k' τ S hc.1 Q hc.2.1.1 h r i y)
    else 0
  have hψ : ∀ i, IsMarkFamily V G (ψ i) := by
    refine fun i =>
      ⟨fun {inA k' τ S Q h} r hS hQ _ => ?_, fun {inA k' τ S Q h} r hS hQ _ hne => ?_⟩
    · by_cases hc : IsOnPart G inA S ∧ IsCollapsedGraph V G τ S inA Q ∧
          internalDegree V G τ S Q = r + 1 + (k' * (n + 1) + boundaryCount G S * n) ∧
            i ≤ (internalHeads V G τ S Q).card * D
      · have hmem : signValue (markFaceSign V G Q h) • β inA k' τ S hc.1 Q hc.2.1.1 h r i ∈
            sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) r :=
          Submodule.smul_mem _ _ (hβ inA k' τ S hc.1 Q hc.2.1.1 h r i)
        convert hmem using 1
        funext y
        exact dif_pos hc
      · convert Submodule.zero_mem _ using 1
        funext y
        exact dif_neg hc
    · funext y
      exact dif_neg fun hc => hne hc.2.2.1
  have hcard : ∀ {inA : Bool} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
      {S : List (G.variables ι).Point} {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)},
      IsOnPart G inA S → IsJoining V G τ S Q →
        (internalHeads V G τ S Q).card * D ≤ (k' + 1) * (maxArity V * D) := by
    intro inA k' τ S Q hS hQ
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right D ((card_internalHeads_le V G hS hQ).trans (sum_arity_le τ))
  have hbound : ∀ i inA k' τ S Q h r, IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
      isInternalHead Q h = true → (k' + 1) * (maxArity V * D) < i →
        ψ i inA k' τ S Q h r = 0 := by
    intro i inA k' τ S Q h r hS hQ _ hi
    funext y
    exact dif_neg fun hc => absurd (hc.2.2.2.trans (hcard hS hQ.1)) (not_le.2 hi)
  refine ⟨fun i => markGenerator V G hA (ψ i),
    isPolynomialGenerator_markGenerator hA h3 hψ hbound hwords, fun t => ?_⟩
  rw [markedCoefficient_with_eta]
  refine timeCoefficient_markGenerator hA h3 hbound fun inA k' τ S Q h r hS hQ hh => ?_
  by_cases hd : internalDegree V G τ S Q = r + 1 + (k' * (n + 1) + boundaryCount G S * n)
  swap
  · rw [(isMarkFamily_markFamily_eta (V := V) _ hincl hA hlam hq oN
      (isSmoothOnTwoPoints_sum _ _ he)).degree r hS hQ hh hd, Finset.sum_eq_zero fun i _ => ?_]
    rw [(hψ i).degree r hS hQ hh hd, smul_zero]
  rw [← Finset.sum_subset (f := fun i => t ^ i • ψ i inA k' τ S Q h r)
    (Finset.range_subset_range.2 (Nat.add_le_add_right (hcard hS hQ.1) 1)) fun i _ hi => ?_]
  · funext y
    refine (congrArg (fun φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ =>
      signValue (markFaceSign V G Q h) • (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from φ y))
        (hsum inA k' τ S hS Q hQ.1 h r _ le_rfl t)).trans ?_
    have key : ∀ (s : Finset ℕ) (a : ℝ) (φ χ : ℕ → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ),
        (∀ i ∈ s, χ i = a • φ i) → a • ∑ i ∈ s, t ^ i • φ i = ∑ i ∈ s, t ^ i • χ i := by
      intro s a φ χ hχ
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hχ i hi, smul_comm]
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact key _ _ (fun i => show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
      β inA k' τ S hS Q hQ.1 h r i y) _ fun i hi =>
        dif_pos ⟨hS, hQ, hd, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)⟩
  · rw [show ψ i inA k' τ S Q h r = 0 from funext fun y => dif_neg fun hc =>
      hi (Finset.mem_range.2 (Nat.lt_succ_of_le hc.2.2.2)), smul_zero]

end Family

end QuantisationTheory.BVBFV
