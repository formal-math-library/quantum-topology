/-
The pairing of two segment states on a field at either outer end.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.Pairing

/-!
# The two edges join at the seam

On `𝔸` at the outer left end and `𝔹` at the outer right end neither segment sees both fields; each
has one edge to the seam and their contraction is the edge of the whole segment.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.coeff_pairing_pair`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

variable (c₀ : ResidualBases mixedGauge) {gf₁ gf₂ : GaugeFixing (interval leftEnd)}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) {s : Set Ends}
  (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s))

/-- The coefficient on `𝔹` at the seam before `𝔸` at the left of the first segment. -/
theorem coeff_first_edge (β : formsOn (interval leftEnd) (range G.seam₁) 0)
    (α : sideForms 0 (interval leftEnd).N leftEnd 0) :
    PowerSeries.coeff 0 (segmentSeries c₀ c₁
        [seamVariableB G (() : Unit) β, boundaryField c₁.gaugeData true α]) =
      hbarMonomial (Complex.I * ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) *
        (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) (-1) :=
  coeff_segmentState_pair' c₀ (seamSideB G β) α

/-- The coefficient on `𝔸` at the seam before `𝔹` at the right of the second segment. -/
theorem coeff_second_edge (α : formsOn (interval leftEnd) (range G.seam₂) 0)
    (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0) :
    PowerSeries.coeff 0 (segmentSeries c₀ c₂
        [seamVariableA G (() : Unit) α, boundaryField c₂.gaugeData false β]) =
      hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
        (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) :=
  coeff_segmentState_pair c₀ β (seamSideA G α)

variable [Subsingleton G.S] {y : G.S} (h₁ : G.seam₁ y = (Sum.inr 0 : Ends))
  (h₂ : G.seam₂ y = (Sum.inl 0 : Ends)) (hsign : pointSign G.seamOrientation y = 1)

include h₁ h₂ hsign in
/-- The contraction of the two edges at the seam is the edge from end to end. -/
theorem coeff_contraction_edges (α : sideForms 0 (interval leftEnd).N leftEnd 0)
    (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0) {w : StateRing}
    (hw : IsCompositeSeamContraction G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂)
      [boundaryField c₁.gaugeData true α] [boundaryField c₂.gaugeData false β] w) :
    PowerSeries.coeff 0 w = hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
      (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) := by
  have hf₁ := segmentSeries_mem c₀ c₁
  have hf₂ := segmentSeries_mem c₀ c₂
  set a : ℂ := (α.1 (Sum.inl 0 : Ends) ![] : ℂ) with ha
  set b : ℂ := (β.1 (Sum.inr 0 : Ends) ![] : ℂ) with hb
  refine LaurentPolynomial.ext (fun e => ?_)
  rw [coeff_contraction c₁ c₂ G hf₁ hf₂ hw 0 e y, coeff_hbarMonomial, contractionCoeff,
    Finset.sum_range_succ, Finset.sum_range_one, Fintype.sum_unique, Fintype.sum_unique]
  have h0 : ∀ e₁ e₂, seamTerm G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂)
      [boundaryField c₁.gaugeData true α] [boundaryField c₂.gaugeData false β]
      (default : Fin 0 → Unit) 0 0 e₁ e₂ = 0 := fun e₁ e₂ => by
    rw [seamTerm_point_zero G y, segmentSeries_single c₀ c₁ true α]
    simp
  have h1 : ∀ e₁ e₂, seamTerm G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂)
      [boundaryField c₁.gaugeData true α] [boundaryField c₂.gaugeData false β]
      (default : Fin 1 → Unit) 0 0 e₁ e₂ = if e₁ = -1 ∧ e₂ = -1 then a * b else 0 := by
    intro e₁ e₂
    rw [seamTerm_point_one G y _ (z₁ := if e₁ = -1 then Complex.I * a else 0)
      (z₂ := if e₂ = -1 then -Complex.I * b else 0)
      (fun γ => ?_) (fun γ => ?_), hsign]
    · have hd : (c₁.gaugeData.variables Unit).listDegree [boundaryField c₁.gaugeData true α] = 1 :=
        rfl
      rw [hd, Int.negOnePow_one]
      split_ifs with p q r s <;> first
        | (exfalso; tauto)
        | (push_cast; linear_combination -a * b * Complex.I_mul_I)
        | (push_cast; ring)
    · rw [coeff_first_edge c₀ c₁ G γ α, coeff_hbarMonomial,
        show valueAt (G.seam₁ y) γ = γ.1 (Sum.inr 0 : Ends) ![] from by rw [h₁]; rfl, mul_ite,
        mul_zero, ha]
      split_ifs <;> ring
    · rw [coeff_second_edge c₀ c₂ G γ β, coeff_hbarMonomial,
        show valueAt (G.seam₂ y) γ = γ.1 (Sum.inl 0 : Ends) ![] from by rw [h₂]; rfl, mul_ite,
        mul_zero, hb]
      split_ifs <;> ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, h0, h1,
    finsum_zero, mul_zero]
  rw [finsum_eq_single _ (-1) fun e₁ he₁ => if_neg fun h => he₁ h.1]
  by_cases he : e = -1
  · subst he
    norm_num
  · rw [if_neg (fun h => he (by push_cast at h; linarith [h.2])), if_neg he]
    simp

variable (ho₁ : G.outer (Sum.inl 0 : Ends) = Sum.inl (Sum.inl 0 : Ends))
  (ho₂ : G.outer (Sum.inr 0 : Ends) = Sum.inr (Sum.inr 0 : Ends)) (hs : s = leftEnd)
  {F : List (gluedVariables c₁ c₂ G Unit).Point → StateRing}
  (hF : IsCompositeSeamPairing G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂) F)

include h₁ h₂ hsign ho₁ ho₂ hs hF in
/-- **On `𝔸` at the left and `𝔹` at the right of the glued segment the pairing is `-i/ħ` times
their values: the two edges joined at the seam.** -/
theorem coeff_pairing_pair (α : sideForms 0 (interval s).N s 0)
    (β : sideForms 0 (interval s).N sᶜ 0) :
    PowerSeries.coeff 0 (F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩,
        ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩]) =
      hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
        (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) := by
  subst hs
  have hf₁ := segmentSeries_mem c₀ c₁
  have hf₂ := segmentSeries_mem c₀ c₂
  obtain ⟨-, r₁, r₂, hr, hl⟩ := hF
  set xA : (gluedVariables c₁ c₂ G Unit).Point :=
    ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩ with hxA
  set xB : (gluedVariables c₁ c₂ G Unit).Point :=
    ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩ with hxB
  obtain ⟨α₁, α₂, eA₁, eA₂, hsA, hA⟩ := hr xA
  obtain ⟨β₁, β₂, eB₁, eB₂, hsB, hB⟩ := hr xB
  have hα : α₁.1 (Sum.inl 0 : Ends) ![] = α.1 (Sum.inl 0 : Ends) ![] := by
    have h := congrArg (fun θ => θ (Sum.inl 0 : Ends) ![]) hA
    refine Eq.symm (h.trans ((pullback_zero_form G.outer _ _).trans ?_))
    rw [ho₁]; rfl
  have hβ : β₂.1 (Sum.inr 0 : Ends) ![] = β.1 (Sum.inr 0 : Ends) ![] := by
    have h := congrArg (fun θ => θ (Sum.inr 0 : Ends) ![]) hB
    refine Eq.symm (h.trans ((pullback_zero_form G.outer _ _).trans ?_))
    rw [ho₂]; rfl
  have hα₂ : α₂ = 0 := Subtype.ext (funext fun z => by
    rcases z with z | z
    · rw [Subsingleton.elim z 0, ← h₂]; exact (hsA y).2
    · exact α₂.2.2 _ fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr)
  have hβ₁ : β₁ = 0 := Subtype.ext (funext fun z => by
    rcases z with z | z
    · exact β₁.2.2 _ fun h => h ⟨z, rfl⟩
    · rw [Subsingleton.elim z 0, ← h₁]; exact (hsB y).1)
  subst hα₂ hβ₁
  obtain ⟨w, hw, -, he⟩ := hl [xA, xB]
  rw [he]
  have hsp : splits StateRing [xA, xB] =
      [([xA, xB], [], 1), ([xB], [xA], koszulSign StateRing
          ((gluedVariables c₁ c₂ G Unit).degree xA.1)
          ((gluedVariables c₁ c₂ G Unit).listDegree [xB]) * 1),
        ([xA], [xB], koszulSign StateRing ((gluedVariables c₁ c₂ G Unit).degree xB.1)
          ((gluedVariables c₁ c₂ G Unit).listDegree []) * 1),
        ([], [xA, xB], koszulSign StateRing ((gluedVariables c₁ c₂ G Unit).degree xA.1)
          ((gluedVariables c₁ c₂ G Unit).listDegree []) *
          (koszulSign StateRing ((gluedVariables c₁ c₂ G Unit).degree xB.1)
            ((gluedVariables c₁ c₂ G Unit).listDegree []) * 1))] := rfl
  have hall : ∀ t : List (gluedVariables c₁ c₂ G Unit).Point ×
      List (gluedVariables c₁ c₂ G Unit).Point × StateRing,
      (∀ x ∈ t.1, (r₁ x).isSome) ∧ ∀ x ∈ t.2.1, (r₂ x).isSome := by
    have hboth : ∀ x, (r₁ x).isSome ∧ (r₂ x).isSome := fun x => by
      rcases hx : x with ⟨⟨inA, i, t | t⟩ | c, v⟩
      · exact (isEmpty_res c₁).elim t
      · exact (isEmpty_res c₂).elim t
      · have h := hr x
        rw [hx] at h
        obtain ⟨u₁, u₂, e₁, e₂, -, -⟩ := h
        rw [e₁, e₂]
        exact ⟨rfl, rfl⟩
    exact fun t => ⟨fun x _ => (hboth x).1, fun x _ => (hboth x).2⟩
  have hvanish : ∀ {a : List (c₁.gaugeData.variables Unit).Point}
      {c : List (c₂.gaugeData.variables Unit).Point} {v : StateRing},
      IsCompositeSeamContraction G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂) a c v →
      ((∃ pre post, a = pre ++ ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0),
          (0 : sideForms 0 (interval leftEnd).N leftEndᶜ 0)⟩ :: post) ∨
        ∃ pre post, c = pre ++ ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0),
          (0 : sideForms 0 (interval leftEnd).N leftEnd 0)⟩ :: post) →
      PowerSeries.coeff 0 v = 0 := by
    intro a c v hv hz
    refine LaurentPolynomial.ext (fun e => ?_)
    rw [coeff_contraction c₁ c₂ G hf₁ hf₂ hv 0 e y, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' _ => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    rcases hz with ⟨pre, post, rfl⟩ | ⟨pre, post, rfl⟩
    · refine seamTerm_eq_zero_left (seamContractible_point G y hf₁ hf₂) fun q γ => ?_
      refine (congrArg (fun z : StateRing => (PowerSeries.coeff _ z).coeff _)
        ((congrArg _ (List.append_assoc _ pre _).symm).trans
          (eq_zero_of_vector hf₁ (_ ++ pre) post _))).trans ?_
      simp
    · refine seamTerm_eq_zero_right (seamContractible_point G y hf₁ hf₂) fun q γ => ?_
      refine (congrArg (fun z : StateRing => (PowerSeries.coeff _ z).coeff _)
        ((congrArg _ (List.append_assoc _ pre _).symm).trans
          (eq_zero_of_vector hf₂ (_ ++ pre) post _))).trans ?_
      simp
  have c1 := hw ([xA, xB], [], 1) (by rw [hsp]; exact List.mem_cons_self) (hall _)
  have c2 := hw ([xB], [xA], _) (by rw [hsp]; exact .tail _ (.head _)) (hall _)
  have c3 := hw ([xA], [xB], _) (by rw [hsp]; exact .tail _ (.tail _ (.head _))) (hall _)
  have c4 :=
    hw ([], [xA, xB], _) (by rw [hsp]; exact .tail _ (.tail _ (.tail _ (.head _)))) (hall _)
  simp only [List.filterMap_cons, List.filterMap_nil, eA₁, eA₂, eB₁, eB₂] at c1 c2 c3 c4
  have z1 := hvanish c1 (Or.inl ⟨[_], [], rfl⟩)
  have z2 := hvanish c2 (Or.inl ⟨[], [], rfl⟩)
  have z4 := hvanish c4 (Or.inr ⟨[], [_], rfl⟩)
  have z3 := coeff_contraction_edges c₀ c₁ c₂ G h₁ h₂ hsign α₁ β₂ c3
  rw [hα, hβ] at z3
  rw [hsp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign, mul_zero, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, mul_one, one_mul, map_add,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at z1 z2 z3 z4
  rw [z1, z2, z3, z4, mul_zero, zero_add, zero_add, add_zero]

end QuantisationTheory.BVBFV.SegmentGluing

end
