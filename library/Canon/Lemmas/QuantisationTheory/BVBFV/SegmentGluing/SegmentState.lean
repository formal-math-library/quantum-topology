/-
The state without interaction of the segment polarised on the left.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.TwoFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The state of the mixed segment

With the step as propagator the state of the segment with `A` at the left is `-i/ħ` times
`𝔸(0) 𝔹(1)` on one field of each kind, one on none and zero on one.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.coeff_segmentState_pair`
* `QuantisationTheory.BVBFV.SegmentGluing.segmentState_mem`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator FreeModel Manifold.IntervalForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

/-- The state without interaction of the mixed segment in coordinates of `c`. -/
abbrev segmentState (c : ResidualBases mixedGauge) :
    List (c.gaugeData.variables Unit).Point → StateRing :=
  feynmanState (freeFamily 0 Unit (interval leftEnd)) c.gaugeData (interval leftEnd).orientation
    (interval leftEnd).boundaryOrientation

variable (c : ResidualBases mixedGauge)

/-- It is a formal functional. -/
theorem segmentState_mem :
    segmentState c ∈ formalFunctionals (c.gaugeData.variables Unit) StateRing :=
  feynmanState_gaugeData_mem_formalFunctionals c _ (FreeModel.feynmanStateConverges _ _ _ _)

/-- The one-letter fields of the segment of degree zero. -/
abbrev segmentField (inA : Bool)
    (γ : sideForms 0 (interval leftEnd).N (bif inA then leftEnd else leftEndᶜ) 0) :
    (c.gaugeData.variables Unit).Point :=
  boundaryField c.gaugeData inA γ

variable (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
  (α : sideForms 0 (interval leftEnd).N leftEnd 0)

open Classical in
/-- Only the right end for the `𝔹`-field and the left end for the `𝔸`-field contribute. -/
theorem sum_ends (η : Ends → Ends → ℂ) :
    let : Fintype (interval leftEnd).N := inferInstanceAs (Fintype Ends)
    ∑ e : Fin 2 → (interval leftEnd).N, (if Function.Injective e then
      ((∏ v, pointSign (interval leftEnd).boundaryOrientation (e v) : ℝ) : ℂ) *
        ((β.1 (e 0) ![] : ℂ) * ((α.1 (e 1) ![] : ℂ) * η (e 0) (e 1))) else 0) =
      -((β.1 (Sum.inr 0 : Ends) ![] : ℂ) *
        ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * η (Sum.inr 0) (Sum.inl 0))) := by
  intro _
  refine (Fintype.sum_eq_single (![Sum.inr 0, Sum.inl 0] : Fin 2 → Ends) fun e he => ?_).trans ?_
  · split_ifs with hinj
    · by_cases h0 : e 0 ∈ leftEnd
      · rw [β.2.2 (e 0) fun h => h h0]
        simp
      by_cases h1 : e 1 ∈ leftEnd
      · refine absurd (funext fun v => ?_) he
        fin_cases v
        · rcases hz : e 0 with z | z
          · exact absurd ⟨z, hz.symm⟩ h0
          · show e 0 = Sum.inr 0
            rw [hz, Subsingleton.elim z 0]
        · obtain ⟨z, hz⟩ := h1
          show e 1 = Sum.inl 0
          rw [← hz, Subsingleton.elim z 0]
      · rw [α.2.2 (e 1) h1]
        simp
    · rfl
  · have hinj : Function.Injective (![Sum.inr 0, Sum.inl 0] : Fin 2 → Ends) := fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all
    refine (if_pos hinj).trans ?_
    refine (congrArg (fun r : ℝ => (r : ℂ) * _) (Fin.prod_univ_two _)).trans ?_
    show ((pointSign (interval leftEnd).boundaryOrientation (Sum.inr 0 : Ends) *
      pointSign (interval leftEnd).boundaryOrientation (Sum.inl 0 : Ends) : ℝ) : ℂ) *
        ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
          η (Sum.inr 0) (Sum.inl 0))) = _
    rw [pointSign_right, pointSign_left]
    simp

/-- The coefficient of `λ⁰` on a `𝔹`- before an `𝔸`-field. -/
theorem coeff_segmentState_pair' :
    PowerSeries.coeff 0 (segmentState c [segmentField c false β, segmentField c true α]) =
      hbarMonomial (Complex.I * ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) *
        (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) (-1) := by
  classical
  let : Fintype (interval leftEnd).N := inferInstanceAs (Fintype Ends)
  rw [show PowerSeries.coeff 0 (segmentState c [segmentField c false β, segmentField c true α]) = _
    from coeff_zero_state_pair (G := c.gaugeData) _ β α _ _]
  refine congrArg (hbarMonomial · (-1)) ((congrArg (-Complex.I * ·) (sum_ends β α fun z z' =>
    (stepAffine 0 0 0 (endMap z, endMap z') : ℂ))).trans ?_)
  simp [stepAffine, endMap]

/-- **The state on `𝔸` at the left and `𝔹` at the right is `-i/ħ` times their values.** -/
theorem coeff_segmentState_pair :
    PowerSeries.coeff 0 (segmentState c [segmentField c true α, segmentField c false β]) =
      hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
        (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) := by
  have h := (segmentState_mem c).2.2 [] [] (segmentField c true α) (segmentField c false β)
  rw [List.nil_append, List.nil_append] at h
  rw [h, show koszulSign StateRing ((c.gaugeData.variables Unit).degree (segmentField c true α).1)
      ((c.gaugeData.variables Unit).degree (segmentField c false β).1) = -1 from by
    show (((((1 : ℤ) * -1).negOnePow : ℤˣ) : ℤ) : StateRing) = -1
    norm_num [Int.negOnePow_one, Int.negOnePow_neg],
    neg_one_mul, map_neg, coeff_segmentState_pair' c β α]
  simp only [hbarMonomial, ← neg_mul, ← map_neg]
  congr 2
  ring

/-- One field gives zero. -/
theorem segmentState_single (inA : Bool)
    (γ : sideForms 0 (interval leftEnd).N (bif inA then leftEnd else leftEndᶜ) 0) :
    segmentState c [segmentField c inA γ] = 0 := by
  refine PowerSeries.ext fun K => ?_
  rcases K with _ | K
  · exact (coeff_zero_state_single (G := c.gaugeData) _ _ _ inA γ).trans (map_zero _).symm
  · exact (coeff_feynmanState_succ _ _ _ _ _ K).trans (map_zero _).symm

end QuantisationTheory.BVBFV.SegmentGluing

end
