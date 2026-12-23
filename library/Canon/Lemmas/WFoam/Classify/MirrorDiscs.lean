import Canon.Lemmas.WFoam.Classify.Correspondence
import Canon.Lemmas.WFoam.Eval.UnzipAt

/-!
# Disc unzips at negative vertices in place of the positive ones

Theorem 4.23 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, takes
disc unzip at a vertex of one type. With the other type the same solutions are met: the cap
equation at a negative vertex is the one of the conjugate cap series, so a solution with Duflo
function `a(x)` gives an expansion with the Duflo function `a(-x)` on the cap.

## Main results

* `WFoamB.exists_isHomomorphicExpansionOn_negativeDiscs`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **The mirror choice of discs gives the same solutions, with `a(-x)` for `a(x)`**: every
solution with Duflo function `a` has a group-like, v-small expansion that commutes with all wiring
diagrams, switches and deletions, the unzips other than disc unzips at positive vertices and
wenjugation away from caps, with that derivation and the Duflo function `a(-x)`. -/
theorem exists_isHomomorphicExpansionOn_negativeDiscs
    {L : tder K 2} (hL : IsSolution L) {a : PowerSeries K} (ha : IsDufloFunction L a) :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K
        {β | (∀ s, β = Sum.inr (Sum.inr (), s) → IsCapFree s) ∧
          ∀ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) →
            ∀ (d : Diagram Bool) (v c : ℕ) (w : List Mark), s.1 = Quot.mk _ d → d.Valid →
              Mark.wen ∉ d.marks → ε = End.leg v 0 →
              ((End.leg v 0, w, End.cap c) ∈ d.strands ∨
                (End.cap c, w, End.leg v 0) ∈ d.strands) →
              d.vertices.getD v true = false} Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        Corresponds K true Z (L, PowerSeries.evalNegHom a) := by
  obtain ⟨D, b, hD, hV, hC⟩ := exists_isVertexSeries_of_isDufloFunction hL ha
  obtain ⟨V₁, hV₁, -, hC₁⟩ := exists_isCapSeries_conjugate hL ha
  obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [StrandWords.treeSeries_coe] at e
  set V := exp (wheelsOfTr b + upper D 0)
  set g := evalSeries ((2 : K)⁻¹ • PowerSeries.evalNegHom a) (Ass.gen (0 : Fin 1))
  set C := exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1))))) with hCd
  set C' := tailSignSeries K (fun _ => true) C
  have hC' : C' = exp (wheelsOfTr (tr.mk g)) := tailSignSeries_capExp a
  have hCC : tailSignSeries K (fun _ => true) C' = C := tailSignSeries_tailSignSeries _ _
  have hp : IsConjugatePair V V₁ C := ⟨hV, hV₁, hC, hC₁⟩
  have hF := hp.isValueFamily_standardFamily
  have hX : BoxValues.standard (fun _ => V) C' ∈ standardFamily V V₁ C :=
    ⟨_, C', fun _ => Or.inl rfl, Or.inr rfl, rfl⟩
  have hF' : IsValueFamily (standardFamily V V₁ C') := by
    have : standardFamily V V₁ C' = standardFamily V V₁ C := by
      unfold standardFamily
      rw [hCC]
      simp only [or_comm]
      rfl
    exact this.symm ▸ hF
  have hc0 : component (degreePart K 1) 0 C' = 1 := hp.component_zero_of_mem (Or.inr rfl)
  obtain ⟨π, hπ, hsurj⟩ := exists_resolutionProjection_wTFo K
  refine ⟨foamValue (BoxValues.standard (fun _ => V) C'),
    ⟨⟨π, hπ, hF.isAExpansion_foamValue hX (fun _ => GradedCompletion.component_zero_exp _)
      component_one_crossingSeries hp.component_zero_vertex
      (fun w => component_zero_switchSeries _ hc0) π hπ hsurj⟩, fun β a hβ =>
      hF'.foamValue_standard_op β (fun ε s e d hd hw hs =>
        value_unzipAt_of_isCapSeries hV ε hd hw fun v c w hε hm => ?_)
        (fun s e => Or.inl (hβ.1 s e)) a⟩, ?_, ⟨b, D, hF.isVertexValue_foamValue hX⟩,
    V, g, hF.isVertexValue_foamValue hX, ⟨b', D, e, ?_⟩, ?_, fun k => ?_⟩
  · have ht : d.vertices.getD v true = false := by
      refine hβ.2 ε s e d v c w ?_ hd hw hε hm
      refine Eq.trans ?_ (mk_skeleton_eq_mk d hd)
      rw [← skeleton_unit_skeleton]
      exact hs.symm
    rw [ht, if_neg Bool.false_ne_true, hCC]
    exact hC
  · refine hF.isGroupLike_foamValue hX isGroupLike_crossingSeries
      (fun _ => GradedCompletion.component_zero_exp _) (fun v t b c => ?_)
      hp.component_zero_vertex (fun w => ?_) (fun w => component_zero_switchSeries _ hc0)
    · refine StrandWords.IsGroupLike.switchSeries ?_ _
      have hg : StrandWords.IsGroupLike V := e ▸
        (StrandWords.isGroupLike_exp_wheelSum b').mul (StrandWords.isGroupLike_exp_upper D 0)
      split_ifs
      exacts [hg, hg.tailSignSeries _]
    · exact ((StrandWords.isGroupLike_exp_wheelSum _).tailSignSeries _).switchSeries _
  · rw [hD, tanExp_ins_swap_ins_swap]
  · rw [← hC']
    exact hF.isPlacedOnStrands_capValue_foamValue hX
  · rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)]

end WFoamB
