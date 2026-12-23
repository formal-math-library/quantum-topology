import Canon.Lemmas.WFoam.SKTG.Opened
import Canon.Lemmas.WFoam.SKTG.TwistValue
import Canon.Lemmas.WFoam.Translate.CompatibleEquations
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The opened values of the twisted bubbles

For a solution of the twist equation the value on a twisted bubble is `exp (± t / 2)` on its
middle edges, `t` the two arrows between them.

## Main results

* `WFoamB.SKTG.openedValue_twistDiagram`.
-/

open GradedCompletion (component exp ofHomogeneous)
open KV KV.Ass

namespace WFoamB

open WFoamB.Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf StrandWords

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The chord between two strands is symmetric. -/
theorem placeSeries_swap_chordArrows :
    placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide)
        (ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1)) =
      ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_placeSeries, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · show placeHom K _ _ (ArrowAlgebra.of K (StrandDiagram.arrow 0 1) +
      ArrowAlgebra.of K (StrandDiagram.arrow 1 0)) = ArrowAlgebra.of K _ + ArrowAlgebra.of K _
    rw [map_add, placeHom_of, placeHom_of, add_comm,
      show (StrandDiagram.arrow (1 : Fin 2) 0).reword (collect ![1, 0]) =
        StrandDiagram.arrow 0 1 by decide,
      show (StrandDiagram.arrow (0 : Fin 2) 1).reword (collect ![1, 0]) =
        StrandDiagram.arrow 1 0 by decide]
  · exact map_zero _

/-- **The opened value of a twisted bubble.** -/
theorem openedValue_twistDiagram {V : Series K 2} (hV : IsVertexSeries V) {u : tder K 2}
    (hu : IsVertexTangentialAut V u) (htw : IsTwistSolution u) (C : Series K 1) (up : Bool)
    (k : ℕ) :
    openedValue K (BoxValues.standard (fun _ => V) C) (twistDiagram up) k =
      toOpened K (fillSeries K true twistFrame (exp ((if up then (1 / 2 : K) else -(1 / 2)) •
        ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1))) k) := by
  rw [openedValue, openLoops_of_loops_eq_nil (by cases up <;> decide)]
  refine congrArg (toOpened K) (congrFun ?_ k)
  have h := (isTwistSolution_iff_series hu hV.unitary).1 htw
  cases up
  · simp only [Bool.false_eq_true, if_false]
    refine value_toFoam_twistDiagram_mirror true hV C ?_ ?_ h
    · rw [show placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide)
          (exp ((1 / 2 : K) • ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1))) =
            exp (placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide)
              ((1 / 2 : K) • ofHomogeneous (degreePart K 2) 1 (chordArrows K 0 1))) from
          GradedCompletion.map_exp _ _ _, map_smul, placeSeries_swap_chordArrows]
    · rw [← GradedCompletion.exp_add, ← add_smul, add_neg_cancel, zero_smul,
        GradedCompletion.exp_zero]
      · rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]
      · rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]
      · exact ((Commute.refl _).smul_left _).smul_right _
  · simp only [if_true]
    exact (value_toFoam_twistDiagram_eq_iff true hV C _).2 h

end SKTG

end WFoamB
