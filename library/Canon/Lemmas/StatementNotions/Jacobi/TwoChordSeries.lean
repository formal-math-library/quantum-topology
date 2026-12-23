/-
The series whose only term is a diagram of two chords.
-/
import Canon.Lemmas.StatementNotions.Jacobi.StrutBubble

/-!
# Two chords on the circle

The series concentrated in degree two at the circle with two isolated chords: the least series on
which a change of coefficients is seen above the degree of the framing.

## Main results

* `StatementNotions.TwoChordSeries.vertexFree_component`: its term of degree two is not zero, being
  sent to `1` by the functional of four legs and no trivalent vertex.
-/

noncomputable section

namespace StatementNotions.TwoChordSeries

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- The word of two isolated chords is a code. -/
theorem isCode_twoChords : ChordDiagram.IsCode fun _ : Fin 1 => [0, 0, 1, 1] := by
  decide

/-- The series whose only term is the class of two isolated chords. -/
def twoChordSeries : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  GradedCompletion.ofHomogeneous _ 2
    ⟨ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ isCode_twoChords)),
      ofChordSpace_mem_degreePart k 2 _ (by
        have hord : (ChordDiagram.OnCircles.mk _ isCode_twoChords).order = 2 := by decide
        have hmem := ChordDiagram.Space.of_mem_degree k
          (ChordDiagram.OnCircles.mk _ isCode_twoChords)
        rwa [hord] at hmem)⟩

/-- The term of degree two is the class of the diagram of two chords. -/
theorem component_two :
    GradedCompletion.component _ 2 (twoChordSeries k) =
      of k (fun _ : Unit => SiteKind.circle)
        (ofChordDiagram (ChordDiagram.OnCircles.mk _ isCode_twoChords)) :=
  (GradedCompletion.component_ofHomogeneous_self _ _).trans (ofChordSpace_of k _)

/-- The functional of four legs and no trivalent vertex takes the value one on the series. -/
theorem vertexFree_component :
    vertexFree k (fun _ : Unit => SiteKind.circle) 4
      (GradedCompletion.component _ 2 (twoChordSeries k)) = 1 := by
  rw [component_two, vertexFree_of, if_pos (by decide)]

end StatementNotions.TwoChordSeries

end
