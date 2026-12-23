/-
The series of one chord.
-/
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.OfChordSpace

/-!
# The series of one chord

The series on one circle whose only term is the class of the diagram with one chord.

## Main definitions

* `StatementNotions.StrutBubble.oneChordSeries`: the series.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

namespace StatementNotions.StrutBubble

/-- The word of one chord is a code. -/
theorem isCode_oneChord :
    ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun _ : Fin (2 * 1) => ((0 : Fin 1) : ℕ) := by
  decide

/-- The series whose only term is the class of one chord. -/
def oneChordSeries : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  GradedCompletion.ofHomogeneous _ 1
    ⟨ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ isCode_oneChord)),
      ofChordSpace_mem_degreePart k 1 _ (by
        have hord : (ChordDiagram.OnCircles.mk _ isCode_oneChord).order = 1 := by decide
        have hmem := ChordDiagram.Space.of_mem_degree k
          (ChordDiagram.OnCircles.mk _ isCode_oneChord)
        rwa [hord] at hmem)⟩

/-- The term of degree one of the series of one chord is the class of the chord. -/
theorem component_one_oneChordSeries :
    GradedCompletion.component _ 1 (oneChordSeries k) =
      of k (fun _ : Unit => SiteKind.circle)
        (ofChordDiagram (ChordDiagram.OnCircles.mk _ isCode_oneChord)) :=
  (GradedCompletion.component_ofHomogeneous_self _ _).trans (ofChordSpace_of k _)

end StatementNotions.StrutBubble

end
