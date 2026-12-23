/-
The series of the strut and the bubble, and its substitution on one chord.
-/
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.StatementNotions.Jacobi.ChordClosure
import Canon.Lemmas.StatementNotions.Jacobi.OneChordSeries

/-!
# The strut with a bubble, on one chord

The series `s + w₂` of the strut and the bubble, and the series of one chord, are the smallest
data on which a substitution for chords is seen.

## Main results

* `StatementNotions.StrutBubble.component_two_oneChord`: a substitution of `r (s + w₂)` adds `r`
  times the bubbled chord to the chord.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- A multiple of a two-legged series is two-legged. -/
theorem StatementNotions.isTwoLegged_smul
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) (r : k) : IsTwoLegged k (r • β) := fun d => by
  rw [map_smul]
  exact Submodule.smul_mem _ r (hβ d)

namespace StatementNotions.StrutBubble

/-- The series `s + w₂` of the strut and the bubble. -/
def strutBubble : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  openStrut k + GradedCompletion.ofHomogeneous _ 2 ⟨wheel k 2, wheel_mem_degreePart k 2⟩

/-- The terms of the series: the strut in degree one and the bubble in degree two. -/
theorem component_strutBubble (d : ℕ) :
    GradedCompletion.component _ d (strutBubble k) =
      (if d = 1 then of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut else 0) +
        if d = 2 then wheel k 2 else 0 := by
  rw [strutBubble, map_add, component_openStrut, GradedCompletion.component_ofHomogeneous]

/-- The series is two-legged. -/
theorem isTwoLegged_strutBubble : IsTwoLegged k (strutBubble k) := fun d => by
  rw [component_strutBubble]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs with h
  · subst h
    exact Submodule.subset_span ⟨SmallDiagram.strut, SmallDiagram.connected_strut, rfl, rfl, rfl⟩
  · exact Submodule.zero_mem _
  · subst h
    exact Submodule.subset_span ⟨wheelDiagram 2, wheelGraph_connected 1, rfl, rfl, rfl⟩
  · exact Submodule.zero_mem _

/-- **One chord**: a substitution of `r (s + w₂)` gives in degree two `r` times the bubbled
chord. -/
theorem component_two_oneChord {r : k} {Φ}
    (h : IsPerChordSubstitution k (r • strutBubble k) Φ) :
    GradedCompletion.component _ 2 (Φ (oneChordSeries k)) =
      r • of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) := by
  rw [h.2 1 (fun _ => 0) isCode_oneChord (oneChordSeries k)
      (GradedCompletion.component_ofHomogeneous_self _ _)
      (fun d hd => by rw [oneChordSeries, GradedCompletion.component_ofHomogeneous, if_neg hd]) 2,
    substitutedChords_chord (isTwoLegged_smul k (isTwoLegged_strutBubble k) r), map_smul, map_smul,
    component_strutBubble, if_neg (by decide), if_pos rfl, zero_add]
  exact congrArg (r • ·) (symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht) (wheelDiagram 2) le_rfl)

end StatementNotions.StrutBubble

end
