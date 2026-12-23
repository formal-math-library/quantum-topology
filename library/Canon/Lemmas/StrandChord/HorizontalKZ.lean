/-
The Knizhnik–Zamolodchikov associator in the completed algebra of horizontal chord diagrams on
three strands.
-/
import Canon.Lemmas.StrandChord.HorizontalPull
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.AssociatorPull

/-!
# The Knizhnik–Zamolodchikov associator as a series in horizontal chords

The Knizhnik–Zamolodchikov associator is a series in the chords `u₁₂` and `u₂₃` on three strands,
which join different strands, so that it is an element of the completed algebra of horizontal
chord diagrams on three strands.

## Main definitions

* `StrandChord.horizontalKZAssociator`: the associator as an element of the completed algebra of
  horizontal chord diagrams on three strands.

## Main results

* `StrandChord.toCompleted_horizontalKZAssociator`: in the completed algebra of all chord
  diagrams it is `StrandChord.kzAssociator`.
* `StrandChord.pull_horizontalKZAssociator_eq_one`: cabled so that one of its places gets no
  strand it is `1`.
-/

namespace StrandChord

open CompletedChordAlgebra

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ` as an element of the completed algebra of
horizontal chord diagrams on three strands: the value `Φ(u₁₂, u₂₃)` of the series `Φ(A, B)` at
the chord between the first two strands and the chord between the last two strands. -/
noncomputable def horizontalKZAssociator : CompletedHorizontalAlgebra ℂ (Fin 3) :=
  KohnoDrinfeld.phi
    ⟨ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
      ChordAlgebra.of_chord_mem_horizontalPart ℂ (by decide)⟩
    ⟨ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2),
      ChordAlgebra.of_chord_mem_horizontalPart ℂ (by decide)⟩

/-- In the completed algebra of all chord diagrams on three strands, the associator in
horizontal chords is the Knizhnik–Zamolodchikov associator. -/
theorem toCompleted_horizontalKZAssociator :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3) horizontalKZAssociator = kzAssociator := by
  refine GradedCompletion.ext fun d => ?_
  unfold horizontalKZAssociator KohnoDrinfeld.phi kzAssociator evalChords
  rw [CompletedHorizontalAlgebra.component_toCompleted, GradedCompletion.component_map,
    GradedCompletion.component_map]

/-- The associator begins with `1`. -/
theorem component_zero_horizontalKZAssociator :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 0
      horizontalKZAssociator = 1 :=
  KohnoDrinfeld.component_zero_phi _ _

/-- The associator has no term of degree one. -/
theorem component_one_horizontalKZAssociator :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1
      horizontalKZAssociator = 0 :=
  KohnoDrinfeld.component_one_phi _ _

/-- The term of degree two of the associator is `(u₁₂ u₂₃ - u₂₃ u₁₂) / 24`. -/
theorem component_two_horizontalKZAssociator :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2
        horizontalKZAssociator =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) :=
  KohnoDrinfeld.component_two_phi _ _

/-- The associator in horizontal chords, cabled so that one of its three places gets no strand,
is `1`. -/
theorem pull_horizontalKZAssociator_eq_one {κ : Type*} [DecidableEq κ] [Fintype κ]
    (f : κ → Option (Fin 3)) (j : Fin 3) (hj : ∀ c, f c ≠ some j) :
    CompletedHorizontalAlgebra.pull ℂ f horizontalKZAssociator = 1 := by
  apply CompletedHorizontalAlgebra.toCompleted_injective
  rw [CompletedHorizontalAlgebra.toCompleted_pull, toCompleted_horizontalKZAssociator,
    kzAssociator_isAssociator.pull_eq_one f j hj, map_one]

end StrandChord
