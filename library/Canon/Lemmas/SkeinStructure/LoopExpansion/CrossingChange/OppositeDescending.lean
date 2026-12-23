/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Descending
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# The diagram from which crossings are changed

With rational coefficients the value at framing zero of a knot diagram is that of a diagram in
which only strands of opposite directions cross and which has kinds of crossings that draw the
unknot.

## Main results

* `SkeinStructure.LoopExpansion.exists_opposite_descending`: that diagram.
-/

open scoped Manifold
open Kontsevich StrandChord GradedCompletion

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- At a crossing of a word with only opposite crossings the two strands above it are opposite. -/
theorem isUp_ne_above_of_hasOppositeCrossings {k : ℕ} {D : ParenthesizedDiagram k}
    (hD : HasOppositeCrossings D.slabWord) {j : ℕ} {pos : Bool} {t : FreeMagma Unit} {i : ℕ}
    (hi : i < t.length) (hl : D.levels[j]? = some (.crossing pos t i (hi := hi))) :
    D.isUp (j, i) ≠ D.isUp (j, i + 1) := by
  obtain ⟨hj, hl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨-, -, hthru, -, -⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  have hw := (Level.Shape.width_crossing pos t i hi).1
  rw [hl] at hthru
  have h0 := hthru i (by omega) id
  have h1 := hthru (i + 1) (by omega) id
  simp [Level.Shape.thru] at h0 h1
  have h := isUp_ne_of_hasOppositeCrossings hD hj hl
  simp only [ParenthesizedDiagram.isUp, List.getD_eq_getElem?_getD] at h h0 h1 ⊢
  rw [← h0, ← h1, h]
  simp

/-- **The diagram from which crossings are changed.** -/
theorem exists_opposite_descending {D₀ : ParenthesizedDiagram 1}
    {L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hD₀ : D₀.Presents L₀) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    ∃ (D : ParenthesizedDiagram 1) (b : ℕ → Bool) (T : TangleB 0 1),
      (∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
        D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1)) ∧
      (withPos D b).Draws T ∧ (circleLink3 T).IsotopicB Knot.unknot ∧
      zeroFramedValue D Φ = zeroFramedValue D₀ Φ := by
  obtain ⟨D, hD, hopp⟩ := exists_presents_hasOppositeCrossings L₀
  obtain ⟨-, T₀, L', hT₀, -, -⟩ := id hD
  obtain ⟨b, T, hb, -, -, -, hunknot⟩ := exists_draws_withPos_unknot hT₀
  exact ⟨D, b, T, fun j pos t i hi hl => isUp_ne_above_of_hasOppositeCrossings hopp hi hl, hb,
    hunknot, zeroFramedValue_eq_of_isotopicB hD hD₀ (Knot.Link.IsotopicB.refl _) hΦ h1 hc⟩

end SkeinStructure.LoopExpansion

end
