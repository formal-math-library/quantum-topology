/-
The places and the number of the projectors do not matter for the complex of a coloured diagram.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.FurtherNotions.CutCable.AnyMarks
import Canon.Models.FurtherTheory.CutCable.Mirror

/-!
# Coloured complexes and marked points

The complex of a diagram with a colour on each component has projectors at marked points.  All
collections of marked points, with at least one on each component, give the same complex up to
homotopy equivalence.  With falling differentials this is seen on the dual complexes, which have
rising ones.

## Main results

* `FurtherNotions.CutCable.nonempty_homotopyEquiv_colouredComplex_marks`: the places and the number of
  the projectors do not matter.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD FurtherTheory.CobordismDual
  FurtherTheory.CutCable

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ}
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) {R : Type} [CommRing R]

noncomputable section

variable (R) in
/-- The projectors with rising differentials. -/
def risingProjector (w : ℕ) : BddTangleComplex R w :=
  ⟨categorifiedProjector R (Or.inl rfl) w, boundedAbove_categorifiedProjector R _ w⟩

variable (Ω : Σ (r : ℕ) (l : Fin r → ℕ), MarkedPoints o (colourMult e n) l)

/-- With rising differentials the coloured complex is that of the marked points. -/
theorem colouredComplex_up_marks (hc : StepsByOne (ComplexShape.up ℤ)) :
    colouredComplex R e n hn cut hc Ω =
      markedComplex Ω.2.2 P.oddOver fun j => risingProjector R (Ω.2.1 j) := by
  have key : ∀ (d : ℤ) (hd : (ComplexShape.up ℤ).Rel 0 d) X (hX : ∀ i, boundedAbove (X i)),
      X = cableHoles R (P.cable (colourMult e n)) Ω.2.1 hd
        (fun j => categorifiedProjector R hc (Ω.2.1 j)) →
      ((cutCable e n).1 Ω.2.2).aboveComplexOp (isDrawable Ω.2.2) hc X hX =
        markedComplex Ω.2.2 P.oddOver fun j => risingProjector R (Ω.2.1 j) := by
    intro d hd X hX h
    obtain rfl : d = 1 := by simpa using hd.symm
    obtain rfl : X = boxedFill (crossingsOf R (colourMult e n) P.oddOver)
        fun j => risingProjector R (Ω.2.1 j) := h.trans (funext fun
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl)
    rfl
  exact key _ _ _ _ rfl

/-- With falling differentials its dual is that of the diagram with all crossings changed, moved
down by one for each crossing of the cable. -/
theorem nonempty_dualComplex_colouredComplex (hc : StepsByOne (ComplexShape.down ℤ)) :
    Nonempty (HomotopyEquiv
      (dualComplex (colouredComplex R e n hn cut hc Ω) : CochainComplex _ ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R 0 (-(P.cable (colourMult e n)).numCrossings))
        (-(P.cable (colourMult e n)).numCrossings) (Or.inl rfl)
        (markedComplex Ω.2.2 (fun x => !P.oddOver x) fun j => risingProjector R (Ω.2.1 j)))) := by
  let D := (cutCable e n).1 Ω.2.2
  have hD : D.IsDrawable := isDrawable Ω.2.2
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  let X := cableHoles R (P.cable (colourMult e n)) Ω.2.1 (rel_next_of_stepsByOne hc 0)
    fun j => categorifiedProjector R hc (Ω.2.1 j)
  have hX : ∀ x, boundedAbove (X x) := boundedAbove_cableHoles R _ Ω.2.1 _ fun j =>
    boundedAbove_categorifiedProjector R hc (Ω.2.1 j)
  let Y := boxedFill (crossingsOf R (colourMult e n) fun x => !P.oddOver x)
    fun j => risingProjector R (Ω.2.1 j)
  have hY : ∀ x, boundedAbove (Y x) := boundedAbove_boxedFill (boundedAbove_crossingsOf _) _
  let σ := holeShift (P.cable (colourMult e n)).numCrossings Ω.1
  obtain ⟨e₂⟩ := nonempty_dualComplex_aboveComplexOp_iso D hD hc (Or.inl rfl) X hX
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_boundedAboveOperation
    (fun x => boundedAbove_dualComplex (hX x))
    (fun x => boundedAbove_shiftedComplex (ShiftedDotted.shiftBy R _ (σ x)) (σ x) (Or.inl rfl)
      (hY x)) hF (Or.inl rfl) (by
        rintro (i | j)
        · have h := nonempty_dualComplex_crossingHole_iso (R := R)
            (!(P.cable (colourMult e n)).oddOver i) (rel_next_of_stepsByOne hc 0)
            (show (ComplexShape.up ℤ).Rel 0 1 by simp)
          rw [Bool.not_not] at h
          obtain ⟨f⟩ := h
          exact ⟨HomotopyEquiv.ofIso f⟩
        · obtain ⟨f⟩ := nonempty_homotopyEquiv_dualComplex_categorifiedProjector (R := R) hc
            (Or.inl rfl) (Ω.2.1 j)
          obtain ⟨z⟩ := nonempty_shiftedComplex_zero (Ω.2.1 j + Ω.2.1 j) (Or.inl rfl)
            (risingProjector R (Ω.2.1 j)).1
          exact ⟨f.trans (HomotopyEquiv.ofIso z.symm)⟩)
  obtain ⟨e₄⟩ := nonempty_boundedAboveOperation_shift
    (fun x => ShiftedDotted.shiftBy R (ArcDiagram.cutSizes (fun _ => 4) Ω.2.1 x) (σ x))
    (ShiftedDotted.shiftBy R 0 (∑ x, σ x)) (D.shiftedDotOpShiftIso hD σ) hF hF (Or.inl rfl) σ Y hY
  rw [← FurtherTheory.CutCable.sum_holeShift _ Ω.1]
  exact ⟨(HomotopyEquiv.ofIso e₂.symm).trans (e₃.trans (HomotopyEquiv.ofIso e₄))⟩

/-- **The projectors may sit anywhere**: any marked points, at least one on each component, give the
same coloured complex up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_colouredComplex_marks {c : ComplexShape ℤ} (hc : StepsByOne c)
    (Ω' : Σ (r : ℕ) (l : Fin r → ℕ), MarkedPoints o (colourMult e n) l) :
    Nonempty (HomotopyEquiv (colouredComplex R e n hn cut hc Ω)
      (colouredComplex R e n hn cut hc Ω')) := by
  have h := fun ov => nonempty_homotopyEquiv_markedComplex hn (C := risingProjector R)
    (fun w => ⟨_, isCategorifiedProjector_categorifiedProjector R (Or.inl rfl) w,
      ⟨HomotopyEquiv.refl _⟩⟩) ov Ω.2.2 Ω'.2.2
  rcases hc with rfl | rfl
  · have h := h P.oddOver
    rwa [← colouredComplex_up_marks hn cut Ω (Or.inl rfl),
      ← colouredComplex_up_marks hn cut Ω' (Or.inl rfl)] at h
  · have hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
    obtain ⟨E⟩ := nonempty_dualComplex_colouredComplex hn cut (R := R) Ω hd
    obtain ⟨E'⟩ := nonempty_dualComplex_colouredComplex hn cut (R := R) Ω' hd
    obtain ⟨F⟩ := nonempty_homotopyEquiv_shiftedComplex
      (ShiftedDotted.shiftBy R 0 (-(P.cable (colourMult e n)).numCrossings))
      (-(P.cable (colourMult e n)).numCrossings) (Or.inl rfl) (h fun x => !P.oddOver x)
    obtain ⟨d⟩ := nonempty_dualComplex_dualComplex_iso (colouredComplex R e n hn cut hd Ω)
    obtain ⟨d'⟩ := nonempty_dualComplex_dualComplex_iso (colouredComplex R e n hn cut hd Ω')
    exact ⟨((HomotopyEquiv.ofIso d.symm).trans (dualHomotopyEquiv
      (E'.trans (F.symm.trans E.symm)))).trans (HomotopyEquiv.ofIso d')⟩

end

end FurtherNotions.CutCable
