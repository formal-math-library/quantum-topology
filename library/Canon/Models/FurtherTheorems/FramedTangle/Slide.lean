/-
Projectors slide past the crossings of tangle diagrams.
-/
import Canon.FurtherTheorems.FramedTangle
import Canon.Models.FurtherTheorems.FramedTangle.Boxes

/-!
# Projector isotopy

Up to homotopy equivalence the complex of a tangle diagram with projectors does not change when a
projector slides along its strand past a crossing.

## Main results

* `FurtherTheorems.FramedTangle.nonempty_homotopyEquiv_of_slide`: a projector slides past a crossing.
-/

open BarNatan CategoryTheory FurtherTheory.ColouredLink

namespace FurtherTheorems.FramedTangle

/-- **A projector slides past a crossing** of a tangle diagram. -/
theorem nonempty_homotopyEquiv_of_slide {R : Type} [CommRing R] {c : ComplexShape ℤ}
    (hc : StepsByOne c) {m : ℕ} {s : List Bool} {D D' : ProjectorDiagram s} (h : D.Slide D') :
    Nonempty (HomotopyEquiv (D.complex R m hc).obj (D'.complex R m hc).obj) := by
  obtain @⟨T, j, k, ⟨x, p, hj, hk⟩, S, -, -⟩ := h
  have hP := isCategorifiedProjector_categorifiedProjector R hc m
  have hb := T.isParallel_boxArc.isCut
  have hX := boundedAbove_readAlong_cabledCrossing R hc m
  have key : ∀ (S : Set T.ArcBox) (Ω : ∀ i, HomologicalComplex
      (Mat_ (ShiftedDotted R (T.colouredSizes m i))) c) (hΩ : ∀ i, boundedAbove (Ω i)),
      Ω = fillBoxes (fun i => readAlong hc (cabledCrossing R m (T.oddOver i)))
        (projectorsOn m (categorifiedProjector R hc m) S) →
      Nonempty ((T.colouredArcs m).aboveComplexOp (T.isDrawable_colouredArcs m) hc Ω hΩ ≅
        boxesComplex hc hb T.isRegions.1 (fun i => hX (T.oddOver i))
          (boundedAbove_projectorsOn hP.boundedAbove S) Finset.univ) := by
    rintro S _ _ rfl
    exact nonempty_boxesComplex_univ_iso hc hb _ _ _ (T.isDrawable_colouredArcs m)
  obtain ⟨i₁⟩ := key (insert j S) (ProjectorDiagram.holes R m hc ⟨T, _⟩)
    (ProjectorDiagram.boundedAbove_holes R m hc ⟨T, _⟩) (funext (by rintro (i | j) <;> rfl))
  obtain ⟨i₂⟩ := key (insert k S) (ProjectorDiagram.holes R m hc ⟨T, _⟩)
    (ProjectorDiagram.boundedAbove_holes R m hc ⟨T, _⟩) (funext (by rintro (i | j) <;> rfl))
  obtain ⟨e⟩ := nonempty_homotopyEquiv_boxesComplex_slide hc hb T.isRegions.1 hP hX
    (absorbs_cabledCrossing hc hP) T.oddOver (Finset.mem_univ j) (Finset.mem_univ k) hj hk
    (T.arcs.pair_pair _) rfl S
  exact nonempty_homotopyEquiv_shiftedComplex _ _ hc
    ⟨(HomotopyEquiv.ofIso i₁).trans (e.trans (HomotopyEquiv.ofIso i₂.symm))⟩

end FurtherTheorems.FramedTangle
