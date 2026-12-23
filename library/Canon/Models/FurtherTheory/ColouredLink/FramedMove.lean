/-
Coloured complexes under the moves of framed tangles, in either direction of the differentials.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BaseMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleInvariance
import Canon.Models.FurtherTheory.ColouredLink.LinkComplex
import Canon.Models.FurtherTheory.ColouredLink.MirrorMove

/-!
# Coloured complexes under the moves of framed tangles

The coloured complex with rising differentials does not change, up to homotopy equivalence, under
Reidemeister moves that keep the writhe.  That with falling differentials is the dual of the complex
of the mirror image, so it does not change either.  For tangles without ends this is the invariance
of the coloured complexes of framed links.

## Main results

* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_projectorComplex_of_step`: tangles.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_shiftedLinkComplex_of_step`: links.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan CategoryTheory CobordismDual Diagram Diagram.PD OrientedTangleDiagram

variable (R : Type) [CommRing R] {sh : ComplexShape ℤ} (m : ℕ)

/-- **The complex of a framed tangle with projectors**: a Reidemeister move that keeps the writhe does
not change it up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_projectorComplex_of_step (hc : StepsByOne sh)
    {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : T.Iso T' ∨ RMove T T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (projectorComplex R T m hc) (projectorComplex R T' m hc)) := by
  -- rising differentials
  have up : ∀ (hu : StepsByOne (ComplexShape.up ℤ)) {T T' : OrientedTangleDiagram s},
      (T.Iso T' ∨ RMove T T' ∧
        (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) →
      Nonempty (HomotopyEquiv (projectorComplex R T m hu)
        (projectorComplex R T' m hu)) := fun hu T T' h => by
    have hP := isCategorifiedProjector_categorifiedProjector R hu m
    have hP' : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧
        Nonempty (HomotopyEquiv (categorifiedProjector R hu m) Q) :=
      ⟨_, hP, ⟨HomotopyEquiv.refl _⟩⟩
    rw [projectorComplex, projectorComplex, T.boxedTangleComplexAlong_up,
      T'.boxedTangleComplexAlong_up]
    exact nonempty_homotopyEquiv_boxedTangleComplex_of_step _ _ hP' hP'
      (nonempty_homotopyEquiv_bigon _ hP') (nonempty_homotopyEquiv_triangle _ hP') h
  rcases hc with rfl | rfl
  · exact up _ h
  · have hu : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
    have h' : (mirror T).Iso (mirror T') ∨ RMove (mirror T) (mirror T') ∧
        ((mirror T).numPositive : ℤ) - (mirror T).numNegative =
          (mirror T').numPositive - (mirror T').numNegative :=
      h.imp iso_mirror fun h => ⟨rMove_mirror h.1, by
        simp only [numPositive_mirror, numNegative_mirror]
        omega⟩
    obtain ⟨f⟩ := up hu h'
    obtain ⟨e⟩ := nonempty_homotopyEquiv_dualComplex_mirror (R := R) T hu (Or.inr rfl) m
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_dualComplex_mirror (R := R) T' hu (Or.inr rfl) m
    exact ⟨(e.trans (dualHomotopyEquiv f.symm)).trans e'.symm⟩

variable {m}

/-- **The coloured complex of a framed link**: a Reidemeister move that keeps the writhe does not
change it up to homotopy equivalence, wherever the projectors stand. -/
theorem nonempty_homotopyEquiv_shiftedLinkComplex_of_step (hm : 0 < m) (hc : StepsByOne sh)
    {T T' : OrientedTangleDiagram []}
    (h : T.Iso T' ∨ RMove T T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative)
    {k k' : ℕ} (e : (toPD T).Component ≃ Fin k) (e' : (toPD T').Component ≃ Fin k')
    (cut : (toPD T).CutPoints (toOrientation T)) (cut' : (toPD T').CutPoints (toOrientation T')) :
    Nonempty (HomotopyEquiv (shiftedLinkComplex R e hm cut hc)
      (shiftedLinkComplex R e' hm cut' hc)) := by
  obtain ⟨f⟩ := nonempty_homotopyEquiv_projectorComplex R T hm e cut hc
  obtain ⟨f'⟩ := nonempty_homotopyEquiv_projectorComplex R T' hm e' cut' hc
  obtain ⟨g⟩ := (nonempty_homotopyEquiv_rec (Nat.zero_mul m)).2
    (nonempty_homotopyEquiv_projectorComplex_of_step R m hc h)
  exact ⟨(f.symm.trans g).trans f'⟩

end ColouredLink

end FurtherTheory
