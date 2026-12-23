/-
The gl_N foam homology is a link invariant.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceBraidlikeForms
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceOfMoves
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPair
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdWord
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode

/-!
# Invariance of foam link homology

Codes that differ by a renaming give equivalent complexes, and so does every move of the basic
forms; every move reduces to these, and two diagrams of one link are joined by moves.

* `GlFoam.homotopyEquivalent_of_reidemeisterMove_proved`.
-/

open Diagram
open scoped Manifold ContDiff

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

-- With these imports `EuclideanSpace` would otherwise find another chart than the statements do.
attribute [local instance 2000] chartedSpaceSelf

/-- **Foam state spaces give a link homology**, proved.

Route: Khovanov's Theorem 1 and Corollary 1, move by move as in his Section 5. The complex is
`GlFoam.DrawnDiagram.isComplex`. The curls are `GlFoam.gradedHomotopyEquivalent_of_first`,
splitting off the smoothed circle by dots, his Proposition 7
(`GlFoam.CurlMaps.exists_splitting_up`). The second moves, his Propositions 10 and 11, are
`GlFoam.gradedHomotopyEquivalent_of_secondParallel`, where the digon is taken apart by
`GlFoam.DrawnDiagram.IsParallelBigon.roundMap_involutive`, and
`GlFoam.gradedHomotopyEquivalent_of_secondAntiMove`, where the square of states is taken apart by
`GlFoam.BigonSquare.fst_total`; both contract to the diagram pulled straight. For the third move,
his Proposition 12, one case suffices, as he remarks
(`Diagram.PD.IsOrientedReidemeisterMove.orientedReidemeisterEquivalent_braidlike`), and it is
`GlFoam.DrawnDiagram.gradedHomotopyEquivalent_of_flips` with
`GlFoam.DrawnDiagram.IsBraidWord.hasMatchedCubes`. The corollary is
`GlFoam.invariant_of_isDiagramOf`, by Reidemeister's theorem on codes
(`Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`).
Departures: the moves are read on codes, so equal codes are compared first
(`GlFoam.gradedHomotopyEquivalent_of_isoCarrying`) and the other oriented forms are reduced to the
curls, the two second moves and the all-positive third move
(`GlFoam.gradedHomotopyEquivalent_of_forms`); both sides of that third move sit in one ambient
diagram with a bigon, where their cubes are matched through a computed local model of four
crossings; the signs of the steps are shown to square to one rather than computed. -/
theorem homotopyEquivalent_of_reidemeisterMove_proved (N : ℕ) (hN : 2 ≤ N) :
    (∀ D : DrawnDiagram, (∀ e, D.colour e = 1) →
      IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
        (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ)) ∧
    (∀ (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation)
      (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      Diagram.PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩ →
      DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' ∧
        DrawnDiagram.SpecialHomotopyEquivalent N ℤ ℤ D D') ∧
    ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      P.IsDiagramOf o L → P'.IsDiagramOf o' L →
      DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' ∧
        DrawnDiagram.SpecialHomotopyEquivalent N ℤ ℤ D D' ∧
        ∀ i j : ℤ, Nonempty (D.foamHomology N ℤ i j ≃ₗ[ℤ] D'.foamHomology N ℤ i j) ∧
          Nonempty (D.specialHomology N ℤ ℤ i j ≃ₗ[ℤ] D'.specialHomology N ℤ ℤ i j) :=
  have hcode := fun (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    hD hD' hP hP' hi => gradedHomotopyEquivalent_of_isoCarrying N (D := D) (D' := D') (P := P)
      (P' := P') (o := o) (o' := o') hD hD' hP hP' hi
  have hform := fun τ hτ => gradedHomotopyEquivalent_of_basicForm (τ := τ) hN
    (fun _ hDp _ _ b _ _ hga hlo hup =>
      (b.isBraidWord hga).hasMatchedCubes hDp N (DrawnDiagram.isPositive_three hlo hup)) hτ
  have hmove := fun (D D' : DrawnDiagram) (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) hD hD' hP hP' hm =>
    gradedHomotopyEquivalent_of_forms hcode hform (D := D) (D' := D') (P := P) (P' := P') (o := o)
      (o' := o') (τ := τ) hD hD' hP hP' hm
  ⟨fun D _ => D.isComplex N ℤ, fun D D' P P' o o' τ hD hD' hP hP' hm =>
    ⟨hmove D D' P P' o o' τ hD hD' hP hP' hm, (hmove D D' P P' o o' τ hD hD' hP hP' hm).special ℤ⟩,
    fun _ _ _ _ _ _ _ hD hD' hP hP' hL hL' =>
    invariant_of_isDiagramOf hcode hmove hD hD' hP hP' hL hL' ℤ⟩

end GlFoam
