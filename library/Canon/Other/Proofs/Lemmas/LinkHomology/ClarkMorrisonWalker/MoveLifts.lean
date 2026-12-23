import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CyclicThirdValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FirstMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorCyclicValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorInverseValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorStraightValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepLifts

/-!
# Maps of moves are lifts up to units with value one

Between coloured comparisons whose colours a Reidemeister move keeps, every map of the move is a
lift up to a unit of a formal one, and between the oriented resolutions it has value one.

## Main results

* `ClarkMorrisonWalker.hasValueOne_one`, `ClarkMorrisonWalker.hasValueOne_two`;
* `ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}

/-- Every map of a first move has value one. -/
theorem hasValueOne_one {M : ReidemeisterOneData D D'}
    (hφ : (ReidemeisterMove.one M).IsDisorientedMoveMap φ) : HasValueOne φ :=
  homColour_eq_one_of_one hφ (isOrientedState_orientedState D) (isOrientedState_orientedState D')

/-- Every map of a second move has value one. -/
theorem hasValueOne_two {M : ReidemeisterTwoData D D'}
    (hφ : (ReidemeisterMove.two M).IsDisorientedMoveMap φ) : HasValueOne φ :=
  homColour_eq_one_of_two hφ (isOrientedState_orientedState D) (isOrientedState_orientedState D')

/-- Having value one is invariant under homotopy between drawn diagrams. -/
theorem hasValueOne_of_homotopy
    {κ : ∀ X : DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ X : DrawnDiagram, (∀ B, (κ X).IsColouredAt (windingColour X) B) ∧
      (κ X).IsTwistedAt (ofLinkDiagram X.diagram).orientedLayer.1 (windingCycle X).colour)
    {X Y : DrawnDiagram} {h : IsSquareZero GaussianInt gaussianUnitI X.diagram}
    {h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram}
    {φ φ' : disorientedComplex X.diagram h ⟶ disorientedComplex Y.diagram h'}
    (H : Homotopy φ φ') (hone : HasValueOne φ') : HasValueOne φ :=
  haveI : IsEmpty (disorientedSmoothing X.diagram (windingCycle X).index.1).Mark :=
    isEmpty_mark_orientedLayer
  haveI : IsEmpty (disorientedSmoothing Y.diagram (windingCycle Y).index.1).Mark :=
    isEmpty_mark_orientedLayer
  (FormalComparison.homColour_eq_of_homotopy (a := windingCycle X) (a' := windingCycle Y)
    (hκ X).2 (hκ Y).2 H).trans hone

/-- **Maps of moves that keep the winding colour are lifts up to units with value one.** -/
theorem exists_isLiftUpToUnit_and_hasValueOne
    {κ : ∀ X : DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ X : DrawnDiagram, (∀ B, (κ X).IsColouredAt (windingColour X) B) ∧
      (κ X).IsTwistedAt (ofLinkDiagram X.diagram).orientedLayer.1 (windingCycle X).colour)
    (X Y : DrawnDiagram) (h : IsSquareZero GaussianInt gaussianUnitI X.diagram)
    (h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
    (m : ReidemeisterMove X.diagram Y.diagram)
    (hkeep : m.KeepsColours (windingColour X) (windingColour Y))
    (φ : disorientedComplex X.diagram h ⟶ disorientedComplex Y.diagram h')
    (hφ : m.IsDisorientedMoveMap φ) :
    (∃ φ₀, m.IsFormalMoveMap GaussianInt X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram φ₀ ∧ (κ X).IsLiftUpToUnit (κ Y) φ₀ φ) ∧
      HasValueOne φ := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have hk := isCanonicalColour_windingColour X
  have hk' := isCanonicalColour_windingColour Y
  cases m with
  | one M =>
    exact ⟨exists_isLiftUpToUnit_one M hω (hκ X).1 (hκ Y).1 hk hk' hkeep hφ,
      hasValueOne_one hφ⟩
  | two M =>
    exact ⟨exists_isLiftUpToUnit_two M (fun c hc => by simpa using hc) hω (hκ X).1 (hκ Y).1 hk hk'
      hkeep hφ, hasValueOne_two hφ⟩
  | three M =>
    refine ⟨exists_isLiftUpToUnit_three hω (hκ X).1 (hκ Y).1 hk hk' M hkeep hφ, ?_⟩
    obtain ⟨-, φ', ⟨H⟩, hφ⟩ := hφ
    refine hasValueOne_of_homotopy hκ H ?_
    cases hc : X.diagram.isPositive M.crossingC
    · exact homColour_eq_one_of_three hc hφ (isOrientedState_orientedState _)
        (isOrientedState_orientedState _)
    · cases hA : X.diagram.isPositive M.crossingA
      · exact homColour_eq_one_of_three_of_straight hc hA hk hφ (isOrientedState_orientedState _)
          (isOrientedState_orientedState _)
      · exact homColour_eq_one_of_three_of_cyclic hc hA hφ (isOrientedState_orientedState _)
          (isOrientedState_orientedState _)
  | mirrorThree M =>
    refine ⟨exists_isLiftUpToUnit_mirrorThree hω (hκ X).1 (hκ Y).1 hk hk' M hkeep hφ, ?_⟩
    obtain ⟨-, φ', ⟨H⟩, hφ⟩ := hφ
    refine hasValueOne_of_homotopy hκ H ?_
    cases hc : X.diagram.isPositive M.crossingC
    · refine hasValueOne_mirrorThree_of_projections (hκ X).1 (hκ Y).1 hk hk' (hκ X).2 (hκ Y).2
        hkeep hφ ?_
      cases hA : X.diagram.isPositive M.crossingA
      · exact hasValueOne_of_projections_of_cyclic (M := M) hc hA
      · exact hasValueOne_of_projections_of_straight (M := M) hc hA hk
    · exact homColour_eq_one_of_mirrorThree hc hφ (isOrientedState_orientedState _)
        (isOrientedState_orientedState _)

end Canon.ClarkMorrisonWalker

end
