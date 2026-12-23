/-
The test of the coordinates of one step of the hierarchy.
-/
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CutBoundary
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Numbers
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.PieceTests
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Sides
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComponents

/-!
# The witness test

The test asks that the coordinates be numbers of flat discs with sides, of a connected surface
that is no sphere, that cuts no disc off the boundary, and whose rim passes the test of loops in
every component of the cut list.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.witnessTest`.

This file contains lemmas and their helpers only.
-/

open Set Function Topology Metric NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The test of the coordinates of a step. -/
def witnessTest (d : ℕ × List (List ℕ)) (l : List ℕ) : Bool :=
  (isNumberList d l && (hasEdgeSides d l && isConnectedFlat d l)) &&
    ((hasNoExactPiece (oldSides (cutList d l) (cutBoundaryPairs d l)) true &&
        hasNoExactPiece (newSides (cutList d l) (cutBoundaryPairs d l)) false) &&
      (componentsList (cutList d l)).all fun e => isPassingRim e (cutBoundaryPairs d l))

theorem computable_witnessTest : Computable₂ witnessTest := by
  have hc : Computable fun x : (ℕ × List (List ℕ)) × List ℕ => cutList x.1 x.2 :=
    primrec_cutList.to_comp.comp Computable.fst Computable.snd
  have hz : Computable fun x : (ℕ × List (List ℕ)) × List ℕ => cutBoundaryPairs x.1 x.2 :=
    primrec_cutBoundaryPairs.to_comp.comp Computable.fst Computable.snd
  have hnum := (Primrec.and.comp (primrec_isNumberList.comp Primrec.fst Primrec.snd)
    (Primrec.and.comp (primrec_hasEdgeSides.comp Primrec.fst Primrec.snd)
      (primrec_isConnectedFlat.comp Primrec.fst Primrec.snd))).to_comp
  exact (Primrec.and.to_comp.comp hnum (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (computable_hasNoExactPiece.comp (primrec_oldSides.to_comp.comp hc hz) (Computable.const true))
    (computable_hasNoExactPiece.comp (primrec_newSides.to_comp.comp hc hz)
      (Computable.const false)))
    (Conjugacy.computable_all (computable_componentsList.comp hc)
      (computable_isPassingRim.comp Computable.snd (hz.comp Computable.fst)).to₂))).to₂

end NormalSurfaces.Haken.Hierarchy
