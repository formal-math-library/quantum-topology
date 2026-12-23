import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AlternatingInvariants
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.KinkedCode
import Canon.Other.Proofs.Lemmas.Knot.PrimeLink
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Combinatorics

/-!
# Reduced alternating diagrams of prime links

Such a diagram has a crossing, is connected, and its only pairs of faces with two common edges
are trivial ones. Otherwise a splice would show the link as a connected sum, and a reduced
alternating diagram with a crossing draws no unknot.

## Main results

* `Canon.LinkDiagram.numCrossings_pos_of_isPrime`
* `Canon.LinkDiagram.isConnected_of_isPrime`
* `Canon.LinkDiagram.not_faceSetoid_of_isPrime`
-/

namespace Canon.LinkDiagram

variable {L : Link} {D : LinkDiagram}

/-- A diagram of a prime link has a crossing. -/
theorem numCrossings_pos_of_isPrime (hD : D.Represents L) (hL : L.IsPrime) :
    0 < D.numCrossings := by
  by_contra h
  have hn : D.numCrossings = 0 := by omega
  have hiso : (circles D.numFreeCircles).IsIso D :=
    ⟨rfl, (finCongr hn).symm, fun c => c.elim0, fun x => x.1.elim0⟩
  have hu : (circles D.numFreeCircles).Represents (Link.unlink D.numFreeCircles) :=
    (KnotExample.circles_isProjectionOf_unlink _).represents
  have hi := hD.isIsotopic (hu.of_isIso hiso)
  refine hL.not_isUnlink ?_
  have hk := hi.numComponents_eq
  change L.numComponents = D.numFreeCircles at hk
  unfold Link.IsUnlink
  rw [hk]
  exact hi.isIsotopicUnoriented

/-- A reduced alternating diagram of a prime link is connected. -/
theorem isConnected_of_isPrime (hD : D.Represents L) (hL : L.IsPrime) (halt : D.IsAlternating)
    (hred : D.IsReduced) : D.IsConnected := by
  by_contra hc
  obtain ⟨D₁, L₁, L₂, -, halt₁, hred₁, hn₁, hD₁, hsum, hne⟩ :=
    exists_isConnectedSum_of_not_isConnected hD.isPlanar halt hred
      (numCrossings_pos_of_isPrime hD hL) hc hD
  rcases hL.2.2 L₁ L₂ hsum with h | h
  · exact not_isUnknot_of_isReduced_isAlternating hD₁ halt₁ hred₁ hn₁ h
  · exact hne h.isKnot

/-- In a reduced alternating diagram of a prime link two faces share one edge at most. -/
theorem not_faceSetoid_of_isPrime (hD : D.Represents L) (hL : L.IsPrime) (halt : D.IsAlternating)
    (hred : D.IsReduced) {a b : Fin D.numCrossings × Fin 4} (hba : b ≠ a) (hbe : b ≠ D.edge a)
    (hab : D.faceSetoid a b) : ¬ D.faceSetoid (D.turn a) (D.turn b) := fun hab' => by
  have hc := isConnected_of_isPrime hD hL halt hred
  have hp := hD.isPlanar
  obtain ⟨C⟩ := exists_twoEdgeCut hp hc hba hbe hab hab'
  have hfree := D.numFreeCircles_eq_zero hc (numCrossings_pos_of_isPrime hD hL)
  obtain ⟨L₁, L₂, h₁, h₂, hsum⟩ :=
    C.isSpliceVia.exists_isConnectedSum (C.isPlanar_part hp) (C.other.isPlanar_part hp) rfl
      hfree hD
  rcases hL.2.2 L₁ L₂ hsum with h | h
  · exact not_isUnknot_of_isReduced_isAlternating h₁ (C.isAlternating_part halt)
      (C.isReduced_part hred hc) C.part_numCrossings_pos h
  · exact not_isUnknot_of_isReduced_isAlternating h₂ (C.other.isAlternating_part halt)
      (C.other.isReduced_part hred hc) C.other.part_numCrossings_pos h

end Canon.LinkDiagram
