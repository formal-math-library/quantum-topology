/-
End balls have nodes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Colour
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.NodeConnected
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.NodeLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.NodeMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.OneCurve

/-!
# The node of an end ball

The part of an end ball is a node: when all sides of the ball are at the frontier it has no old
lakes off the band, and otherwise the trivial side of the pushed ball shows that these are an open
disc with few marks.

## Main results

* `IsEndBall.exists_endNode`: the node of an end ball.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- **An end ball of a surface of a non-zero class has a node.** -/
theorem IsEndBall.exists_endNode (h : P.IsEndBall s K b U) (hG : C.IsGoodStage)
    (hconn : P.IsConnected) (hs : P.IsCoorientation s) (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ N, P.IsEndNode h N := by
  obtain ⟨N, hN, hcol⟩ := h.exists_endPart hG.steady hG.separateCaps hs hG hconn hn
  refine ⟨N, ?_⟩
  by_cases hnd : ∃ p, U p ∧ U (P.gluePoint p)
  · obtain ⟨col, hc⟩ := hcol hnd
    exact
      { hN with
        inner_connected := fun d hd e he hdo heo => hc.inner_connected hN hnd hd he hdo heo
        inner_euler := hc.inner_euler hN hnd
        exits_le := h.exits_le hG hs
        no_circle := hc.no_circle hG hN
        branch_unique := hc.branch_unique hN }
  · exact hN.isEndNode_of_not hs fun p hp hg => hnd ⟨p, hp, hg⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
