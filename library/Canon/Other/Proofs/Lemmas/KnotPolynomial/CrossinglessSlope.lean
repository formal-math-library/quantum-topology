import Canon.Other.Proofs.Lemmas.Knot.BoundarySlopeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Unknot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes

/-!
# The slope of a knot diagram without crossings

A diagram without crossings shows the unknot, whose meridian disc has slope `0 = -2 c₋`.
-/

namespace Canon

/-- The unknot has the boundary slope `0`. -/
theorem Link.IsUnknot.zero_mem_boundarySlopes {L : Link} (h : L.IsUnknot) :
    ((0 : ℚ) : OnePoint ℚ) ∈ boundarySlopes L.sphereImage := by
  rw [boundarySlopes_eq_of_isIsotopicUnoriented h]
  exact (Knot.sphereImage_unknot : (Link.unlink 1).sphereImage = standardCircle) ▸
    zero_mem_boundarySlopes_standardCircle

/-- A knot diagram without crossings has `-2 c₋ = 0` as a boundary slope. -/
theorem LinkDiagram.Represents.neg_two_numNegative_mem_of_numCrossings_eq_zero {K : Knot}
    {D : LinkDiagram} (hD : D.Represents K.1) (h : D.numCrossings = 0) :
    ((-2 * D.numNegative : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage := by
  have hn : D.numNegative = 0 := by
    have := D.numPositive_add_numNegative
    omega
  have hK : K.1.IsUnknot := by
    by_contra hK
    have := hD.numCrossings_pos K.2 hK
    omega
  simpa [hn] using hK.zero_mem_boundarySlopes

end Canon
