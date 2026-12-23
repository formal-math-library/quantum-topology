import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Slope.JonesSlope

/-!
# Jones slopes of a knot

The Jones slopes do not depend on the diagram of the knot, and they may be read off the coloured
Jones polynomials with the value `[n]` on the unknot (Kalfagianni–Tran) as well as off those with
the value `1` (Motegi–Takata).

## Main results

* `Slope.jonesSlopes_eq_unreduced`, `Slope.lowerJonesSlopes_eq_unreduced`: the other value on the
  unknot.
* `Slope.jonesSlopes_eq_of_isotopic`: diagrams of isotopic knots have the same Jones slopes.
-/

open Diagram Filter LinkPoly
open scoped Manifold

namespace Slope

/-- The Jones slopes of a knot are the cluster points of `4 d₊(n) / n ^ 2` for the highest degrees
`d₊(n)` of its coloured Jones polynomials with the value `[n]` on the unknot. -/
theorem jonesSlopes_eq_unreduced {D : PD} (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) :
    jonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
      4 * ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) / (n : ℝ) ^ 2} :=
  (clusterSlopes_maxQDegree_coloredJones D o fun _ =>
    coloredJones_ne_zero_of_numComponents_eq_one o hD h1).symm

/-- The lower Jones slopes of a knot are the cluster points of `4 d₋(n) / n ^ 2` for the lowest
degrees `d₋(n)` of its coloured Jones polynomials with the value `[n]` on the unknot. -/
theorem lowerJonesSlopes_eq_unreduced {D : PD} (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) :
    lowerJonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
      4 * ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) / (n : ℝ) ^ 2} :=
  (clusterSlopes_minQDegree_coloredJones D o fun _ =>
    coloredJones_ne_zero_of_numComponents_eq_one o hD h1).symm

/-- The Jones slopes, from the highest and from the lowest degrees, belong to the isotopy class of
the knot: they are the same for all its diagrams. -/
theorem jonesSlopes_eq_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') :
    jonesSlopes P o = jonesSlopes P' o' ∧ lowerJonesSlopes P o = lowerJonesSlopes P' o' := by
  unfold jonesSlopes lowerJonesSlopes coloredJonesRatio
  simp only [coloredJones_eq_of_isDiagramOfSphere hK hP hP', and_self]

end Slope
