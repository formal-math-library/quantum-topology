/-
The slope conjecture in terms of the coloured Jones polynomials of the knot.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkDiagram
import Canon.Slope.SlopeConjecture

/-!
# The slope conjecture of a knot

## Main results

* `Knot.satisfiesSlopeConjecture_iff`: the conjecture for the polynomials of the knot.
-/

open Filter LinkPoly QuantumGroup
open scoped Manifold

/-- **The slope conjecture of a knot** without a choice of diagrams.  Let `J(n)` be the `n`-th
coloured Jones polynomial of `K`, with the value `[n]` on the unknot.  The knot satisfies the slope
conjecture exactly when every cluster point of `4 / n ^ 2` times the highest power of `q` in `J(n)`,
and of `4 / n ^ 2` times the lowest power, is a boundary slope of `K`. -/
theorem Knot.satisfiesSlopeConjecture_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    SatisfiesSlopeConjecture K ↔ ∀ x : ℝ,
      (MapClusterPt x atTop fun n : ℕ => 4 / (n : ℝ) ^ 2 *
        (maxQDegree (toRatFunc (qInt ColoredJones.v n * ColoredJones.ofLink K n)) : ℚ)) ∨
      (MapClusterPt x atTop fun n : ℕ => 4 / (n : ℝ) ^ 2 *
        (minQDegree (toRatFunc (qInt ColoredJones.v n * ColoredJones.ofLink K n)) : ℚ)) →
      ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / b ∧
        IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  have h {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) (n : ℕ) :=
    FurtherNotions.ColouredJones.coloredJones_eq_qInt_mul_ofLink hD n
  constructor
  · intro hK x hx
    obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
    exact hK D o hD x (by simpa [Slope.degreeSlopes, Slope.lowerDegreeSlopes, h hD] using hx)
  · intro hK D o hD x hx
    exact hK x (by simpa [Slope.degreeSlopes, Slope.lowerDegreeSlopes, h hD] using hx)
