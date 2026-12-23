import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.StateSlope
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes

/-!
# The slope conjecture for semi-adequate diagrams: proofs
-/

noncomputable section

namespace Canon

open Filter Topology

/-- An `A`-adequate diagram gives a limit of `4 j*(n)/n²` that is a boundary slope, and a
`B`-adequate one does the same for `4 j(n)/n²`.

Route: Futer, Kalfagianni and Purcell's Theorem 1. The limit `-2 c₋` is the degree growth of
adequate diagrams (`LinkDiagram.tendsto_reducedMinDegree_of_isAAdequate`) and it is the slope of
the surface of the all-`A` state
(`LinkDiagram.Represents.neg_two_numNegative_mem_boundarySlopes`). Departure: that this surface is
essential, which the source takes from Ozawa, is proved through a homomorphism of the knot group to
an amalgam of free groups made from Dehn labels
(`UnorientedDiagram.IsPlanar.exists_dehnLabels`). The `B` side is the mirror image. -/
theorem slopeConjecture_of_semiAdequate_proved (K : Knot) (D : LinkDiagram)
    (hD : D.Represents K.1) :
    (D.IsAAdequate → ∃ r : ℚ, (r : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage ∧ Tendsto
      (fun n : ℕ ↦ ((4 * D.reducedColoredJonesMinDegree n / (n : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 (r : ℝ))) ∧
    (D.IsBAdequate → ∃ r : ℚ, (r : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage ∧ Tendsto
      (fun n : ℕ ↦ ((4 * D.reducedColoredJonesMaxDegree n / (n : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 (r : ℝ))) :=
  ⟨fun hA => ⟨_, hD.neg_two_numNegative_mem_boundarySlopes hA,
      LinkDiagram.tendsto_reducedMinDegree_of_isAAdequate (hD.isKnotDiagram_iff.2 K.2) hA⟩,
    fun hB => ⟨_, hD.two_numPositive_mem_boundarySlopes hB,
      LinkDiagram.tendsto_reducedMaxDegree_of_isBAdequate (hD.isKnotDiagram_iff.2 K.2) hB⟩⟩

/-- A non-trivial knot with an adequate diagram has exactly two cluster points of `4 j(n)/n²` and
`4 j*(n)/n²` together, both of them integers and boundary slopes, and shifting the colour by one
changes neither set.

Route: the consequence of Theorem 1 that Futer, Kalfagianni and Purcell note in their
introduction. The coloured Jones polynomial does not depend on the diagram, so the cluster points
are `2 c₊` and `-2 c₋` of an adequate one, which differ as it has crossings
(`LinkDiagram.Represents.slopes_of_isAdequate`), and both are slopes of its state surfaces. -/
theorem adequate_knot_two_jonesSlopes_proved (K : Knot) (hK : ¬ K.1.IsUnknot)
    (hadq : ∃ D : LinkDiagram, D.Represents K.1 ∧ D.IsAdequate)
    (D : LinkDiagram) (hD : D.Represents K.1) :
    (∃ s t : ℤ, s ≠ t ∧
      degreeSlopes D.reducedColoredJonesMaxDegree ∪ degreeSlopes D.reducedColoredJonesMinDegree =
        {(s : ℝ), (t : ℝ)} ∧
      ((s : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage ∧
      ((t : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage) ∧
    degreeSlopes (fun n ↦ D.reducedColoredJonesMaxDegree (n + 1)) =
      degreeSlopes D.reducedColoredJonesMaxDegree ∧
    degreeSlopes (fun n ↦ D.reducedColoredJonesMinDegree (n + 1)) =
      degreeSlopes D.reducedColoredJonesMinDegree := by
  obtain ⟨D₀, hD₀, had⟩ := hadq
  obtain ⟨hne, hmax, hmin, hsmax, hsmin⟩ := hD.slopes_of_isAdequate hK hD₀ had
  refine ⟨⟨_, _, hne, by rw [hmax, hmin, Set.singleton_union], ?_, ?_⟩, hsmax, hsmin⟩
  · simpa using hD₀.two_numPositive_mem_boundarySlopes had.2
  · simpa using hD₀.neg_two_numNegative_mem_boundarySlopes had.1

end Canon

end
