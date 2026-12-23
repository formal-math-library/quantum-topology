/-
The linear Jones terms and the strong slope conjecture do not depend on the diagram.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Slope.JonesLinearTerm
import Canon.Slope.StrongSlopeConjectureBranchwise

/-!
# Linear Jones terms and the strong slope conjecture of a knot

The coloured Jones polynomials of a knot of the 3-sphere can be computed from any of its diagrams.
So the set of linear Jones terms belongs to the knot, and the strong slope conjecture on every
branch can be checked on one diagram.

## Main results

* `Slope.existsUnique_jonesLinearTerms`: all diagrams of a knot have the same linear Jones terms.
* `Knot.satisfiesStrongSlopeConjectureBranchwise_iff_exists`: one diagram is enough.
-/

open scoped Manifold

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **The linear Jones terms are an invariant of the knot.**  There is one set `jx_K` such that
every diagram of `K` has the linear Jones terms `jx_K`. -/
theorem Slope.existsUnique_jonesLinearTerms :
    ∃! X : Set ℝ, ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      jonesLinearTerms D o = X := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  refine ⟨jonesLinearTerms D o, fun D' o' hD' => ?_, fun X hX => (hX D o hD).symm⟩
  simp only [jonesLinearTerms, LinkPoly.coloredJones_eq_of_isDiagramOfSphere (.refl K) hD' hD]

/-- **The strong slope conjecture on every branch can be checked on one diagram.** -/
theorem Knot.satisfiesStrongSlopeConjectureBranchwise_iff_exists :
    SatisfiesStrongSlopeConjectureBranchwise K ↔
      ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K ∧
        Slope.DegreeBranchesRealized (HasJonesSurface K) D o := by
  constructor
  · intro h
    obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
    exact ⟨D, o, hD, h D o hD⟩
  · rintro ⟨D, o, hD, h⟩ D' o' hD'
    simpa only [Slope.DegreeBranchesRealized,
      LinkPoly.coloredJones_eq_of_isDiagramOfSphere (.refl K) hD' hD] using h
