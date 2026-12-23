/-
The strong slope conjecture and the sets of Jones slopes and of linear terms.
-/
import Canon.Bridge.Proofs.Slope.CableDegrees
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.QuasiPolynomialTail
import Canon.Slope.JonesLinearTerm
import Canon.Slope.StrongSlopeConjectureMod

/-!
# The strong slope conjecture and the two sets of cluster points

Kalfagianni and Tran state their conjecture with two sets of numbers, the Jones slopes `js_K` and
the linear terms `jx_K`, both defined by cluster points.  When the highest degrees of the coloured
Jones polynomials are eventually a quadratic quasi-polynomial, which Garoufalidis proved for every
knot, both sets consist of rational numbers and can be read off one diagram, and the condition on
the coefficients is their statement.

## Main results

* `Knot.satisfiesStrongSlopeConjecture_iff_jonesSlopes`
* `StatementNotions.satisfiesStrongSlopeConjectureMod_one_iff_jonesSlopes`
-/

open Filter
open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : Diagram.PD} {o : D.Orientation} {P : QuadraticQuasiPolynomial}

/-- A knot satisfies the strong slope conjecture exactly when every element of `js_K` is the slope
of an essential surface whose ratio is an element of `jx_K`; one diagram gives both sets. -/
theorem Knot.satisfiesStrongSlopeConjecture_iff_jonesSlopes (hD : D.IsDiagramOfSphere o K)
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjecture K ↔ ∀ s : ℚ, (s : ℝ) ∈ Slope.jonesSlopes D o →
      ∃ x : ℚ, (x : ℝ) ∈ Slope.jonesLinearTerms D o ∧ HasJonesSurface K s x := by
  constructor
  · intro h s hs
    obtain ⟨Q, hQ, hR⟩ := h D o hD
    obtain ⟨n, hn⟩ := (hD.jonesSlopes_eq_range hQ).le hs
    obtain ⟨m, hm⟩ := hR n
    exact ⟨2 * Q.b m, (QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range hQ).ge ⟨m, rfl⟩,
      Rat.cast_injective hn ▸ hm⟩
  · intro h E u hE
    refine ⟨P, hP.mono fun n hn => ?_, fun n => ?_⟩
    · exact (congrArg (fun f => LinkPoly.maxQDegree (LinkPoly.toRatFunc f))
        (LinkPoly.coloredJones_eq_of_isDiagramOfSphere (.refl K) hE hD n)).trans hn
    · obtain ⟨x, hx, hS⟩ := h (4 * P.a n) ((hD.jonesSlopes_eq_range hP).ge ⟨n, rfl⟩)
      obtain ⟨m, hm⟩ := (QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range hP).le hx
      exact ⟨m, Rat.cast_injective hm ▸ hS⟩

/-- The same for the condition with congruent colours, when all colours are congruent. -/
theorem StatementNotions.satisfiesStrongSlopeConjectureMod_one_iff_jonesSlopes
    (hD : D.IsDiagramOfSphere o K)
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjectureMod 1 K ↔ ∀ s : ℚ, (s : ℝ) ∈ Slope.jonesSlopes D o →
      ∃ x : ℚ, (x : ℝ) ∈ Slope.jonesLinearTerms D o ∧ Knot.HasJonesSurface K s x := by
  rw [← Knot.satisfiesStrongSlopeConjecture_iff_jonesSlopes hD hP]
  simp only [SatisfiesStrongSlopeConjectureMod, DegreesRealized, SlopesRealizedMod, Nat.modEq_one,
    true_and, Knot.SatisfiesStrongSlopeConjecture, Slope.SlopesRealized]
