import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Main
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConnectedSumColoredJones

/-!
# The slope conjecture under connected sum: proof
-/

noncomputable section

namespace Canon

/-- The slope conjecture, with boundary slopes those of connected orientable surfaces, is preserved
under connected sum.

Route: Motegi and Takata's Theorem 1.2, with its two lemmas. The product formula that their Lemma
2.1 cites is `Knot.IsConnectedSum.coloredJones_mul`, so a Jones slope of the sum is a sum of Jones
slopes of the summands (`Knot.IsConnectedSum.exists_add_of_mem_degreeSlopes`). Departure: the
degrees are not known here to be quadratic quasi-polynomials, so cluster points are split by
passing to subsequences of bounded sequences. Lemma 2.2, that the slopes of the surfaces add, is
`Knot.IsConnectedSum.add_mem_orientableBoundarySlopes`: the exterior of the sum splits along an
annulus (`Knot.IsConnectedSum.exists_exteriorSplitting`), and parallel copies of the two surfaces
are glued along it (`IsExteriorSplitting.add_mem_orientableBoundarySlopes`). Departures: the copies
have alternating normals, so the glued surface is two-sided and needs no orientable double cover;
and their Claim 2.4, proved there by cutting discs along the annulus, becomes injectivity on
fundamental groups, from retractions of the exterior onto its parts
(`IsExteriorSplitting.homotopic_of_map_left`) and universal covers
(`ConnectedSumSurface.LineSurface.isLineInjective_of_isTube`). The slopes in question are rational,
so the meridional annulus of a composite knot is not needed. -/
theorem slopeConjecture_connectedSum_proved (K₁ K₂ K : Knot) (h : Knot.IsConnectedSum K₁ K₂ K)
    (h₁ : K₁.SatisfiesOrientableSlopeConjecture) (h₂ : K₂.SatisfiesOrientableSlopeConjecture) :
    K.SatisfiesOrientableSlopeConjecture := by
  obtain ⟨D₁, hD₁, h₁⟩ := h₁
  obtain ⟨D₂, hD₂, h₂⟩ := h₂
  obtain ⟨D, -, -, -, -, hD, -⟩ := Knot.exists_diagrams_of_isConnectedSum h
  obtain ⟨hmax, hmin⟩ := h.exists_add_of_mem_degreeSlopes hD₁ hD₂ hD
  refine ⟨D, hD, fun x hx => ?_⟩
  have key : ∀ a b, a ∈ degreeSlopes (diagramMaxDegree D₁) ∪ degreeSlopes (diagramMinDegree D₁) →
      b ∈ degreeSlopes (diagramMaxDegree D₂) ∪ degreeSlopes (diagramMinDegree D₂) → x = a + b →
      ∃ r : ℚ, (r : ℝ) = x ∧ (r : OnePoint ℚ) ∈ orientableBoundarySlopes K.1.sphereImage := by
    intro a b ha hb e
    obtain ⟨r₁, hr₁, hm₁⟩ := h₁ a ha
    obtain ⟨r₂, hr₂, hm₂⟩ := h₂ b hb
    exact ⟨r₁ + r₂, by rw [Rat.cast_add, hr₁, hr₂, e],
      h.add_mem_orientableBoundarySlopes hm₁ hm₂⟩
  rcases hx with hx | hx
  · obtain ⟨a, ha, b, hb, e⟩ := hmax x hx
    exact key a b (.inl ha) (.inl hb) e
  · obtain ⟨a, ha, b, hb, e⟩ := hmin x hx
    exact key a b (.inr ha) (.inr hb) e

end Canon

end
