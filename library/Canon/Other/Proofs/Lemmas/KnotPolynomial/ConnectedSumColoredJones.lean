import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.Diagram
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SpliceSlopes

/-!
# The coloured Jones polynomials of a connected sum

A connected sum has a diagram that is a splice of diagrams of the summands, and every diagram of
a knot gives the same coloured Jones polynomials, so the reduced ones multiply under connected
sum, and the Jones slopes of a sum are sums of Jones slopes of the summands.

## Main results

* `Canon.Knot.IsConnectedSum.coloredJones_mul`
* `Canon.Knot.IsConnectedSum.exists_add_of_mem_degreeSlopes`

## See more

* K. Motegi, T. Takata, *The slope conjecture for graph knots*, §2.
-/

noncomputable section

namespace Canon.Knot

variable {K₁ K₂ K : Knot} {D D₁ D₂ : LinkDiagram}

/-- The reduced coloured Jones polynomials multiply under connected sum, on any diagrams. -/
theorem IsConnectedSum.coloredJones_mul (h : IsConnectedSum K₁ K₂ K)
    (hD₁ : D₁.Represents K₁.1) (hD₂ : D₂.Represents K₂.1) (hD : D.Represents K.1)
    {n : ℕ} (hn : 1 ≤ n) :
    D.coloredJones n * bracketQInt n = D₁.coloredJones n * D₂.coloredJones n := by
  obtain ⟨E, E₁, E₂, hE₁, hE₂, hE, hs⟩ := exists_diagrams_of_isConnectedSum h
  rw [LinkDiagram.coloredJones_eq_of_isIsotopic hD hE (Link.isIsotopic_refl _)
      (hD.isKnotDiagram_iff.2 K.2),
    LinkDiagram.coloredJones_eq_of_isIsotopic hD₁ hE₁ (Link.isIsotopic_refl _)
      (hD₁.isKnotDiagram_iff.2 K₁.2),
    LinkDiagram.coloredJones_eq_of_isIsotopic hD₂ hE₂ (Link.isIsotopic_refl _)
      (hD₂.isKnotDiagram_iff.2 K₂.2)]
  exact LinkDiagram.coloredJones_mul_of_isSplice_or (hE.isKnotDiagram_iff.2 K.2)
    (hE₁.isKnotDiagram_iff.2 K₁.2) hE₁.isPlanar (hE₂.isKnotDiagram_iff.2 K₂.2) hs hn

/-- Every Jones slope of a connected sum, from the highest or from the lowest degree, is the sum
of Jones slopes of the same kind of the two summands. -/
theorem IsConnectedSum.exists_add_of_mem_degreeSlopes (h : IsConnectedSum K₁ K₂ K)
    (hD₁ : D₁.Represents K₁.1) (hD₂ : D₂.Represents K₂.1) (hD : D.Represents K.1) :
    (∀ x ∈ degreeSlopes (fun n ↦ maxQDegree (D.coloredJones n)),
      ∃ a ∈ degreeSlopes (fun n ↦ maxQDegree (D₁.coloredJones n)),
        ∃ b ∈ degreeSlopes (fun n ↦ maxQDegree (D₂.coloredJones n)), x = a + b) ∧
    ∀ x ∈ degreeSlopes (fun n ↦ minQDegree (D.coloredJones n)),
      ∃ a ∈ degreeSlopes (fun n ↦ minQDegree (D₁.coloredJones n)),
        ∃ b ∈ degreeSlopes (fun n ↦ minQDegree (D₂.coloredJones n)), x = a + b :=
  LinkDiagram.exists_add_of_coloredJones_mul (hD.isKnotDiagram_iff.2 K.2)
    (hD₁.isKnotDiagram_iff.2 K₁.2) (hD₂.isKnotDiagram_iff.2 K₂.2)
    fun _ hn ↦ h.coloredJones_mul hD₁ hD₂ hD hn

end Canon.Knot

end
