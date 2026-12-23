import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.Cable.Mirror
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry

/-!
# The coloured Jones polynomials of cables of knots

The coloured Jones polynomials of a knot depend neither on the diagram nor on the direction, and
a cable with winding number `q` is one with winding number `-q`, so the winding number may be
taken positive.

## Main results

* `Canon.Knot.coloredJones_eq_of_isIsotopicUnoriented`
* `Canon.Knot.IsNontrivialCable.exists_natCast`
-/

noncomputable section

open LaurentPolynomial

namespace Canon

/-- Diagrams of knots isotopic up to direction have equal coloured Jones polynomials. -/
theorem Knot.coloredJones_eq_of_isIsotopicUnoriented {K K' : Knot} {D D' : LinkDiagram}
    (hD : D.Represents K.1) (hD' : D'.Represents K'.1) (h : K.1.IsIsotopicUnoriented K'.1)
    (n : ℤ) : D.coloredJones n = D'.coloredJones n := by
  obtain ⟨M, hiso, hM⟩ := id hD
  have hKD : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  obtain ⟨r, hr⟩ := h
  have : Subsingleton (Fin K.1.numComponents) := by rw [K.2]; infer_instance
  obtain ⟨b, rfl⟩ : ∃ b, r = fun _ => b :=
    ⟨r ⟨0, by rw [K.2]; exact one_pos⟩, funext fun i => congrArg r (Subsingleton.elim _ _)⟩
  cases b
  · rw [Link.reverseComponents_false] at hr
    exact LinkDiagram.coloredJones_eq_of_isIsotopic hD hD' hr hKD n
  · rw [← LinkDiagram.coloredJones_reverse (D := D)]
    refine LinkDiagram.coloredJones_eq_of_isIsotopic hD.reverse hD' ?_ ?_ n
    · exact hr
    · exact hD.reverse.isKnotDiagram_iff.2 (K.2 : K.1.reverse.IsKnot)

/-- A non-trivial cable has a positive winding number, after both parameters change sign. -/
theorem Knot.IsNontrivialCable.exists_natCast {p q : ℤ} {K K' : Knot}
    (h : Knot.IsNontrivialCable p q K K') :
    ∃ (P : ℤ) (Q : ℕ), 2 ≤ Q ∧ Knot.IsCable P Q K K' := by
  obtain ⟨hq, hco, τ, L, h1, h2, h3, h4, h5, h6⟩ := h
  rcases abs_cases q with ⟨e, -⟩ | ⟨e, -⟩
  · refine ⟨p, q.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨-p, (-q).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨hco.neg_neg, τ, L, h1, h2, h3, h4, cablePattern_neg_neg p q ▸ h5, h6⟩

end Canon

end
