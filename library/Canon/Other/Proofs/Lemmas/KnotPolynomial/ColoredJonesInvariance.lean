import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketKink

/-!
# The coloured Jones polynomial is a knot invariant

The coloured Jones polynomial of a knot diagram is unchanged by all three Reidemeister moves, so
all diagrams of isotopic knots have the same coloured Jones polynomials.
-/

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram}

/-- Reidemeister equivalent knot diagrams have the same coloured Jones polynomials. -/
theorem ReidemeisterEquiv.coloredJones_eq (h : D.ReidemeisterEquiv D') (hD : D.IsKnotDiagram)
    (n : ℤ) : D.coloredJones n = D'.coloredJones n := by
  let f : LinkDiagram → ℕ × LaurentPolynomial ℤ := fun E =>
    (E.numComponents, if E.numComponents = 1 then E.coloredJones n else 0)
  have hf : f D = f D' := by
    refine eqvGen_planarStep_invariant f (fun E E' hi => ?_) (fun E E' hr => ?_) h
    · simp only [f, hi.toUnoriented.numComponents_eq, hi.coloredJones_eq]
    · have hc : E'.numComponents = E.numComponents := by
        rcases hr with h | h | h <;> exact h.toUnoriented.numComponents_eq
      simp only [f, hc]
      split_ifs with hE
      · rcases hr with h | h | h <;> rw [h.coloredJones_eq hE n]
      · rfl
  have hD' : D'.numComponents = 1 := h.numComponents_eq.symm.trans hD
  simpa [f, show D.numComponents = 1 from hD, hD'] using congrArg Prod.snd hf

/-- Diagrams of isotopic knots have the same coloured Jones polynomials. -/
theorem coloredJones_eq_of_isIsotopic {L L' : Link} (hL : D.Represents L) (hL' : D'.Represents L')
    (h : L.IsIsotopic L') (hD : D.IsKnotDiagram) (n : ℤ) :
    D.coloredJones n = D'.coloredJones n :=
  (hL.reidemeisterEquiv hL' h).coloredJones_eq hD n

end Canon.LinkDiagram
