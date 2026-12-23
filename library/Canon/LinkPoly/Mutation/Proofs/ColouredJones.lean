/-
Coloured Jones polynomials of mutant knots: proof.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.DiagramOfLink
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.LinkPoly.Mutation.Coloured
import Canon.LinkPoly.Mutation.Statements

/-!
# Mutants of a knot have the same coloured Jones polynomials

A knot and a mutant have codes that differ by turning a disc with the signs kept; these have the
same cabled brackets with every Chebyshev polynomial and the same writhe.
-/

open scoped Manifold

namespace LinkPoly

/-- A knot and a mutant of it, with the orientation of the mutation, have the same coloured Jones
polynomials. -/
theorem ofLink_eq_of_isMutant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsMutant K') {n : ℕ} (hn : 1 ≤ n) :
    ColoredJones.ofLink K n = ColoredJones.ofLink K' n := by
  obtain ⟨L, L', hL, hL', ⟨T⟩⟩ := h.exists_turnedPair
  obtain ⟨P, oP, P', oP', M, hP, hP', hs⟩ := T.exists_codes hL hL'
  have e := M.coloredJones_eq hP.numComponents_eq hs n
  rw [ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hP,
    ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hP'] at e
  refine mul_left_cancel₀ ?_ e
  rw [bracketQInt_eq_coloredJones_roundCircle]
  exact coloredJones_ne_zero_of_knot _ _ (Fintype.card_fin 1 ▸ by decide) hn

/-- **Coloured Jones polynomials are unchanged by Conway mutation**, proved.

Route: Morton and Traczyk's skein argument on diagrams.  A mutant gives codes that differ by
turning a disc with equal signs (`Knot.Link.IsMutant.exists_turnedPair`,
`Knot.TurnedPair.exists_codes`).  With Jones–Wenzl projectors on the four cabled arcs through the
circle (`Diagram.PD.sum_weight_mul_cableSum_eq_sum_prod`) only the crossingless pairings without
a turn-back remain, and the half turns fix them (`FourGroups.apply_halfTurn`,
`FourGroups.apply_flipTurn`), so the cabled brackets agree
(`Diagram.PD.DiscMutation.multiBracket_chebyshevS_eq`); the cabling formula computes the invariant
from any code (`ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere`).
Departure: state sums replace the skein module of the disc with marked points, and the
orientation of the mutant does not matter as the signs of a knot diagram do not see it. -/
theorem coloredJones_eq_of_isMutant_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse) (n : ℕ) (hn : 1 ≤ n) :
    ColoredJones.ofLink K n = ColoredJones.ofLink K' n := by
  rcases h with h | h
  · exact ofLink_eq_of_isMutant h hn
  refine (ofLink_eq_of_isMutant h hn).trans ?_
  obtain ⟨L, L', hL, hL', ⟨T⟩⟩ := h.exists_turnedPair
  obtain ⟨P, oP, P', oP', M, -, hP', -⟩ := T.exists_codes hL hL'
  obtain ⟨o, ho⟩ := Diagram.PD.Orientation.exists_reverse oP'
  have hK' := hP'.reverse ho
  rw [Knot.Link.reverse_reverse] at hK'
  have e : coloredJones P' oP' n = coloredJones P' o n := by
    rw [coloredJones_eq_multiBracket, coloredJones_eq_multiBracket]
    have hw : P'.writhe oP' = P'.writhe o := Finset.sum_congr rfl fun c _ =>
      P'.sign_eq_of_numComponents_eq_one hP'.numComponents_eq oP' o c
    rw [hw]
  rw [ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hP',
    ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hK'] at e
  refine mul_left_cancel₀ ?_ e
  rw [bracketQInt_eq_coloredJones_roundCircle]
  exact coloredJones_ne_zero_of_knot _ _ (Fintype.card_fin 1 ▸ by decide) hn

end LinkPoly
