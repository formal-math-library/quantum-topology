/-
Proof of Thistlethwaite's theorem on the Jones polynomial of an alternating link.
-/
import Canon.LinkPoly.JonesTutte.Statements
import Canon.Lemmas.Diagram.AlternatingStateGraph

/-!
# The Jones polynomial of an alternating link and the Tutte polynomial: proof

The Jones polynomial of a connected alternating diagram is compared, state by state, with the
rank-nullity expansion of the Tutte polynomial of the all-`B` state graph.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Route: Thistlethwaite's theorem, proved from the state sum of the Jones polynomial rather than
from spanning tree activities.  In a connected alternating planar diagram a state that gives the
`A`-smoothing to the set `S` of crossings has `|S| - v + 2 k(S)` circles, where `v` is the number
of circles of the all-`B` state and `k(S)` the number of components that `S` spans in the all-`B`
state graph (Euler's formula, through the count of faces of an alternating diagram and the dual
state lemma); so each term of the state sum is, up to a common sign and power of the variable, a
term of the rank-nullity expansion of the Tutte polynomial at `(-t, -t⁻¹)`.  The steps are
`Diagram.PD.rank_nullity_stateGraph` (rank and nullity of a set of crossings in terms of the
circles of its state, resting on `Diagram.PD.IsAlternating.numFaces_eq` and
`Diagram.PD.numComponents_restrict_stateGraph`), `Graph.tuttePolynomial_eq_sum_univ` (the Tutte
polynomial as a sum over finite sets of edges) and `LinkPoly.jones_term_eq_tutte_term` (the
comparison of one term).
Departures: the paper expands the Kauffman bracket over the spanning trees of the graph and
compares it with the expansion of the Tutte polynomial by activities.  Neither expansion is used
here, since `Graph.tuttePolynomialB` is the rank-nullity sum by definition; and that the Jones
polynomial is the Kauffman bracket normalised by the writhe is the definition of
`LinkPoly.jones`. -/
theorem jones_eq_tuttePolynomial_stateGraph_proved (D : PD) (o : D.Orientation)
    (hc : D.IsConnected) (ha : D.IsAlternating) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ k : ℤ,
      jones D o = C ε * T k *
        MvPolynomial.aeval ![-T 2, -T (-2)]
          (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB := by
  refine ⟨(-1) ^ D.numCrossings, ?_,
    ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card + D.numCrossings -
      Nat.card (D.Circle fun _ => true) + 1, ?_⟩
  · rcases Nat.even_or_odd D.numCrossings with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hfin : (D.stateGraph fun _ => true).vertexSet.Finite := Set.toFinite _
  rw [Graph.tuttePolynomial_eq_sum_univ _ hfin rfl, map_sum, Finset.mul_sum]
  unfold jones jonesAt
  rw [inv_unit_T, IsUnit.unit_spec, Finset.mul_sum, ← (D.aSetEquiv).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk1, hkc, hN, hr, hn⟩ := D.rank_nullity_stateGraph D.isPlanar hc ha s
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hr, hn, D.card_filter_true_aSet s]
  have key := jones_term_eq_tutte_term D.numCrossings
    (Finset.univ.filter fun c => D.sign o c = 1).card
    (Finset.univ.filter fun c => D.sign o c = -1).card (D.aSetEquiv s).card (D.numCircles s) k
    (Nat.card (D.Circle fun _ => true))
    (by simpa using Finset.card_le_univ (D.aSetEquiv s)) hk1 hkc hN
  rw [map_pow] at key
  exact key

end LinkPoly
