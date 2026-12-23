/-
The Kauffman bracket of a reduced alternating diagram: extreme degrees and the crossing number.
-/
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.LinkPoly.ReidemeisterBracket

/-!
# The bracket of a reduced alternating diagram

The argument of Kauffman, Murasugi and Thistlethwaite for the first Tait conjecture, for the
codes of link diagrams, up to Reidemeister's theorem.

* `LinkPoly.extremes_kauffmanBracket`: for an alternating diagram `D` with `n` crossings, none of
  them nugatory, the lowest and the highest power of `A` in `⟨D⟩` are `-n - 2 s_B` and
  `n + 2 s_A`, where `s_A` and `s_B` count the circles of the all-`A` and of the all-`B` state.
* `LinkPoly.numCrossings_le_of_kauffmanBracket_eq`: if `D` is a connected planar alternating
  diagram that is not reducible, and the bracket of a connected diagram `D₂` is `± A ^ k ⟨D⟩`, then
  `D` has at most as many crossings as `D₂`.
* `Tait.numCrossings_le_of_reidemeisterEquivalent`: a planar alternating code with one component
  that is not reducible has at most as many crossings as any code with one component to which it
  is joined by relabellings and Reidemeister moves.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Extreme degrees of the bracket of a reduced alternating diagram.**  If `D` is alternating
with `n` crossings, none of them nugatory, then the lowest power of `A` in `⟨D⟩` is
`-n - 2 s_B` and the highest is `n + 2 s_A`, where `s_A` and `s_B` are the numbers of circles of
the all-`A` state and of the all-`B` state. -/
theorem extremes_kauffmanBracket {D : PD} (ha : D.IsAlternating) (hr : D.IsReduced) :
    StateSum.Extremes (kauffmanBracket D)
      (-(D.numCrossings : ℤ) - 2 * (D.numCircles fun _ => true : ℤ))
      ((D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℤ)) := by
  have h := StateSum.extremes_stateSum D.lipschitz_numCircles
    (fun x => ha.numCircles_singleton_lt (hr x)) (fun x => ha.numCircles_erase_lt (hr x))
  rw [← kauffmanBracket_eq_stateSum, stateOf_empty, stateOf_univ, Fintype.card_fin] at h
  exact h

/-- **Crossings of a reduced alternating diagram against the bracket.**  Let `D` be a connected
planar alternating diagram that is not reducible, and let `D₂` be a connected diagram whose
Kauffman bracket is `± A ^ k ⟨D⟩` for some integer `k`.  Then `D` has at most as many crossings
as `D₂`. -/
theorem numCrossings_le_of_kauffmanBracket_eq {D D₂ : PD} (hP : D.IsPlanar) (hC : D.IsConnected)
    (ha : D.IsAlternating) (hr : ¬ D.IsReducible) (hC₂ : D₂.IsConnected) (k : ℤ)
    (h : kauffmanBracket D₂ = T k * kauffmanBracket D ∨
      kauffmanBracket D₂ = -(T k * kauffmanBracket D)) :
    D.numCrossings ≤ D₂.numCrossings := by
  have hred : D.IsReduced := PD.isReduced_of_not_isReducible hP hr
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum] at h
  have key := StateSum.card_le_card_of_unit_mul D.lipschitz_numCircles D₂.lipschitz_numCircles
    (fun x => ha.numCircles_singleton_lt (hred x)) (fun x => ha.numCircles_erase_lt (hred x))
    (ha.numCircles_stateOf_add hP hC) hC₂.numCircles_stateOf_add_le k h
  simpa using key

end LinkPoly

namespace Tait

/-- **The first Tait conjecture for knot diagrams joined by moves.**  Let `D` be a planar code
with one component that is alternating and not reducible, and let `D'` be a code with one
component to which `D` is carried by relabellings and Reidemeister moves.  Then `D` has at most
as many crossings as `D'`.  The bracket of `D'` is `± A ^ k` times that of `D`, and the span of
the bracket of a connected diagram with `n` crossings is at most `4 n`, with equality for `D`. -/
theorem numCrossings_le_of_reidemeisterEquivalent {D D' : Diagram.PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (h1' : D'.numComponentsB = 1) (ha : D.IsAlternating)
    (hr : ¬D.IsReducible) (he : D.ReidemeisterEquivalent D') :
    D.numCrossings ≤ D'.numCrossings := by
  obtain ⟨k, hk⟩ := LinkPoly.exists_kauffmanBracket_eq_of_reidemeisterEquivalent he
  exact LinkPoly.numCrossings_le_of_kauffmanBracket_eq hD
    (D.isConnected_of_numComponents_eq_one h1) ha hr (D'.isConnected_of_numComponents_eq_one h1')
    k hk

end Tait
