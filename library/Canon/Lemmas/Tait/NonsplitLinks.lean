/-
The first Tait conjecture for non-split links.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.SplitDiagram
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Tait.BracketSpan

/-!
# Crossing numbers of reduced alternating diagrams of non-split links

A reduced alternating diagram of a non-split link, with any number of components, has the least
number of crossings among all diagrams of that link.  Every diagram of a non-split link is
connected, so the bound on the span of the Kauffman bracket applies to it.

## Main results

* `AdditionalLemmas.Tait.numCrossings_le_of_not_isSplitLink`: two diagrams of a non-split link.
-/

open scoped Manifold

open Diagram LinkPoly

namespace AdditionalLemmas.Tait

/-- **The first Tait conjecture for non-split links.**  Let `L` be a non-split link in `ℝ³`, with
any number of components, and `D` a diagram of `L` that is alternating and not reducible.  Then `D`
has at most as many crossings as any diagram `D'` of a link isotopic to `L`. -/
theorem numCrossings_le_of_not_isSplitLink {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ¬L.IsSplitLink) (h : L.IsotopicB L') {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L')
    (ha : D.IsAlternating) (hr : ¬D.IsReducible) : D.numCrossings ≤ D'.numCrossings := by
  have hD'' := hD'.of_isotopic h.symm
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  have hn : 0 < n := by
    obtain ⟨-, ⟨comp, -⟩, -⟩ := hD
    exact Fin.pos (comp (⟨0, h0⟩, 0))
  obtain ⟨k, hk⟩ := exists_kauffmanBracket_eq_of_reidemeisterEquivalent
    (hD.reidemeisterEquivalent hD'')
  exact numCrossings_le_of_kauffmanBracket_eq hD.isPlanar
    (hD.isConnected_of_not_isSplitLink hn hL) ha hr (hD''.isConnected_of_not_isSplitLink hn hL) k hk

end AdditionalLemmas.Tait
