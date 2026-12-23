import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsBound
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.DegreeComparison
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RowClosures
import Canon.Lemmas.Clasper.GraphLink.Admissible
import Canon.Manifold3.TrivalentGraphLink.Statements

/-!
# The graded pieces of Ohtsuki's filtration are spanned by trivalent graphs: proof

Links attached to trivalent graphs are algebraically split and unit-framed. Conversely, modulo the
next step the step `3 n` comes from the configurations of matchings of the slots of `2 n` boxes.
For every order of the strands of a matching a product of boxes closes to a link attached to the
graph of the matching with one fixed form of the tangles at the vertices, and the alternating
classes for all signs of the boxes reduce to these.

## Main results

* `Manifold3.iSup_asFiltration_eq_sup_span_trivalentGraphLinks_proved`
-/

noncomputable section

open Manifold3 Canon
open scoped Manifold

/-- The classes of the links attached to trivalent graphs with `2 n` vertices span
`F_(3n) / F_(3n+1)`.

Route: the admissibility of the links is `Manifold3.trivalentGraphLinks_admissible`. The spanning
of the Y-graded piece by trivalent graphs (Goussarov, Habiro) is
`Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket`; the comparisons of the two
filtrations are `Canon.algebraicallySplitFiltration_le_yGraphFiltration` and, by descent from
`Canon.BraidGroup.yGraphFiltration_two_mul_le_algebraicallySplitFiltration`,
`Canon.algebraicallySplitFiltration_three_mul_eq`. Departure: in place of
Ohtsuki's moves on links, products of pure braid boxes along a matching are shown to close to links
attached to graphs with one form of the tangles at the vertices
(`Manifold3.GraphLink.exists_graphClasper_row`), and the orders of the strands give all signs of
the boxes modulo the next step (`Canon.BraidGroup.matchedAlternation_mem_of_isOrdered`). -/
theorem Manifold3.iSup_asFiltration_eq_sup_span_trivalentGraphLinks_proved (n : ℕ) :
    (∀ (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
          (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
        (T : Knot.Tube L)
        (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool)
        (marked : Fin G.numEdges → Bool),
        G.numNodes = 2 * n → G.IsTrivalentGraphLink ends marked T →
        IsAlgebraicallySplit L ∧ T.HasUnitFraming ∧
          ∃ x, IsLinkBracket ℚ
            (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                    orientation := Manifold.sphereOrientation 3 }) T x) ∧
    asFiltrationFrom ℚ (3 * n) =
      asFiltrationFrom ℚ (3 * n + 1) ⊔
        Submodule.span ℚ {x | ∃
          (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
            (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
          (T : Knot.Tube L)
          (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
            Fin G.numEdges × Bool)
          (marked : Fin G.numEdges → Bool),
          G.numNodes = 2 * n ∧ G.IsTrivalentGraphLink ends marked T ∧
            IsLinkBracket ℚ
              (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                      orientation := Manifold.sphereOrientation 3 }) T x} := by
  have hT2 : yGraphFiltration ℚ (2 * n + 1) ≤ algebraicallySplitFiltration ℚ (3 * n + 1) := by
    rw [yGraphFiltration_two_mul_add_one_eq, show 2 * n + 2 = 2 * (n + 1) by ring]
    exact (algebraicallySplitFiltration_three_mul_eq (n + 1)).ge.trans
      (antitone_algebraicallySplitFiltration (by omega))
  exact ⟨fun G L T _ _ _ h => trivalentGraphLinks_admissible n G L T h, le_antisymm
    (iSup_asFiltration_le_sup_span_trivalentGraphLinks n
      (algebraicallySplitFiltration_le_yGraphFiltration (by omega)) hT2)
    (sup_span_trivalentGraphLinks_le n)⟩

end
