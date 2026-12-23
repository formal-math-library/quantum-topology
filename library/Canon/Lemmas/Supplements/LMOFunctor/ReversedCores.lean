/-
The surgery map and the sense of the cores of the annuli of a graph clasper.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap

/-!
# The sense of the cores and the surgery map

In a topological realisation of a Jacobi diagram the cores of the annuli run along the curves of the
colours. If all of them run the other way, the graph clasper realises the diagram with the opposite
order at every vertex. So the class of its surgery bracket is that of the diagram with a sign for
each trivalent vertex.

## Main results

* `Supplements.ofDiagram_oppositeOrder`: the series of the diagram with the opposite orders.
* `Supplements.exists_isThickening_reversed`: graph claspers with reversed cores exist.
* `Supplements.exists_isClasperBracket_of_reversed`: the class of the bracket of one.
-/

open Clasper FiniteTypeFoundations FurtherTheory FurtherTheorems.LMOFunctor

noncomputable section

namespace Supplements

/-- The diagram with the half-edges at every vertex in the opposite order is the diagram with a sign
for each vertex, as a series. -/
theorem ofDiagram_oppositeOrder {k : Type*} [CommRing k] {C V L : Type} [Fintype V] [Fintype L]
    (D : Jacobi.Diagram V L) (col : L → C) :
    JacobiSeries.ofDiagram k (oppositeOrder D) col =
      (-1 : k) ^ Fintype.card V • JacobiSeries.ofDiagram k D col := by
  rw [JacobiSeries.ofDiagram, JacobiSeries.ofDiagram, ← map_smul]
  refine congrArg _ (Subtype.ext ((of_oppositeOrder D col).trans ?_))
  obtain h | h := Nat.even_or_odd (Fintype.card V) <;> simp [h.neg_one_pow]

variable {g f i l : ℕ} {D : Jacobi.Diagram (Fin i) (Fin l)} {col : Fin l → Fin g ⊕ Fin f}

/-- In every cobordism a graph clasper thickens the diagram with the cores of all its annuli running
against the curves of the colours. -/
theorem exists_isThickening_reversed (M : Cobordism g f) (col : Fin l → Fin g ⊕ Fin f)
    (hD : D.LegsOnVertices) :
    ∃ (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsThickening D (fun l t => colourCurve (col l) (-t)) P C := by
  obtain ⟨P, C, node, ends, χ, hD', h0, hat, leaf, c, d, he, hc, hc0, hdi, hd, hpush⟩ :=
    exists_isTopologicalRealisation M (oppositeOrder D) col (legsOnVertices_oppositeOrder hD)
  exact ⟨P, C, isThickening_oppositeOrder_iff.1
    ⟨hD', h0, node, leaf, ends, χ, c, d, hat, he, hc, hc0, hdi, hd, hpush⟩⟩

/-- **The sense of the cores**: if the cores of all annuli of a graph clasper run against the curves
of the colours, then the class of its surgery bracket is the value of the surgery map at the diagram
with a sign for each trivalent vertex. -/
theorem exists_isClasperBracket_of_reversed {M₀ : LagrangianClass g f}
    {S : ∀ i : ℕ, JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i}
    (hS : IsSurgeryMap M₀ S) {a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i}
    (ha : a.1 = JacobiSeries.ofDiagram ℚ D col) {c : yGraphClass M₀} {M : Cobordism g f}
    (hM : Quot.mk _ M = c.1.1) {P : M.InteriorPiece}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hC : IsThickening D (fun l t => colourCurve (col l) (-t)) P C) :
    ∃ x : yFiltration M₀ i, IsClasperBracket M₀ P C x.1 ∧
      Submodule.Quotient.mk x = (-1 : ℚ) ^ i • S i a := by
  obtain ⟨hD, h0, node, leaf, ends, χ, c', d, hat, he, hc, hc0, hdi, hd, hpush⟩ :=
    isThickening_oppositeOrder_iff.2 hC
  obtain ⟨x, hx, h⟩ := hS i l (oppositeOrder D) col ((-1 : ℚ) ^ i • a)
    (by rw [ofDiagram_oppositeOrder, Fintype.card_fin, ← ha]; rfl) c M hM P C
    ⟨node, ends, χ, hD, h0, hat, leaf, c', d, he, hc, hc0, hdi, hd, hpush⟩
  exact ⟨x, hx, h.symm.trans (map_smul _ _ _)⟩

end Supplements

end
