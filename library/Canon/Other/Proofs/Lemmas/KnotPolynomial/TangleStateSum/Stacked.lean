import Canon.Other.Proofs.Lemmas.Knot.Tangle.StackedCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic

/-!
# The state sum of a stack of tangle codes

The state sum of a stack of planar codes is the composite of their state sums in the
Temperley–Lieb category.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open CategoryTheory Finset

variable {n m k : ℕ} {R : Type*} [CommRing R] {D : UnorientedVirtualTangleDiagram (n + m)}
  {E : UnorientedVirtualTangleDiagram (m + k)} {G : UnorientedVirtualTangleDiagram (n + k)}
  {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings}

/-- Stacking codes composes their state sums. -/
theorem IsStack.matchingSum_eq (H : IsStack D E G e) (hD : D.IsPlanar) (hE : E.IsPlanar)
    (hG : G.IsPlanar) (u v δ : R) :
    G.matchingSum u v δ = D.matchingSum u v δ ≫ E.matchingSum u v δ := by
  rw [matchingSum_eq_sum u v δ hD, matchingSum_eq_sum u v δ hE, matchingSum_eq_sum u v δ hG,
    Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, smul_smul,
    TL.diagram_comp]
  rw [← (stackState e).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun BD _ => sum_congr rfl fun BE _ => ?_
  rw [H.comp_stripMatching BD BE hD hE hG]
  refine congrArg (· • _) ?_
  have hn : G.numCrossings = D.numCrossings + E.numCrossings := by
    simpa using (Fintype.card_congr e).symm
  have hB : (stackState e (BD, BE)).card = BD.card + BE.card :=
    (card_map _).trans (card_disjSum BD BE)
  have hBD : BD.card ≤ D.numCrossings := by simpa using BD.card_le_univ
  have hBE : BE.card ≤ E.numCrossings := by simpa using BE.card_le_univ
  simp only [stateWeight, hB, H.numClosed_add BD BE hD hE, hn,
    show D.numCrossings + E.numCrossings - (BD.card + BE.card) =
      D.numCrossings - BD.card + (E.numCrossings - BE.card) by omega, pow_add]
  ring

end Canon.UnorientedVirtualTangleDiagram
