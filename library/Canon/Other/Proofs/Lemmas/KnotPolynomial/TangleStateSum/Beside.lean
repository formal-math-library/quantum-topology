import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BesideCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic

/-!
# The state sum of codes side by side

The state sum of two planar codes side by side is the juxtaposition of their state sums in the
Temperley–Lieb category.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open CategoryTheory Finset

variable {n m n' m' : ℕ} {R : Type*} [CommRing R] {D : UnorientedVirtualTangleDiagram (n + m)}
  {E : UnorientedVirtualTangleDiagram (n' + m')}
  {G : UnorientedVirtualTangleDiagram ((n + n') + (m + m'))}
  {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings}

/-- Codes side by side have the juxtaposed state sums. -/
theorem IsBeside.matchingSum_eq (H : IsBeside D E G e) (hD : D.IsPlanar) (hE : E.IsPlanar)
    (hG : G.IsPlanar) (u v δ : R) :
    G.matchingSum u v δ = TL.tensorHom δ (D.matchingSum u v δ) (E.matchingSum u v δ) := by
  rw [matchingSum_eq_sum u v δ hD, matchingSum_eq_sum u v δ hE, matchingSum_eq_sum u v δ hG,
    TL.tensorHom_eq]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    TL.tensorHomBilin_diagram, smul_smul, Finset.smul_sum]
  rw [← (besideState e).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun BE _ => sum_congr rfl fun BD _ => ?_
  rw [H.tensor_stripMatching BD BE hD hE hG]
  refine congrArg (· • _) ?_
  have hn : G.numCrossings = D.numCrossings + E.numCrossings := by
    simpa using (Fintype.card_congr e).symm
  have hB : (besideState e (BD, BE)).card = BD.card + BE.card :=
    (card_map _).trans (card_disjSum BD BE)
  have hBD : BD.card ≤ D.numCrossings := by simpa using BD.card_le_univ
  have hBE : BE.card ≤ E.numCrossings := by simpa using BE.card_le_univ
  simp only [stateWeight, hB, H.numClosed_eq BD BE, H.numFreeCircles, hn,
    show D.numCrossings + E.numCrossings - (BD.card + BE.card) =
      D.numCrossings - BD.card + (E.numCrossings - BE.card) by omega, pow_add]
  ring

end Canon.UnorientedVirtualTangleDiagram
