import Canon.Other.Proofs.Lemmas.Knot.Tangle.SmoothedCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleBracketMoves

/-!
# The state sum of a tangle code at one crossing

The state sum of a code is the combination, with the weights of the two smoothings, of those of its
smoothings at a crossing.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Finset

variable {b : ℕ} {R : Type*} [CommRing R] {D : UnorientedVirtualTangleDiagram b}
  {c : Fin D.numCrossings}

open Classical in
/-- The states with one smoothing at a crossing give the state sum of the smoothed code, with the
weight of that smoothing. -/
theorem IsSmoothedAt.sum_filter {β : Bool} {G : UnorientedVirtualTangleDiagram b}
    {e : {c' // c' ≠ c} ≃ Fin G.numCrossings} (H : IsSmoothedAt D c β G e) (u v d : R)
    (P : EndPairing b) :
    ∑ B ∈ univ.filter (fun B => c ∈ B ↔ β = true),
      (if ∀ i, generatedSetoid D.edge (D.smoothPartner B) (.inr i) (.inr (P.1 i)) then
        u ^ (D.numCrossings - B.card) * v ^ B.card *
          d ^ (D.numClosed (D.smoothPartner B) + D.numFreeCircles) else 0) =
      (if β then v else u) * G.pairingSum u v d P := by
  simp only [pairingSum, mul_sum, mul_ite, mul_zero]
  have hn : D.numCrossings = G.numCrossings + 1 := by
    have := Fintype.card_congr e
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
      Fintype.card_fin] at this
    have := c.pos
    omega
  refine (sum_bij (fun B _ => smoothedState e β B) (fun B _ => ?_) (fun B _ B' _ h => ?_)
    (fun B hB => ?_) fun B _ => ?_).symm
  · simp [mem_smoothedState_self]
  · ext x
    rw [← mem_smoothedState (e := e) (β := β) B x, h, mem_smoothedState]
  · refine ⟨univ.filter fun x => (e.symm x).1 ∈ B, mem_univ _, ?_⟩
    ext c'
    by_cases hc : c' = c
    · subst hc
      rw [mem_smoothedState_self, (mem_filter.1 hB).2]
    · obtain ⟨x, hx⟩ := e.symm.surjective ⟨c', hc⟩
      rw [show c' = (e.symm x).1 by rw [hx], mem_smoothedState, mem_filter]
      simp
  · have hle : B.card ≤ G.numCrossings := by simpa using B.card_le_univ
    have hcard : (smoothedState e β B).card = (if β then 1 else 0) + B.card := by
      rw [smoothedState, card_union_of_disjoint, card_map]
      · cases β <;> simp
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx'
        cases β <;> simp at hx
        exact (e.symm y).2 hx
    refine if_congr (forall_congr' fun i => H.stateSetoid_iff B (.inr i) (.inr (P.1 i))) ?_ rfl
    rw [H.numClosed_add, hcard, hn]
    cases β
    · simp only [Bool.false_eq_true, if_false, zero_add,
        show G.numCrossings + 1 - B.card = G.numCrossings - B.card + 1 by omega, pow_succ]
      ring
    · simp only [if_true, pow_add, pow_one,
        show G.numCrossings + 1 - (1 + B.card) = G.numCrossings - B.card by omega]
      ring

/-- **The skein relation of the state sum.** -/
theorem pairingSum_eq_add_of_isSmoothedAt {G G' : UnorientedVirtualTangleDiagram b}
    {e : {c' // c' ≠ c} ≃ Fin G.numCrossings} {e' : {c' // c' ≠ c} ≃ Fin G'.numCrossings}
    (H : IsSmoothedAt D c false G e) (H' : IsSmoothedAt D c true G' e') (u v d : R)
    (P : EndPairing b) :
    D.pairingSum u v d P = u * G.pairingSum u v d P + v * G'.pairingSum u v d P := by
  classical
  rw [pairingSum, ← sum_filter_add_sum_filter_not univ (fun B => c ∈ B), add_comm]
  refine congrArg₂ (· + ·) (Eq.trans ?_ (H.sum_filter u v d P))
    (Eq.trans ?_ (H'.sum_filter u v d P)) <;>
    exact sum_congr (filter_congr fun B _ => by simp) fun _ _ => by congr

end Canon.UnorientedVirtualTangleDiagram
