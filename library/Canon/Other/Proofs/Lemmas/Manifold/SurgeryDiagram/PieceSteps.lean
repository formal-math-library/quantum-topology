import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces

/-!
# The pieces of a closed braid by their steps

The piece that begins at a tunnel takes one step more than it has places before the next tunnel
(`BraidSurgery.pieceLength`). Counted in steps of the flow, pieces share no place, a place on a
strand with a tunnel lies on a piece, and each tunnel is the end of one piece.

## Main definitions

* `Canon.BraidSurgery.tunnel`: the place at which a piece begins;
* `Canon.BraidSurgery.pieceSteps`: the number of its steps.

## Main results

* `Canon.BraidSurgery.bridges_eq`, `Canon.BraidSurgery.flow_pow_pieceSteps`: the list of bridges
  and the end of a piece;
* `Canon.BraidSurgery.eq_of_flow_pow_eq`: the pieces share no place;
* `Canon.BraidSurgery.bijective_stop`: the ends.
-/

namespace Canon.BraidSurgery

open Equiv

variable {n : ℕ} (v : BraidWord (n + 1))

/-- The place at which the piece of a letter begins. -/
def tunnel (t : Fin v.length) : Place v := (t, overPos v t)

theorem isTunnel_tunnel (t : Fin v.length) : isTunnel v (tunnel v t) = true := isTunnel_iff.2 rfl

/-- The number of steps of the piece that begins at a letter. -/
def pieceSteps (t : Fin v.length) : ℕ := pieceLength v t + 1

theorem placeAfter_eq_pow (t : Fin v.length) (i : ℕ) :
    placeAfter v t i = (flow v ^ (i + 1)) (tunnel v t) := by
  rw [placeAfter, Perm.iterate_eq_pow]
  rfl

/-- Inside a piece there is no tunnel. -/
theorem isTunnel_flow_pow {t : Fin v.length} {j : ℕ} (h0 : 0 < j) (hj : j < pieceSteps v t) :
    isTunnel v ((flow v ^ j) (tunnel v t)) = false := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← placeAfter_eq_pow]
  exact Bool.eq_false_iff.2 (not_isTunnel_placeAfter (by unfold pieceSteps at hj; omega))

/-- A piece ends at the tunnel where it stops. -/
theorem flow_pow_pieceSteps (t : Fin v.length) :
    (flow v ^ pieceSteps v t) (tunnel v t) = tunnel v (stop v t) := by
  rw [pieceSteps, ← placeAfter_eq_pow, (bridges_eq_and_stop_eq t).2]
  exact Prod.ext rfl (isTunnel_iff.1 (isTunnel_placeAfter_pieceLength t))

/-- The bridges of a piece, by its steps. -/
theorem bridges_eq (t : Fin v.length) :
    bridges v t = ((List.range' 1 (pieceSteps v t - 1)).map
      fun j => (flow v ^ j) (tunnel v t)).filterMap (bridge? v) := by
  rw [(bridges_eq_and_stop_eq t).1, pieceSteps,
    Nat.add_sub_cancel (n := pieceLength v t), List.range'_eq_map_range,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [placeAfter_eq_pow, Function.comp_apply, add_comm 1 i]

private theorem eq_of_flow_pow_eq_of_le {t t' : Fin v.length} {j j' : ℕ} (hjj : j ≤ j')
    (hj' : j' < pieceSteps v t')
    (h : (flow v ^ j) (tunnel v t) = (flow v ^ j') (tunnel v t')) : t = t' ∧ j = j' := by
  have hx : (flow v ^ (j' - j)) (tunnel v t') = tunnel v t := by
    apply (flow v ^ j).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hjj, h]
  rcases Nat.eq_zero_or_pos (j' - j) with h0 | h0
  · rw [h0] at hx
    exact ⟨(congrArg Prod.fst hx).symm, by omega⟩
  · have := isTunnel_flow_pow v h0 (show j' - j < pieceSteps v t' by omega)
    rw [hx, isTunnel_tunnel] at this
    exact absurd this (by simp)

/-- Pieces share no place. -/
theorem eq_of_flow_pow_eq {t t' : Fin v.length} {j j' : ℕ} (hj : j < pieceSteps v t)
    (hj' : j' < pieceSteps v t')
    (h : (flow v ^ j) (tunnel v t) = (flow v ^ j') (tunnel v t')) : t = t' ∧ j = j' := by
  rcases le_total j j' with hjj | hjj
  · exact eq_of_flow_pow_eq_of_le v hjj hj' h
  · exact (eq_of_flow_pow_eq_of_le v hjj hj h.symm).imp Eq.symm Eq.symm

/-- Each tunnel is the end of one piece. -/
theorem bijective_stop : Function.Bijective (stop v) := by
  refine Finite.injective_iff_bijective.1 fun t t' h => ?_
  have he : (flow v ^ pieceSteps v t) (tunnel v t) = (flow v ^ pieceSteps v t') (tunnel v t') := by
    rw [flow_pow_pieceSteps, flow_pow_pieceSteps, h]
  rw [pieceSteps, pieceSteps, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply] at he
  exact (eq_of_flow_pow_eq v (Nat.lt_succ_self _) (Nat.lt_succ_self _) ((flow v).injective he)).1

end Canon.BraidSurgery
