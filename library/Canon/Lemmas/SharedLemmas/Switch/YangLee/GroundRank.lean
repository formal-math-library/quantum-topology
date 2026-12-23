import Canon.Lemmas.SharedLemmas.Switch.YangLee.Reduction
import Canon.Lemmas.SharedLemmas.Switch.YangLee.TorusCommute
import Canon.Lemmas.SharedLemmas.Switch.YangLee.Transpose
import Canon.Lemmas.SharedLemmas.Switch.YangLee.TwoByTwo

/-!
# Four ground states on every honeycomb torus

Columns of faces can be removed one by one down to two, keeping commutation of the loops and the
rank of the ground states. Doing this in both directions leads from any torus with at least three
cells each way to the torus of `2 × 2` cells, whose ground states have rank four.
-/

namespace SharedLemmas.GoldenNet

open YangLeeNet

variable {K : Type*} [CommRing K] (p : Param K)

/-- Removing columns down to two keeps commuting loops and the rank of the ground states. -/
theorem reduce_to_two (h0 : IsUnit (1 + p.d ^ 2)) {a : ℕ} [NeZero a] (ha : a ≠ 1) (b : ℕ)
    (hb : 2 ≤ b) :
    LoopsCommute p (a := a) (b := b) ha (by omega) →
      LoopsCommute p (a := a) (b := 2) ha (by omega) ∧
        Module.finrank K (groundStates p (a := a) (b := b) ha (by omega)) =
          Module.finrank K (groundStates p (a := a) (b := 2) ha (by omega)) := by
  induction b, hb using Nat.le_induction with
  | base => exact fun h => ⟨h, rfl⟩
  | succ m hm IH =>
    intro h
    have : NeZero m := ⟨by omega⟩
    obtain ⟨h2, hr⟩ := IH (loopsCommute_small p ha hm h h0)
    exact ⟨h2, (finrank_groundStates_small p ha hm h h0).trans hr⟩

/-- On a torus with at least three cells in both directions the ground states have rank four. -/
theorem finrank_groundStates {F : Type*} [Field F] [CharZero F] (q : Param F) {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Module.finrank F (groundStates q (a := a) (b := b) (by omega) (by omega)) = 4 := by
  have h0 : IsUnit (1 + q.d ^ 2) := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have hd : q.d = -2 := by linear_combination h - q.d_sq
    rw [hd] at h
    norm_num at h
  have : NeZero a := ⟨by omega⟩
  obtain ⟨h1, r1⟩ := reduce_to_two q h0 (by omega : a ≠ 1) b (by omega)
    fun f g φ _ => loop_face_comm q ha hb f g φ
  obtain ⟨h2, r2⟩ := reduce_to_two q h0 (by omega : (2 : ℕ) ≠ 1) a (by omega)
    h1.transpose
  rw [r1, finrank_groundStates_transpose q, r2]
  exact finrank_groundStates_two q _ _ h2

end SharedLemmas.GoldenNet
