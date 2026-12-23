/-
Every invariant multicurve is short in some state near the bound of a displaced marking.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Systole

/-!
# Retraction to an invariant multicurve

A marking which every member of the tuple moves a little gives, for every invariant multicurve, a
state of a bound that does not depend on the lengths of the multicurve in the marking: in each
piece off the multicurve take a curve crossed least by the family of the marking; the ball of
these curves crosses boundedly, so either it fills and is completed by the twists of the marking,
or an invariant multicurve next to it is strictly larger, and a state of that one serves.

## Main results

* `NormalSurfaces.Conjugacy.Toolkit.exists_retract`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy

namespace Toolkit

variable {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {H : ℕ} {f : ℕ → ℕ}
  (T : Toolkit A Γ H f) {r : ℕ} {φ : Fin r → A} {C : Finset Γ} {N : ℕ} {a : A}

include T

/-- In every piece off an invariant multicurve a least curve for a marking moved at most `N`: the
balls of these curves are small and cross boundedly, whatever the lengths of the multicurve. -/
theorem exists_least_balls (hC : T.IsSystem φ C) (hH : H ≤ N) (hr : r ≤ N) (hN : 4 ≤ N)
    (ha : ∀ i, T.Near N a (φ i * a)) :
    ∃ P : Finset Γ, (∀ c, T.Off C c → ∃ p ∈ P, T.Linked C c p) ∧
      (∀ p ∈ orbitBall φ P H, T.Off C p) ∧ (orbitBall φ P H).card ≤ f^[7] N ∧
      ∀ p ∈ orbitBall φ P (H + 1), ∀ q ∈ orbitBall φ P (H + 1), T.inter p q ≤ f^[7] N := by
  classical
  obtain ⟨Q, hQcard, hQ, hQpieces⟩ := T.exists_pieces hC.1
  set W := T.weight (T.family a) with hW
  have hleast : ∀ q, ∃ c, T.Linked C q c ∧ ∀ e, T.Linked C q e → W c ≤ W e := by
    intro q
    have h : ∃ v, ∃ c, T.Linked C q c ∧ W c = v := ⟨_, q, Relation.ReflTransGen.refl, rfl⟩
    obtain ⟨c, hc, hcv⟩ := Nat.find_spec h
    exact ⟨c, hc, fun e he => hcv ▸ Nat.find_min' h ⟨e, he, rfl⟩⟩
  choose c hc hcmin using hleast
  have ha₀ : T.IsState φ N ∅ a := ⟨ha, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  set K := f H * (N * f H) with hK
  have hfH : f H ≤ f^[1] N := T.f_le_iterate hH
  have hK1 : 1 ≤ K := by
    have h : 1 ≤ f H :=
      le_trans (by omega) (T.op_le_f (Nat.zero_le H) (Nat.zero_le H)).2.2
    exact Nat.mul_pos h (Nat.mul_pos (by omega) h)
  have hK' : K ≤ f^[3] N := T.mul_le hfH (T.mul_le (k := 0) le_rfl hfH)
  have hP : ∀ p ∈ Q.image c, T.Off C p ∧ ∀ e, T.Linked C p e → W p ≤ W e := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨T.off_of_linked (hQ q hq) (hc q), fun e he => hcmin q e ((hc q).trans he)⟩
  have hball := fun j p (hp : p ∈ orbitBall φ (Q.image c) j) =>
    T.ball_le_of_least hC hK1 (T.weight_smul_le ha₀) hP j hp
  refine ⟨Q.image c, fun d hd => ?_, fun p hp => (hball H p hp).1, ?_, fun p hp q hq => ?_⟩
  · obtain ⟨q, hq, hqd⟩ := hQpieces d hd
    exact ⟨c q, Finset.mem_image_of_mem _ hq, (T.linked_symm hqd).trans (hc q)⟩
  · refine ((card_orbitBall_le _ H).trans (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans hQcard))).trans ?_
    have h1 : 2 * r + 1 ≤ f^[1] N := by
      have h := T.add_le (k := 0) (l := 0) hr hr
      calc 2 * r + 1 ≤ r + r + 2 := by omega
        _ ≤ f^[1] N := h
    exact (T.mul_le (k := 0) hH (T.pow_le (l := 0) h1 hH)).trans
      (T.iterate_le_iterate (by omega) le_rfl)
  · obtain ⟨hpo, hpl⟩ := hball _ p hp
    obtain ⟨hqo, hql⟩ := hball _ q hq
    by_cases h0 : T.inter p q = 0
    · rw [h0]; exact Nat.zero_le _
    have hpq := T.linked_of_inter_ne_zero hpo hqo h0
    have hexp : 2 * (H + 1) ≤ f^[1] N := by
      have h := T.add_le (k := 0) (l := 0) hH hH
      calc 2 * (H + 1) = H + H + 2 := by ring
        _ ≤ f^[1] N := h
    refine (T.inter_le_of_systole (N := f^[4] N) (R := K ^ (2 * (H + 1))) (T.family a) ∅ 1 0
      (W (c p)) hC.1 hpo hpq (T.one_le_weight_family a _)
      (fun e he => by rw [one_mul, Nat.zero_mul, Nat.add_zero]; exact hcmin p e he)
      (by rw [one_mul, Nat.zero_mul, Nat.add_zero]; exact hpl _ (hc p))
      (by rw [one_mul, Nat.zero_mul, Nat.add_zero]
          exact hql _ ((T.linked_symm hpq).trans (hc p)))
      (T.pow_le hK' hexp) (hH.trans (T.le_iterate 4 N))).trans ?_
    rw [← Function.iterate_succ_apply' f]
    exact T.iterate_le_iterate (by omega) le_rfl

/-- **Retraction.** For every invariant multicurve a marking which the tuple moves at most `N`
gives a state of bound `f^[8] N`. -/
theorem exists_retract (hC : T.IsSystem φ C) (hH : H ≤ N) (hr : r ≤ N) (hN : 4 ≤ N)
    (ha : ∀ i, T.Near N a (φ i * a)) : ∃ m, T.IsState φ (f^[8] N) C m := by
  obtain ⟨d, hd⟩ : ∃ d, H ≤ C.card + d := ⟨H, Nat.le_add_left _ _⟩
  induction d using Nat.strong_induction_on generalizing C with
  | _ d ih =>
    obtain ⟨P, hmeet, hoff, hcard, hinter⟩ := T.exists_least_balls hC hH hr hN ha
    have h7 := T.le_iterate 7 N
    rcases T.fills_or_exists_system P hC hoff hmeet with hF | ⟨C', hC', hlt, -⟩
    · have hsub := subset_orbitBall_succ (φ := φ) P H
      obtain ⟨m, hm, -⟩ := T.exists_complete (orbitBall φ P H) (hH.trans h7) hC
        (fun i => T.near_mono (ha i) h7) hoff hF hcard
        (fun p hp q hq => hinter p (hsub hp) q (hsub hq))
        (fun i p hp q hq => hinter p (hsub hp) _ ((smul_mem_orbitBall hq i).1))
      exact ⟨m, by rwa [← Function.iterate_succ_apply' f] at hm⟩
    · have h1 := Finset.card_lt_card hlt
      have h2 := T.card_le hC'.1
      obtain ⟨m, hm⟩ := ih (d - 1) (by omega) hC' (by omega)
      exact ⟨m, T.isState_subset hm hlt.subset⟩

end Toolkit

end NormalSurfaces.Conjugacy
