import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Mathlib.Tactic

/-!
# The levels of the self-paired spoke

A graph of eigenvalue `√5` that is a chain up to depth `4`, is stable there and has three simple
branches, one univalent and two of weight `4`, has exactly two vertices of depth `5`: one above
each branch of weight `4`, of weight `√5`. The univalent branch has weight `3`.

## Main results

* `SmallIndexSubfactors.wt_of_leaf_at_four`: the weight of a univalent branch.
* `SmallIndexSubfactors.exists_levels_of_spoke`: the vertices of depth `5`.
-/

open Subfactor.Gap

namespace SmallIndexSubfactors

variable {V : Type*} {G : WGraph V}

/-- Behind a chain of depths `0, …, 3` at `√5` the end of the chain weighs `3√5` and a univalent
simple branch `3`. -/
theorem wt_of_leaf_at_four (h : G.IsGraded √5) {c : ℕ → V} (hc : G.IsChainOf 4 c) {B : V}
    (hB : G.depth B = 4) (hadj : G.adj (c 3) B = 1)
    (hup : ∀ y, G.depth y = 5 → G.adj B y = 0) : G.wt (c 3) = 3 * √5 ∧ G.wt B = 3 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : G.wt (c 3) = 3 * √5 := by
    rw [h.wt_chain_eq_cheb hc 3 (by norm_num), GapArithmetic.cheb_add_two,
      GapArithmetic.cheb_two, GapArithmetic.cheb_one]
    linear_combination √5 * h5
  have e := h.up_add_sum_level (hB : G.depth B = 3 + 1)
  rw [(h.up_eq_zero_iff B).2 fun y hy => hup y (by omega),
    h.level_eq_of_isChainOf hc (by norm_num : 3 < 4), Finset.sum_singleton, h.adj_comm, hadj,
    Nat.cast_one, one_mul, zero_add, h3] at e
  exact ⟨h3, (mul_left_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 5))
    (by linear_combination e)).symm⟩

/-- A simple branch of weight `4` behind a chain of depths `0, …, 3` at `√5` that is stable has
one neighbour of depth `5`, by one edge, of weight `√5`. -/
private theorem exists_up_of_wt_four (h : G.IsGraded √5) {c : ℕ → V} (hc : G.IsChainOf 4 c)
    (hs : IsStableDepth G 4) (h3 : G.wt (c 3) = 3 * √5) {P : V} (hP : G.depth P = 4)
    (hadj : G.adj (c 3) P = 1) (hw : G.wt P = 4) :
    ∃ x, G.depth x = 5 ∧ G.adj P x = 1 ∧ G.wt x = √5 := by
  classical
  have e := h.up_add_sum_level (hP : G.depth P = 3 + 1)
  rw [h.level_eq_of_isChainOf hc (by norm_num : 3 < 4), Finset.sum_singleton, h.adj_comm, hadj,
    Nat.cast_one, one_mul, h3, hw] at e
  have hne : G.up P ≠ 0 := fun h0 => by
    rw [h0] at e
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]
  rw [Ne, h.up_eq_zero_iff P] at hne
  push Not at hne
  obtain ⟨x, hx, hPx⟩ := hne
  rw [hP] at hx
  have h1 := (hs P P x x hP hP hx hx hPx hPx).2
  refine ⟨x, hx, h1, ?_⟩
  have hup : G.up P = G.wt x := by
    rw [WGraph.up, hP, Finset.sum_eq_single_of_mem x (h.mem_level.2 hx), h1, Nat.cast_one, one_mul]
    intro y hy hyx
    by_contra h0
    have hy0 : G.adj P y ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
    exact hyx ((hs P P y x hP hP (h.mem_level.1 hy) hx hy0 hPx).1.1 rfl)
  rw [← hup]
  linarith

/-- **The vertices of depth five of a spoke.** Two simple branches `P`, `Q` of weight `4` next to
a univalent `B`, all behind a chain of depths `0, …, 3` at `√5` that is stable at depth `4`, carry
the only two vertices of depth `5`. -/
theorem exists_levels_of_spoke (h : G.IsGraded √5) {c : ℕ → V} (hc : G.IsChainOf 4 c)
    {B P Q : V} (hPQ : P ≠ Q) (hlev : ∀ w, G.depth w = 4 ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, G.depth w = 4 → G.adj (c 3) w = 1) (hB : ∀ y, G.depth y = 5 → G.adj B y = 0)
    (hs : IsStableDepth G 4) (hP : G.wt P = 4) (hQ : G.wt Q = 4) :
    ∃ x y, x ≠ y ∧ (∀ w, G.depth w = 5 ↔ w = x ∨ w = y) ∧ G.adj P x = 1 ∧ G.adj Q y = 1 ∧
      G.adj P y = 0 ∧ G.adj Q x = 0 ∧ G.wt x = √5 ∧ G.wt y = √5 := by
  have hPd := (hlev P).2 (Or.inr (Or.inl rfl))
  have hQd := (hlev Q).2 (Or.inr (Or.inr rfl))
  have hBd := (hlev B).2 (Or.inl rfl)
  have h3 := (wt_of_leaf_at_four h hc hBd (hdown B hBd) hB).1
  obtain ⟨x, hx, hPx, hxw⟩ := exists_up_of_wt_four h hc hs h3 hPd (hdown P hPd) hP
  obtain ⟨y, hy, hQy, hyw⟩ := exists_up_of_wt_four h hc hs h3 hQd (hdown Q hQd) hQ
  have hPy : G.adj P y = 0 := by
    by_contra h0
    exact hPQ ((hs P Q y y hPd hQd hy hy h0 (by rw [hQy]; norm_num)).1.2 rfl)
  have hQx : G.adj Q x = 0 := by
    by_contra h0
    exact hPQ ((hs P Q x x hPd hQd hx hx (by rw [hPx]; norm_num) h0).1.2 rfl)
  refine ⟨x, y, fun hxy => ?_, fun w => ⟨fun hw => ?_, ?_⟩, hPx, hQy, hPy, hQx, hxw, hyw⟩
  · rw [← hxy, hPx] at hPy
    exact one_ne_zero hPy
  · obtain ⟨u, hu, huw⟩ := h.exists_parent w (by omega)
    rcases (hlev u).1 (by omega) with rfl | rfl | rfl
    · exact absurd (hB w hw) huw
    · exact Or.inl ((hs u u w x hPd hPd hw hx huw (by rw [hPx]; norm_num)).1.1 rfl)
    · exact Or.inr ((hs u u w y hQd hQd hw hy huw (by rw [hQy]; norm_num)).1.1 rfl)
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

end SmallIndexSubfactors
