import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive

/-!
# The long arm of a spoke with two univalent arms

Let a graded graph of eigenvalue `d ≥ 2` be a chain up to depth `n` with three vertices there, two
of them univalent, let it be stable at `n` and above, and let the third branch weigh as much as
the vertex before the centre. Then this branch repeats the chain backwards: at depth `n + j` it
has one vertex, of weight `cheb d (n - 2 - j)`, and the graph ends at depth `2 n - 2`.

## Main results

* `SmallIndexSubfactors.exists_spoke_vertex`: the vertices of the arm.
* `SmallIndexSubfactors.depth_lt_of_spoke`: the end of the graph.
-/

open GapArithmetic Subfactor.Gap

namespace SmallIndexSubfactors

variable {V : Type*} {G : WGraph V} {d : ℝ} {n : ℕ} {c : ℕ → V} {P B C : V}

/-- The equation at a vertex of the arm. -/
theorem up_spoke_vertex (g : G.IsGraded d) {k : ℕ} {x : V} {a : ℝ} (hx : G.depth x = k + 1)
    (hsum : ∑ z ∈ G.level k, (G.adj x z : ℝ) * G.wt z = a) :
    G.up x = d * G.wt x - a := by
  have h := g.up_add_sum_level hx
  rw [hsum] at h
  linarith

/-- **The arm repeats the chain backwards.** -/
theorem exists_spoke_vertex (g : G.IsGraded d) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hc : G.IsChainOf n c) (hs : ∀ l, n ≤ l → IsStableDepth G l)
    (hlev : ∀ w, G.depth w = n ↔ w = P ∨ w = B ∨ w = C) (hP : G.adj (c (n - 1)) P = 1)
    (hB : ∀ y, G.depth y = n + 1 → G.adj B y = 0) (hC : ∀ y, G.depth y = n + 1 → G.adj C y = 0)
    (hwt : G.wt P = cheb d (n - 2)) : ∀ j, j ≤ n - 2 →
      ∃ x, G.depth x = n + j ∧ G.wt x = cheb d (n - 2 - j) ∧ G.up x = d * G.wt x -
        cheb d (n - 1 - j) ∧ ∀ y, G.depth y = n + j → y = x ∨ j = 0 ∧ (y = B ∨ y = C) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨P, (hlev P).2 (Or.inl rfl), hwt, ?_, fun y hy => ?_⟩
    · refine up_spoke_vertex g (k := n - 1) (by rw [(hlev P).2 (Or.inl rfl)]; omega) ?_
      rw [g.level_eq_of_isChainOf hc (by omega), Finset.sum_singleton, g.adj_comm, hP,
        Nat.cast_one, one_mul, g.wt_chain_eq_cheb hc _ (by omega), Nat.sub_zero]
    · exact ((hlev y).1 hy).imp_right fun h => ⟨rfl, h⟩
  | succ j ih =>
    intro hj
    obtain ⟨x, hxd, hxw, hxu, hxall⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n - 2 - j = k + 1 := ⟨n - 3 - j, by omega⟩
    have hk' : n - 1 - j = k + 2 := by omega
    rw [hk] at hxw
    rw [hxw, hk', cheb_add_two, sub_sub_cancel] at hxu
    have hpos := (cheb_pos_and_le_succ hd k).1
    obtain ⟨y, hy, hxy⟩ : ∃ y, G.depth y = G.depth x + 1 ∧ G.adj x y ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [(g.up_eq_zero_iff x).2 h0] at hxu
      linarith
    rw [hxd] at hy
    have hst := hs (n + j) (by omega)
    have hone := (hst x x y y hxd hxd (by omega) (by omega) hxy hxy).2
    have hup : G.up x = G.wt y := by
      rw [WGraph.up, hxd, Finset.sum_eq_single_of_mem y (g.mem_level.2 hy), hone, Nat.cast_one,
        one_mul]
      intro z hz hzy
      by_contra h0
      have hz0 : G.adj x z ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
      exact hzy ((hst x x z y hxd hxd (g.mem_level.1 hz) (by omega) hz0 hxy).1.1 rfl)
    have hwy : G.wt y = cheb d (n - 2 - (j + 1)) := by
      rw [← hup, hxu, show n - 2 - (j + 1) = k by omega]
    refine ⟨y, by omega, hwy, ?_, fun z hz => Or.inl ?_⟩
    · refine up_spoke_vertex g (k := n + j) (by omega) ?_
      rw [Finset.sum_eq_single_of_mem x (g.mem_level.2 hxd), g.adj_comm, hone, Nat.cast_one,
        one_mul, hxw, show n - 1 - (j + 1) = k + 1 by omega]
      intro z hz hzx
      by_contra h0
      have hz0 : G.adj z y ≠ 0 := fun h1 => h0 (by rw [g.adj_comm, h1, Nat.cast_zero, zero_mul])
      exact hzx ((hst z x y y (g.mem_level.1 hz) hxd (by omega) (by omega) hz0 hxy).1.2 rfl)
    · obtain ⟨w, hw, hwz⟩ := g.exists_parent z (by omega)
      have hw' : G.depth w = n + j := by omega
      rcases hxall w hw' with rfl | ⟨rfl, rfl | rfl⟩
      · exact (hst w w z y hw' hxd (by omega) (by omega) hwz hxy).1.1 rfl
      · exact absurd (hB z (by omega)) hwz
      · exact absurd (hC z (by omega)) hwz

/-- **The graph ends at depth `2 n - 2`.** -/
theorem depth_lt_of_spoke (g : G.IsGraded d) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hc : G.IsChainOf n c) (hs : ∀ l, n ≤ l → IsStableDepth G l)
    (hlev : ∀ w, G.depth w = n ↔ w = P ∨ w = B ∨ w = C) (hP : G.adj (c (n - 1)) P = 1)
    (hB : ∀ y, G.depth y = n + 1 → G.adj B y = 0) (hC : ∀ y, G.depth y = n + 1 → G.adj C y = 0)
    (hwt : G.wt P = cheb d (n - 2)) (v : V) : G.depth v < 2 * n - 1 := by
  classical
  obtain ⟨x, hxd, hxw, hxu, hxall⟩ :=
    exists_spoke_vertex g hd hn hc hs hlev hP hB hC hwt (n - 2) le_rfl
  rw [hxw, Nat.sub_self, show n - 1 - (n - 2) = 1 by omega, cheb_zero, cheb_one, mul_one,
    sub_self] at hxu
  induction i : G.depth v using Nat.strong_induction_on generalizing v with
  | _ i ih =>
    subst i
    by_contra h
    obtain ⟨w, hw, hwv⟩ := g.exists_parent v (by omega)
    rcases Nat.lt_or_ge (G.depth v) (2 * n) with hlt | hge
    · rcases hxall w (by omega) with rfl | ⟨hj, rfl | rfl⟩
      · exact hwv ((g.up_eq_zero_iff _).1 hxu v (by omega))
      · exact absurd (hB v (by omega)) hwv
      · exact absurd (hC v (by omega)) hwv
    · exact absurd (ih (G.depth w) (by omega) w rfl) (by omega)

end SmallIndexSubfactors
