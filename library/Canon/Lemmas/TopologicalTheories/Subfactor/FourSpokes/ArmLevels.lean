import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafSpoke

/-!
# The depths of a graph made of finite arms

Let a graded graph be stable from depth `n` on and let the vertices `A i` of depth `n` have the
weights `cheb (l i) e i` and weight `d cheb (l i) e i - cheb (l i + 1) e i` above them. Then the
part of the graph from depth `n` on consists of paths, the one from `A i` with `l i` edges: the
depth `n + j` has as many vertices as there are `i` with `j ≤ l i`.

## Main results

* `FarTopology.Subf.card_level_of_arms`: the numbers of vertices.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors

namespace FarTopology.Subf

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- **The depths of arms.** -/
theorem card_level_of_arms (g : G.IsGraded d) (hd : 2 < d) {n : ℕ}
    (hs : ∀ l, n ≤ l → IsStableDepth G l) {ι : Type*} [Fintype ι] {A : ι → V}
    (hA : Function.Injective A) (hlev : ∀ w, G.depth w = n ↔ ∃ i, A i = w) {l : ι → ℕ}
    {e : ι → ℝ} (he : ∀ i, 0 < e i) (hw : ∀ i, G.wt (A i) = cheb d (l i) * e i)
    (hup : ∀ i, G.up (A i) = d * (cheb d (l i) * e i) - cheb d (l i + 1) * e i) (j : ℕ) :
    (G.level (n + j)).card = (Finset.univ.filter fun i => j ≤ l i).card := by
  classical
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  suffices h : ∀ j, ∃ W : ι → V, (∀ i, j ≤ l i → G.depth (W i) = n + j ∧
      G.wt (W i) = cheb d (l i - j) * e i ∧
      G.up (W i) = d * (cheb d (l i - j) * e i) - cheb d (l i - j + 1) * e i) ∧
      (∀ i i', j ≤ l i → j ≤ l i' → W i = W i' → i = i') ∧
      ∀ w, G.depth w = n + j → ∃ i, j ≤ l i ∧ W i = w by
    obtain ⟨W, hW, hinj, hsurj⟩ := h j
    refine (Finset.card_bij (fun i _ => W i) (fun i hi => g.mem_level.2
      (hW i (Finset.mem_filter.1 hi).2).1) (fun i hi i' hi' => hinj i i'
        (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2) fun w hw => ?_).symm
    obtain ⟨i, hi, rfl⟩ := hsurj w (g.mem_level.1 hw)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩
  intro j
  induction j with
  | zero =>
    exact ⟨A, fun i _ => ⟨(hlev _).2 ⟨i, rfl⟩, hw i, hup i⟩, fun i i' _ _ h => hA h,
      fun w hw' => by obtain ⟨i, rfl⟩ := (hlev w).1 hw'; exact ⟨i, Nat.zero_le _, rfl⟩⟩
  | succ j ih =>
    obtain ⟨W, hW, hinj, hsurj⟩ := ih
    have hzero : ∀ i, j = l i → G.up (W i) = 0 := fun i hi => by
      obtain ⟨-, -, h3⟩ := hW i hi.le
      rw [h3, show l i - j = 0 by omega, cheb_zero, zero_add, cheb_one]
      ring
    have hnext : ∀ i, j + 1 ≤ l i → G.up (W i) = cheb d (l i - (j + 1)) * e i := fun i hi => by
      obtain ⟨-, -, h3⟩ := hW i (by omega)
      rw [h3, show l i - j = l i - (j + 1) + 1 by omega,
        show l i - (j + 1) + 1 + 1 = l i - (j + 1) + 2 by rfl, cheb_add_two]
      ring
    have hchild : ∀ i, j + 1 ≤ l i →
        ∃ y, G.depth y = n + (j + 1) ∧ G.adj (W i) y ≠ 0 := fun i hi => by
      by_contra hcon
      push Not at hcon
      have hne : G.up (W i) ≠ 0 := by
        rw [hnext i hi]
        exact (mul_pos (hpos _) (he i)).ne'
      refine hne ((g.up_eq_zero_iff _).2 fun y hy => hcon y ?_)
      rw [hy, (hW i (by omega)).1]
      omega
    choose y hy hadj using hchild
    refine ⟨fun i => if h : j + 1 ≤ l i then y i h else A i, fun i hi => ?_, fun i i' hi hi' h => ?_,
      fun w hw => ?_⟩
    · simp only [dif_pos hi]
      obtain ⟨hWd, hWw, -⟩ := hW i (by omega)
      have hst := hs (n + j) (Nat.le_add_right n j)
      have hone : G.adj (W i) (y i hi) = 1 :=
        (hst _ _ _ _ hWd hWd (hy i hi) (hy i hi) (hadj i hi) (hadj i hi)).2
      have hupW : G.up (W i) = G.wt (y i hi) := by
        rw [WGraph.up, hWd, Finset.sum_eq_single_of_mem (y i hi)
          (g.mem_level.2 (by rw [hy i hi]; omega)), hone, Nat.cast_one, one_mul]
        intro z hz hzy
        by_contra h0
        have hz0 : G.adj (W i) z ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
        have hzd : G.depth z = n + (j + 1) := by rw [g.mem_level.1 hz]; omega
        exact hzy ((hst _ _ _ _ hWd hWd hzd (hy i hi) hz0 (hadj i hi)).1.1 rfl)
      refine ⟨hy i hi, by rw [← hupW, hnext i hi], ?_⟩
      rw [up_spoke_vertex g (k := n + j) (a := G.wt (W i)) (hy i hi) ?_, ← hupW, hnext i hi, hWw,
        show l i - j = l i - (j + 1) + 1 by omega]
      rw [Finset.sum_eq_single_of_mem (W i) (g.mem_level.2 hWd), g.adj_comm, hone, Nat.cast_one,
        one_mul]
      intro z hz hzW
      by_contra h0
      have hz0 : G.adj z (y i hi) ≠ 0 := fun h1 => h0 (by
        rw [g.adj_comm, h1, Nat.cast_zero, zero_mul])
      exact hzW ((hst _ _ _ _ (g.mem_level.1 hz) hWd (hy i hi) (hy i hi) hz0 (hadj i hi)).1.2 rfl)
    · simp only [dif_pos hi, dif_pos hi'] at h
      refine hinj i i' (by omega) (by omega) ?_
      exact (hs (n + j) (Nat.le_add_right n j) _ _ _ _ (hW i (by omega)).1 (hW i' (by omega)).1
        (hy i hi) (hy i' hi') (hadj i hi) (hadj i' hi')).1.2 h
    · obtain ⟨u, hu, huw⟩ := g.exists_parent w (by omega)
      obtain ⟨i, hi, rfl⟩ := hsurj u (by omega)
      have hi' : j + 1 ≤ l i := by
        by_contra hlt
        exact huw ((g.up_eq_zero_iff _).1 (hzero i (by omega)) w (by omega))
      refine ⟨i, hi', ?_⟩
      simp only [dif_pos hi']
      exact ((hs (n + j) (Nat.le_add_right n j) _ _ _ _ (hW i hi).1 (hW i hi).1
        (hy i hi') hw (hadj i hi') huw).1.1 rfl)

end FarTopology.Subf
