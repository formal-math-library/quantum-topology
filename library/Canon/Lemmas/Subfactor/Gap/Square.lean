import Canon.Lemmas.Subfactor.Gap.Level

/-!
# No multiplicities above a fork

A weighted graded graph with eigenvalue `d`, `4 < d ^ 2 < (5 + √13) / 2`, that forks at depth
`n + 2` has no multiplicities at the next level: every vertex of depth `n + 3` is joined to
exactly one of the two vertices of the fork, by one edge. A vertex joined to both would close a
square with a pendant edge, which forces `(d ^ 2) ^ 2 - 5 * d ^ 2 + 2 ≥ 0`, and a double edge
forces `d ^ 2 ≥ 5`; both follow from the local inequalities at the vertices involved.

## Main results

* `Subfactor.Gap.WGraph.IsFork.adj_add_adj`: above a fork, every vertex of the next level is
  joined to exactly one of the two vertices of the fork, by one edge.
-/

open Finset

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- The arithmetic of a square with a pendant edge: a vertex of weight `w` joined to both
vertices of a fork, of weights `a` and `b`, above the end of a chain of weight `C` whose
predecessor has weight `C'`. -/
private theorem false_of_square {C C' a b w : ℝ} (hd : 2 < d)
    (hgap : (d ^ 2) ^ 2 - 5 * d ^ 2 + 2 < 0) (hC : 0 < C) (hC' : C ≤ d * C')
    (hab : a + b + C' ≤ d * C) (hw : a + b ≤ d * w) (ha : C + w ≤ d * a) (hb : C + w ≤ d * b) :
    False := by
  have hd0 : 0 < d := by linarith
  have h1 : 2 * C + 2 * w ≤ d * (a + b) := by linarith
  have h2 : 2 * d * C + 2 * (a + b) ≤ d ^ 2 * (a + b) := by nlinarith
  have h3 : d * (a + b) ≤ (d ^ 2 - 1) * C := by nlinarith
  have h4 : 2 * d ^ 2 * C ≤ (d ^ 2 - 2) * (d * (a + b)) := by nlinarith
  have h5 : (d ^ 2 - 2) * (d * (a + b)) ≤ (d ^ 2 - 2) * ((d ^ 2 - 1) * C) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  nlinarith

/-- The arithmetic of a double edge: a vertex of weight `w` joined by two edges to a vertex of
weight `a` of a fork, the other vertex of the fork having weight `b`, above the end of a chain of
weight `C` whose predecessor has weight `C'`. -/
private theorem false_of_double {C C' a b w : ℝ} (hd : 2 < d) (hs : d ^ 2 < 5) (hC' : 0 < C')
    (hab : a + b + C' ≤ d * C) (ha0 : 0 < a) (hb0 : 0 < b) (hw : 2 * a ≤ d * w)
    (ha : C + 2 * w ≤ d * a) : False := by
  have hd0 : 0 < d := by linarith
  have h1 : d * C + 4 * a ≤ d ^ 2 * a := by nlinarith
  nlinarith

/-- Above a fork there are no multiplicities: every vertex of the next level is joined to exactly
one of `P`, `Q`, by one edge. -/
theorem WGraph.IsFork.adj_add_adj {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q)
    (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) {y : V}
    (hy : G.depth y = n + 3) : G.adj P y + G.adj Q y = 1 := by
  classical
  have hd2 : 2 < d := by nlinarith
  have hgap := sq_sub_five_mul_add_three_neg hd hd'
  have hs : d ^ 2 < 5 := by nlinarith
  -- the vertices involved and their depths
  have hx : G.depth (c (n + 1)) = n + 1 := (hf.chain.1 (n + 1) (by omega)).1
  have hx' : G.depth (c n) = n := (hf.chain.1 n (by omega)).1
  have hxx' : G.adj (c n) (c (n + 1)) = 1 := hf.chain.2 n (by omega)
  have hPx : G.adj P (c (n + 1)) = 1 := by rw [h.adj_comm, hf.adj_left]
  have hQx : G.adj Q (c (n + 1)) = 1 := by rw [h.adj_comm, hf.adj_right]
  have hxy : c (n + 1) ≠ y := fun e => by rw [e] at hx; omega
  have hx'P : c n ≠ P := fun e => by rw [e, hf.depth_left] at hx'; omega
  have hx'Q : c n ≠ Q := fun e => by rw [e, hf.depth_right] at hx'; omega
  -- the local inequalities
  have hCC' := h.sum_adj_mul_wt_le (c n) {c (n + 1)}
  rw [sum_singleton, hxx'] at hCC'
  have hab := h.sum_adj_mul_wt_le (c (n + 1)) {c n, P, Q}
  rw [sum_insert (by simp [hx'P, hx'Q]), sum_pair hf.ne, hf.adj_left, hf.adj_right,
    h.adj_comm, hxx'] at hab
  have eP := h.sum_adj_mul_wt_le P {c (n + 1), y}
  rw [sum_pair hxy, hPx] at eP
  have eQ := h.sum_adj_mul_wt_le Q {c (n + 1), y}
  rw [sum_pair hxy, hQx] at eQ
  have ey := h.sum_adj_mul_wt_le y {P, Q}
  rw [sum_pair hf.ne, h.adj_comm y P, h.adj_comm y Q] at ey
  push_cast at hCC' hab eP eQ
  have hC := h.wt_pos (c (n + 1))
  have hC' := h.wt_pos (c n)
  have ha0 := h.wt_pos P
  have hb0 := h.wt_pos Q
  have hw0 := h.wt_pos y
  have hp0 : (0 : ℝ) ≤ G.adj P y := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ G.adj Q y := Nat.cast_nonneg _
  -- a parent exists
  obtain ⟨u, hu, hadj⟩ := h.exists_parent y (by omega)
  have hu' : u = P ∨ u = Q := (hf.depth_iff u).1 (by omega)
  have hpq : G.adj P y ≠ 0 ∨ G.adj Q y ≠ 0 := by
    rcases hu' with rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
  -- no common child
  have hcommon : ¬ (1 ≤ G.adj P y ∧ 1 ≤ G.adj Q y) := by
    rintro ⟨hp, hq⟩
    have hp1 : (1 : ℝ) ≤ G.adj P y := by exact_mod_cast hp
    have hq1 : (1 : ℝ) ≤ G.adj Q y := by exact_mod_cast hq
    refine false_of_square (C := G.wt (c (n + 1))) (C' := G.wt (c n)) (a := G.wt P)
      (b := G.wt Q) (w := G.wt y) hd2 (by linarith) hC (by linarith) (by linarith) ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · nlinarith
  -- no double edge
  have hdoubleP : ¬ 2 ≤ G.adj P y := by
    intro hp
    have hp2 : (2 : ℝ) ≤ G.adj P y := by exact_mod_cast hp
    refine false_of_double (C := G.wt (c (n + 1))) (C' := G.wt (c n)) (a := G.wt P)
      (b := G.wt Q) (w := G.wt y) hd2 hs hC' (by linarith) ha0 hb0 ?_ ?_
    · nlinarith [mul_nonneg hq0 hb0.le]
    · nlinarith
  have hdoubleQ : ¬ 2 ≤ G.adj Q y := by
    intro hq
    have hq2 : (2 : ℝ) ≤ G.adj Q y := by exact_mod_cast hq
    refine false_of_double (C := G.wt (c (n + 1))) (C' := G.wt (c n)) (a := G.wt Q)
      (b := G.wt P) (w := G.wt y) hd2 hs hC' (by linarith) hb0 ha0 ?_ ?_
    · nlinarith [mul_nonneg hp0 ha0.le]
    · nlinarith
  omega

end Subfactor.Gap
