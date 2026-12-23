import Canon.Lemmas.Subfactor.Gap.Graph
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Levels of a weighted graded graph

The vocabulary of the graph half of Haagerup's index gap, over the weighted graded graphs of
`Canon.Lemmas.Subfactor.Gap.Graph`:

* `Subfactor.Gap.WGraph.level`: the vertices of a given depth, as a finite set;
* `Subfactor.Gap.WGraph.up`: the total weight one level above a vertex, counted with the number
  of edges from that vertex;
* `Subfactor.Gap.WGraph.IsFork`: the graph is a chain up to some depth and has exactly two
  vertices there, each joined to the end of the chain by one edge.

The eigenvector equation is used in three forms: as the local inequality
`WGraph.IsGraded.sum_adj_mul_wt_le` over an arbitrary finite set of vertices, as the gap
`WGraph.IsGraded.up_eq_zero_or_one_le` (the weights are at least `1`), and split into the two
neighbouring levels, `WGraph.IsGraded.up_add_sum_level`.

The file ends with the two polynomial inequalities in `s = d²` that hold on the interval
`4 < s < (5 + √13) / 2` of the index gap.
-/

namespace Subfactor.Gap

variable {V : Type*}

open Classical in
/-- The vertices of depth `k`, as a finite set (the empty set if there are infinitely many). -/
noncomputable def WGraph.level (G : WGraph V) (k : ℕ) : Finset V :=
  if h : {v | G.depth v = k}.Finite then h.toFinset else ∅

/-- The total weight of the vertices one level above `x`, counted with the number of edges from
`x`. -/
noncomputable def WGraph.up (G : WGraph V) (x : V) : ℝ :=
  ∑ y ∈ G.level (G.depth x + 1), (G.adj x y : ℝ) * G.wt y

/-- The graph is a chain up to depth `n + 2` and forks there: `P` and `Q` are its two vertices of
depth `n + 2`, each joined to the end `c (n + 1)` of the chain by one edge. -/
structure WGraph.IsFork (G : WGraph V) (n : ℕ) (c : ℕ → V) (P Q : V) : Prop where
  /-- The graph is a chain up to depth `n + 2`, along `c`. -/
  chain : G.IsChainOf (n + 2) c
  /-- The two vertices of depth `n + 2` are different. -/
  ne : P ≠ Q
  /-- `P` and `Q` are the only vertices of depth `n + 2`. -/
  depth_iff : ∀ w, G.depth w = n + 2 ↔ w = P ∨ w = Q
  /-- `P` is joined to the end of the chain by one edge. -/
  adj_left : G.adj (c (n + 1)) P = 1
  /-- `Q` is joined to the end of the chain by one edge. -/
  adj_right : G.adj (c (n + 1)) Q = 1

variable {G : WGraph V} {d : ℝ}

/-! ### Levels and the local inequality -/

/-- In a weighted graded graph the level `k` consists of the vertices of depth `k`. -/
theorem WGraph.IsGraded.mem_level (h : G.IsGraded d) {k : ℕ} {v : V} :
    v ∈ G.level k ↔ G.depth v = k := by
  rw [WGraph.level, dif_pos (h.finite_depth k), Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- The weights of a weighted graded graph are positive. -/
theorem WGraph.IsGraded.wt_pos (h : G.IsGraded d) (v : V) : 0 < G.wt v :=
  lt_of_lt_of_le one_pos (h.one_le_wt v)

/-- The local inequality: the weights of any finite set of vertices, counted with the number of
edges to `v`, add up to at most `d` times the weight of `v`. -/
theorem WGraph.IsGraded.sum_adj_mul_wt_le (h : G.IsGraded d) (v : V) (F : Finset V) :
    ∑ w ∈ F, (G.adj v w : ℝ) * G.wt w ≤ d * G.wt v := by
  classical
  refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_left (s₂ := G.level (G.depth v + 1) ∪ G.level (G.depth v - 1)))
    fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le) (h.eigen v _ fun w hw => ?_)
  rw [Finset.mem_union, Finset.mem_union, h.mem_level, h.mem_level]
  omega

/-! ### The weight one level up -/

/-- The weight one level above a vertex is nonnegative. -/
theorem WGraph.IsGraded.up_nonneg (h : G.IsGraded d) (x : V) : 0 ≤ G.up x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos y).le

/-- The weights of distinct vertices one level above `x` and joined to `x` add up to at most
`G.up x`. -/
theorem WGraph.IsGraded.sum_le_up (h : G.IsGraded d) (x : V) (F : Finset V)
    (hF : ∀ y ∈ F, G.depth y = G.depth x + 1 ∧ G.adj x y ≠ 0) :
    ∑ y ∈ F, G.wt y ≤ G.up x :=
  calc ∑ y ∈ F, G.wt y ≤ ∑ y ∈ F, (G.adj x y : ℝ) * G.wt y := by
        refine Finset.sum_le_sum fun y hy => le_mul_of_one_le_left (h.wt_pos y).le ?_
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (hF y hy).2
    _ ≤ G.up x := Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy => h.mem_level.2 (hF y hy).1)
        fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos y).le

/-- `G.up x` vanishes exactly when no vertex one level above `x` is joined to `x`. -/
theorem WGraph.IsGraded.up_eq_zero_iff (h : G.IsGraded d) (x : V) :
    G.up x = 0 ↔ ∀ y, G.depth y = G.depth x + 1 → G.adj x y = 0 := by
  rw [WGraph.up, Finset.sum_eq_zero_iff_of_nonneg
    fun y _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos y).le]
  constructor
  · intro hz y hy
    rcases mul_eq_zero.1 (hz y (h.mem_level.2 hy)) with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 (h.wt_pos y).ne'
  · intro hz y hy
    rw [hz y (h.mem_level.1 hy), Nat.cast_zero, zero_mul]

/-- The gap: `G.up x` is `0` or at least `1`. -/
theorem WGraph.IsGraded.up_eq_zero_or_one_le (h : G.IsGraded d) (x : V) :
    G.up x = 0 ∨ 1 ≤ G.up x := by
  by_cases hz : ∀ y, G.depth y = G.depth x + 1 → G.adj x y = 0
  · exact Or.inl ((h.up_eq_zero_iff x).2 hz)
  · push Not at hz
    obtain ⟨y, hy, hxy⟩ := hz
    have hle := h.sum_le_up x {y} fun t ht => by
      rw [Finset.mem_singleton] at ht
      subst ht
      exact ⟨hy, hxy⟩
    rw [Finset.sum_singleton] at hle
    exact Or.inr ((h.one_le_wt y).trans hle)

/-- The eigenvector equation at a vertex of depth `k + 1`, split into the two neighbouring
levels. -/
theorem WGraph.IsGraded.up_add_sum_level (h : G.IsGraded d) {x : V} {k : ℕ}
    (hx : G.depth x = k + 1) :
    G.up x + ∑ z ∈ G.level k, (G.adj x z : ℝ) * G.wt z = d * G.wt x := by
  classical
  have hdisj : Disjoint (G.level (G.depth x + 1)) (G.level k) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [h.mem_level] at hw hw'
    omega
  rw [WGraph.up, ← Finset.sum_union hdisj]
  refine h.eigen x _ fun w hw => ?_
  rw [Finset.mem_union, h.mem_level, h.mem_level]
  omega

/-! ### Forks -/

/-- The two branches of a fork may be exchanged. -/
theorem WGraph.IsFork.symm {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q) :
    G.IsFork n c Q P :=
  ⟨hf.chain, hf.ne.symm, fun w => (hf.depth_iff w).trans or_comm, hf.adj_right, hf.adj_left⟩

/-- The first branch of a fork has depth `n + 2`. -/
theorem WGraph.IsFork.depth_left {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q) :
    G.depth P = n + 2 :=
  (hf.depth_iff P).2 (Or.inl rfl)

/-- The second branch of a fork has depth `n + 2`. -/
theorem WGraph.IsFork.depth_right {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q) :
    G.depth Q = n + 2 :=
  (hf.depth_iff Q).2 (Or.inr rfl)

/-! ### The interval of the index gap -/

/-- On the interval `4 < s < (5 + √13) / 2` the polynomial `s² - 5s + 3` is negative. -/
theorem sq_sub_five_mul_add_three_neg {s : ℝ} (hs : 4 < s) (hs' : s < (5 + √13) / 2) :
    s ^ 2 - 5 * s + 3 < 0 := by
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √13 := Real.sqrt_nonneg 13
  nlinarith

/-- On the interval `4 < s < (5 + √13) / 2` the polynomial `s² - 6s + 7` is negative. -/
theorem sq_sub_six_mul_add_seven_neg {s : ℝ} (hs : 4 < s) (hs' : s < (5 + √13) / 2) :
    s ^ 2 - 6 * s + 7 < 0 := by
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √13 := Real.sqrt_nonneg 13
  have h4 : √13 < 4 := by nlinarith
  nlinarith

end Subfactor.Gap
