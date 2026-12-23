import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# Forks of a weighted graded graph: the cases excluded by the weights

A fork of a weighted graded graph `G` with eigenvalue `d` is a first branch point of its chain
with two branches `P`, `Q`. For `4 < d² < (5 + √13) / 2` the local form of the eigenvector
equation (the weights of the neighbours of a vertex `v`, counted with the numbers of edges, add
up to `d * wt v`, and every weight is at least `1`) excludes most shapes of the graph above a
fork. This file has the four cases that need one graph only.

## Main statements

* `Subfactor.Gap.WGraph.IsFork.false_of_up_eq_zero_two`: a fork at depth `2` has no leaf
  beside a branch with two children.
* `Subfactor.Gap.WGraph.IsFork.false_of_le_up_two`: a fork at depth `2` has no branch with a
  child beside a branch with two children.
* `Subfactor.Gap.WGraph.IsFork.nonneg_of_children`: a fork at depth `≥ 3` with a child on one
  branch and two children on the other forces `s² - 6 s + 7 ≥ 0` for `s = d²` (the tree `H₁`, of
  squared norm `3 + √2`).
* `Subfactor.Gap.WGraph.IsFork.nonneg_of_two_children`: a fork at depth `≥ 4` with two children
  on one branch forces `s² - 5 s + 3 ≥ 0` (the broom `B₄`, of squared norm `(5 + √13) / 2`).
-/

open Finset

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-! ### Weights along the chain and at a fork -/

/-- Along a chain, `wt (c (k + 2)) + wt (c k) = d * wt (c (k + 1))`. -/
private theorem wt_chain_add (h : G.IsGraded d) {n k : ℕ} {c : ℕ → V} (hc : G.IsChainOf n c)
    (hk : k + 2 < n) : G.wt (c (k + 2)) + G.wt (c k) = d * G.wt (c (k + 1)) := by
  have hdep : G.depth (c (k + 1)) = k + 1 := (hc.1 (k + 1) (by omega)).1
  have key := h.up_add_sum_level hdep
  rwa [WGraph.up, hdep, h.level_eq_of_isChainOf hc (by omega : k + 1 + 1 < n),
    h.level_eq_of_isChainOf hc (by omega : k < n), sum_singleton, sum_singleton,
    hc.2 (k + 1) (by omega), h.adj_comm (c (k + 1)) (c k), hc.2 k (by omega), Nat.cast_one,
    one_mul, one_mul] at key

/-- Along a chain, `wt (c (k + 1)) ≤ d * wt (c k)`. -/
private theorem wt_chain_succ_le (h : G.IsGraded d) {n k : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf n c) (hk : k + 1 < n) : G.wt (c (k + 1)) ≤ d * G.wt (c k) := by
  have key := h.sum_adj_mul_wt_le (c k) {c (k + 1)}
  rwa [sum_singleton, hc.2 k hk, Nat.cast_one, one_mul] at key

/-- The weight of a vertex joined to `z` is at most `d` times the weight of `z`. -/
private theorem wt_le_mul_of_adj (h : G.IsGraded d) {z P : V} (hzP : G.adj z P ≠ 0) :
    G.wt P ≤ d * G.wt z := by
  have h1 := h.sum_adj_mul_wt_le z {P}
  rw [sum_singleton] at h1
  have h2 : (1 : ℝ) ≤ G.adj z P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hzP
  have h3 := h.wt_pos P
  nlinarith

/-- The level of a fork is the pair of its two vertices. -/
private theorem level_fork [DecidableEq V] {n : ℕ} {c : ℕ → V} {P Q : V}
    (hf : G.IsFork n c P Q) (h : G.IsGraded d) : G.level (n + 2) = {P, Q} := by
  ext w
  rw [h.mem_level, hf.depth_iff, mem_insert, mem_singleton]

/-- The eigenvector equation at the end of the chain of a fork. -/
private theorem wt_add_wt_fork {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q)
    (h : G.IsGraded d) : G.wt P + G.wt Q + G.wt (c n) = d * G.wt (c (n + 1)) := by
  classical
  have htop := h.up_chain_top hf.chain
  have hdep : G.depth (c (n + 1)) = n + 1 := (hf.chain.1 (n + 1) (by omega)).1
  rwa [WGraph.up, hdep, level_fork hf h, sum_pair hf.ne, hf.adj_left, hf.adj_right,
    Nat.cast_one, one_mul, one_mul] at htop

/-- The eigenvector equation at the first vertex of a fork. -/
private theorem up_fork {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q)
    (h : G.IsGraded d) : G.up P + G.wt (c (n + 1)) = d * G.wt P := by
  have hP : G.depth P = n + 1 + 1 := (hf.depth_iff P).2 (Or.inl rfl)
  have key := h.up_add_sum_level hP
  rwa [h.level_eq_of_isChainOf hf.chain (by omega : n + 1 < n + 2), sum_singleton,
    h.adj_comm P (c (n + 1)), hf.adj_left, Nat.cast_one, one_mul] at key

/-- At the first vertex `P` of a fork with two children `y₁ ≠ y₂`:
`wt (c (n + 1)) + wt y₁ + wt y₂ ≤ d * wt P`. -/
private theorem add_add_le_fork {n : ℕ} {c : ℕ → V} {P Q : V} (hf : G.IsFork n c P Q)
    (h : G.IsGraded d) {y₁ y₂ : V} (hy₁ : G.depth y₁ = n + 3) (hy₂ : G.depth y₂ = n + 3)
    (hPy₁ : G.adj P y₁ ≠ 0) (hPy₂ : G.adj P y₂ ≠ 0) (hy : y₁ ≠ y₂) :
    G.wt (c (n + 1)) + G.wt y₁ + G.wt y₂ ≤ d * G.wt P := by
  classical
  have hdep : G.depth (c (n + 1)) = n + 1 := (hf.chain.1 (n + 1) (by omega)).1
  have hne₁ : c (n + 1) ≠ y₁ := fun e => by rw [e] at hdep; omega
  have hne₂ : c (n + 1) ≠ y₂ := fun e => by rw [e] at hdep; omega
  have h1 := h.sum_adj_mul_wt_le P {c (n + 1), y₁, y₂}
  rw [sum_insert (by simp [hne₁, hne₂]), sum_pair hy, h.adj_comm P (c (n + 1)), hf.adj_left,
    Nat.cast_one, one_mul] at h1
  have h2 : (1 : ℝ) ≤ G.adj P y₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hPy₁
  have h2' : (1 : ℝ) ≤ G.adj P y₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hPy₂
  have h3 := h.wt_pos y₁
  have h3' := h.wt_pos y₂
  nlinarith

/-! ### Depth `2` -/

/-- A fork at depth `2` cannot have a leaf `P` while the next level has two
vertices: then `wt P = 1`, `wt Q = d² - 2`, the level `3` has total weight `d (d² - 3)`, and
the weights above two of its vertices together with `d` times the rest of the level add up to
`(d² - 1) (d² - 4)`, which lies strictly between `0` and `1`, while each of the three terms is
`0` or at least `1`. -/
theorem WGraph.IsFork.false_of_up_eq_zero_two {c : ℕ → V} {P Q : V} (hf : G.IsFork 0 c P Q)
    (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2)
    (hmf : ∀ y, G.depth y = 3 → G.adj P y + G.adj Q y = 1) (hup : G.up P = 0)
    (hcard : 2 ≤ (G.level 3).card) : False := by
  classical
  have h13 := sq_sub_five_mul_add_three_neg hd hd'
  have hc0 : G.wt (c 0) = 1 := h.wt_chain_zero hf.chain
  have hc1 : G.wt (c 1) = d := h.wt_chain_one hf.chain
  have hab := wt_add_wt_fork hf h
  have hP := up_fork hf h
  have hQ := up_fork hf.symm h
  rw [hc0, hc1] at hab
  rw [hc1] at hP hQ
  rw [hup, zero_add] at hP
  -- `wt P = 1`, `wt Q = d² - 2`
  have ha : G.wt P = 1 := by
    have : d * (G.wt P - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
  have hb : G.wt Q = d ^ 2 - 2 := by nlinarith
  have hdP : G.depth P = 2 := (hf.depth_iff P).2 (Or.inl rfl)
  have hdQ : G.depth Q = 2 := (hf.depth_iff Q).2 (Or.inr rfl)
  have hPz : ∀ y, G.depth y = 3 → G.adj P y = 0 := fun y hy =>
    (h.up_eq_zero_iff P).1 hup y (by rw [hy, hdP])
  have hQo : ∀ y, G.depth y = 3 → G.adj Q y = 1 := fun y hy => by
    have := hmf y hy
    rw [hPz y hy] at this
    omega
  -- the weights of the level `3` add up to `G.up Q = d (d² - 3)`
  have hupQ : G.up Q = ∑ y ∈ G.level 3, G.wt y := by
    rw [WGraph.up, hdQ]
    refine sum_congr rfl fun y hy => ?_
    rw [hQo y (h.mem_level.1 hy), Nat.cast_one, one_mul]
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.1 (by omega : 1 < (G.level 3).card)
  have hsub : ({y₁, y₂} : Finset V) ⊆ G.level 3 := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hy₁
    · rwa [mem_singleton.1 hx]
  have hsplit := sum_sdiff (f := G.wt) hsub
  rw [sum_pair hne, ← hupQ] at hsplit
  -- the eigenvector equation at a vertex of depth `3`
  have hy : ∀ y, G.depth y = 3 → G.up y + G.wt Q = d * G.wt y := by
    intro y hy
    have key := h.up_add_sum_level (x := y) (k := 2) hy
    rwa [level_fork hf h, sum_pair hf.ne, h.adj_comm y P, h.adj_comm y Q, hPz y hy, hQo y hy,
      Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at key
  have e₁ := hy y₁ (h.mem_level.1 hy₁)
  have e₂ := hy y₂ (h.mem_level.1 hy₂)
  have u₁ := h.up_eq_zero_or_one_le y₁
  have u₂ := h.up_eq_zero_or_one_le y₂
  have hr : ∑ y ∈ G.level 3 \ {y₁, y₂}, G.wt y = 0 ∨
      1 ≤ ∑ y ∈ G.level 3 \ {y₁, y₂}, G.wt y := by
    rcases (G.level 3 \ {y₁, y₂}).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · left
      rw [he, sum_empty]
    · right
      exact (h.one_le_wt w).trans
        (single_le_sum (f := G.wt) (fun x _ => (h.wt_pos x).le) hw)
  set r := ∑ y ∈ G.level 3 \ {y₁, y₂}, G.wt y with hrdef
  have hcount : G.up y₁ + G.up y₂ + d * r = (d ^ 2) ^ 2 - 5 * d ^ 2 + 4 := by
    have h1 : d * (r + (G.wt y₁ + G.wt y₂)) = d * G.up Q := by rw [hsplit]
    have h2 : d * G.up Q = d * (d * G.wt Q - d) := by rw [← hQ]; ring
    rw [hb] at h2 e₁ e₂
    nlinarith
  have hd2 : 2 < d := by nlinarith
  have hlt : (d ^ 2) ^ 2 - 5 * d ^ 2 + 4 < 1 := by linarith
  have hpos : 0 < (d ^ 2) ^ 2 - 5 * d ^ 2 + 4 := by nlinarith
  rcases u₁ with u₁ | u₁ <;> rcases u₂ with u₂ | u₂ <;> rcases hr with hr | hr <;> nlinarith

/-- A fork at depth `2` cannot have weight at least `1` above `P` and at least
`2` above `Q`: the equations at the end of the chain and at `P`, `Q` give `d (d² - 3) ≥ 3`,
which fails for `d² < (5 + √13) / 2`. -/
theorem WGraph.IsFork.false_of_le_up_two {c : ℕ → V} {P Q : V} (hf : G.IsFork 0 c P Q)
    (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2)
    (hP : 1 ≤ G.up P) (hQ : 2 ≤ G.up Q) : False := by
  have h13 := sq_sub_five_mul_add_three_neg hd hd'
  have hc0 : G.wt (c 0) = 1 := h.wt_chain_zero hf.chain
  have hc1 : G.wt (c 1) = d := h.wt_chain_one hf.chain
  have hab := wt_add_wt_fork hf h
  have hP' := up_fork hf h
  have hQ' := up_fork hf.symm h
  rw [hc0, hc1] at hab
  rw [hc1] at hP' hQ'
  have e1 : 3 ≤ d * (d ^ 2 - 3) := by
    have : d * (G.wt P + G.wt Q + 1) = d * (d * d) := by rw [hab]
    nlinarith
  have e2 : 9 ≤ (d * (d ^ 2 - 3)) ^ 2 := by nlinarith
  have hprod : d ^ 2 * ((d ^ 2) ^ 2 - 5 * d ^ 2 + 3) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h13
  have hid : (d * (d ^ 2 - 3)) ^ 2 =
      d ^ 2 * ((d ^ 2) ^ 2 - 5 * d ^ 2 + 3) - (d ^ 2 - 3) ^ 2 + 9 := by ring
  linarith [sq_nonneg (d ^ 2 - 3)]

/-! ### Depth at least `3` -/

/-- The tree `H₁`. At a fork of depth `n + 3`, a child `z` of `P` and two
children `y₁ ≠ y₂` of `Q` force `s² - 6 s + 7 ≥ 0` for `s = d²`: with `C`, `C'` the weights of
the last two vertices of the chain, `(s - 1) C' ≥ d C`, `(s - 1) wt P ≥ d C`,
`(s - 2) wt Q ≥ d C` and `wt P + wt Q + C' = d C`. -/
theorem WGraph.IsFork.nonneg_of_children {n : ℕ} {c : ℕ → V} {P Q : V}
    (hf : G.IsFork (n + 1) c P Q) (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) {z y₁ y₂ : V}
    (hz : G.depth z = n + 4) (hy₁ : G.depth y₁ = n + 4) (hy₂ : G.depth y₂ = n + 4)
    (hPz : G.adj P z ≠ 0) (hQy₁ : G.adj Q y₁ ≠ 0) (hQy₂ : G.adj Q y₂ ≠ 0) (hy : y₁ ≠ y₂) :
    0 ≤ (d ^ 2) ^ 2 - 6 * d ^ 2 + 7 := by
  classical
  have hab := wt_add_wt_fork hf h
  have hch := wt_chain_add h hf.chain (k := n) (by omega)
  have hle := wt_chain_succ_le h hf.chain (k := n) (by omega)
  have hdep : G.depth (c (n + 1 + 1)) = n + 1 + 1 := (hf.chain.1 (n + 1 + 1) (by omega)).1
  have hne : c (n + 1 + 1) ≠ z := fun e => by rw [e] at hdep; omega
  have hPz' : G.wt (c (n + 1 + 1)) + G.wt z ≤ d * G.wt P := by
    have h1 := h.sum_adj_mul_wt_le P {c (n + 1 + 1), z}
    rw [sum_pair hne, h.adj_comm P (c (n + 1 + 1)), hf.adj_left, Nat.cast_one, one_mul] at h1
    have h2 : (1 : ℝ) ≤ G.adj P z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hPz
    have h3 := h.wt_pos z
    nlinarith
  have hQy := add_add_le_fork hf.symm h hy₁ hy₂ hQy₁ hQy₂ hy
  have hzP := wt_le_mul_of_adj h (z := z) (P := P) (by rwa [h.adj_comm])
  have hy₁Q := wt_le_mul_of_adj h (z := y₁) (P := Q) (by rwa [h.adj_comm])
  have hy₂Q := wt_le_mul_of_adj h (z := y₂) (P := Q) (by rwa [h.adj_comm])
  have hC := h.wt_pos (c (n + 1 + 1))
  set C := G.wt (c (n + 1 + 1))
  set C' := G.wt (c (n + 1))
  set a := G.wt P
  set b := G.wt Q
  have e1 : d * C ≤ (d ^ 2 - 1) * C' := by nlinarith
  have e2 : d * C ≤ (d ^ 2 - 1) * a := by nlinarith
  have e3 : d * C ≤ (d ^ 2 - 2) * b := by nlinarith
  by_contra hneg
  push Not at hneg
  have hprod : d * C * ((d ^ 2) ^ 2 - 6 * d ^ 2 + 7) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  have f1 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ d ^ 2 - 2)
  have f2 := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ d ^ 2 - 2)
  have f3 := mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ d ^ 2 - 1)
  have f4 : (d ^ 2 - 1) * (d ^ 2 - 2) * (a + b + C') = (d ^ 2 - 1) * (d ^ 2 - 2) * (d * C) := by
    rw [hab]
  nlinarith

/-- The broom `B₄`. At a fork of depth `n + 4`, two children `y₁ ≠ y₂` of `Q`
force `s² - 5 s + 3 ≥ 0` for `s = d²`: with `C`, `C'` the weights of the last two vertices of
the chain, `d (s - 2) C' ≥ (s - 1) C`, `d wt P ≥ C`, `(s - 2) wt Q ≥ d C` and
`wt P + wt Q + C' = d C`. -/
theorem WGraph.IsFork.nonneg_of_two_children {n : ℕ} {c : ℕ → V} {P Q : V}
    (hf : G.IsFork (n + 2) c P Q) (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) {y₁ y₂ : V}
    (hy₁ : G.depth y₁ = n + 5) (hy₂ : G.depth y₂ = n + 5) (hQy₁ : G.adj Q y₁ ≠ 0)
    (hQy₂ : G.adj Q y₂ ≠ 0) (hy : y₁ ≠ y₂) : 0 ≤ (d ^ 2) ^ 2 - 5 * d ^ 2 + 3 := by
  have hab := wt_add_wt_fork hf h
  have hch := wt_chain_add h hf.chain (k := n + 1) (by omega)
  have hch' := wt_chain_add h hf.chain (k := n) (by omega)
  have hle := wt_chain_succ_le h hf.chain (k := n) (by omega)
  have hPa := wt_le_mul_of_adj h (z := P) (P := c (n + 2 + 1))
    (by rw [h.adj_comm, hf.adj_left]; exact one_ne_zero)
  have hQy := add_add_le_fork hf.symm h hy₁ hy₂ hQy₁ hQy₂ hy
  have hy₁Q := wt_le_mul_of_adj h (z := y₁) (P := Q) (by rwa [h.adj_comm])
  have hy₂Q := wt_le_mul_of_adj h (z := y₂) (P := Q) (by rwa [h.adj_comm])
  have hC := h.wt_pos (c (n + 2 + 1))
  set C := G.wt (c (n + 2 + 1))
  set C' := G.wt (c (n + 2))
  set C'' := G.wt (c (n + 1))
  set a := G.wt P
  set b := G.wt Q
  have e0 : d * C' ≤ (d ^ 2 - 1) * C'' := by nlinarith
  have e1 : (d ^ 2 - 1) * C ≤ d * (d ^ 2 - 2) * C' := by nlinarith
  have e3 : d * C ≤ (d ^ 2 - 2) * b := by nlinarith
  by_contra hneg
  push Not at hneg
  have hprod : C * ((d ^ 2) ^ 2 - 5 * d ^ 2 + 3) < 0 := mul_neg_of_pos_of_neg hC hneg
  have f2 := mul_le_mul_of_nonneg_left hPa (by linarith : (0 : ℝ) ≤ d ^ 2 - 2)
  have f3 := mul_le_mul_of_nonneg_left e3 hd0.le
  have f4 : d * (d ^ 2 - 2) * (a + b + C') = d * (d ^ 2 - 2) * (d * C) := by rw [hab]
  nlinarith

end Subfactor.Gap
