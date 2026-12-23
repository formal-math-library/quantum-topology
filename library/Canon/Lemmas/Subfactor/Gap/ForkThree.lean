import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.Square

/-!
# A fork at depth `3` one of whose branches is a leaf

A step of the graph half of Haagerup's index gap. Let the first graph be a chain up to depth
`3` and fork there into `P` and `Q`, where `P` is a leaf, and let the second graph fork at the
same depth into `P'` and `Q'`. If the total weights above `P'` and `Q'` are the weights of the
two parts of a partition of the next level of the first graph into two nonempty parts, we get a
contradiction (`Subfactor.Gap.WGraph.IsFork.false_of_up_eq_zero_three`), in two steps, with
`s = d²`:

* in the first graph (`Subfactor.Gap.WGraph.IsFork.exists_sum_eq_of_up_eq_zero`) the weights of
  `P` and `Q` are `(s - 1) / d` and `(s² - 3s + 1) / d`, and the vertices of the next level are
  children of `Q` alone, of total weight `s² - 4s + 2`; a third such vertex, or a child of one of
  them, is excluded by the interval `4 < s < (5 + √13) / 2`, so there are exactly two, both of
  weight `w` with `(s - 2) * w = s - 1`, and each part of the partition is one of them;
* in the second graph (`Subfactor.Gap.WGraph.IsFork.false_of_up_eq`) the total weight above `P'`
  is then `w`, strictly between `1` and `2`, so `P'` has a single child, of weight `w`, and the
  total weight above that child is `w / d`, strictly between `0` and `1`: this contradicts the
  gap `Subfactor.Gap.WGraph.IsGraded.up_eq_zero_or_one_le`.
-/

namespace Subfactor.Gap

variable {V V₁ V₂ : Type*} {G : WGraph V} {G₁ : WGraph V₁} {G₂ : WGraph V₂} {d : ℝ} {n : ℕ}
  {c : ℕ → V} {P Q : V}

/-- A sum over the level of the two vertices of a fork. -/
private theorem WGraph.IsFork.sum_level (hf : G.IsFork n c P Q) (h : G.IsGraded d) (f : V → ℝ) :
    ∑ w ∈ G.level (n + 2), f w = f P + f Q := by
  classical
  have hlev : G.level (n + 2) = {P, Q} := by
    ext w
    rw [h.mem_level, hf.depth_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hlev, Finset.sum_pair hf.ne]

/-- The eigenvector equation at the end of the chain of a fork. -/
private theorem WGraph.IsFork.wt_add_wt (hf : G.IsFork n c P Q) (h : G.IsGraded d) :
    G.wt P + G.wt Q + G.wt (c n) = d * G.wt (c (n + 1)) := by
  have h1 := h.up_chain_top hf.chain
  have hdep : G.depth (c (n + 1)) = n + 1 := (hf.chain.1 (n + 1) (by omega)).1
  rw [WGraph.up, hdep, hf.sum_level h, hf.adj_left, hf.adj_right] at h1
  simpa using h1

/-- The eigenvector equation at the first vertex of a fork. -/
private theorem WGraph.IsFork.up_add_wt (hf : G.IsFork n c P Q) (h : G.IsGraded d) :
    G.up P + G.wt (c (n + 1)) = d * G.wt P := by
  have h1 := h.up_add_sum_level (x := P) (k := n + 1) (hf.depth_left)
  rw [h.level_eq_of_isChainOf hf.chain (by omega : n + 1 < n + 2), Finset.sum_singleton,
    h.adj_comm, hf.adj_left] at h1
  simpa using h1

/-- The eigenvector equation at a vertex one level above a fork. -/
private theorem WGraph.IsFork.up_add_adj_mul_wt (hf : G.IsFork n c P Q) (h : G.IsGraded d) {y : V}
    (hy : G.depth y = n + 3) :
    G.up y + ((G.adj P y : ℝ) * G.wt P + (G.adj Q y : ℝ) * G.wt Q) = d * G.wt y := by
  have h1 := h.up_add_sum_level (x := y) (k := n + 2) hy
  rw [hf.sum_level h, h.adj_comm y P, h.adj_comm y Q] at h1
  exact h1

/-- The total weight above the first vertex of a fork, as a sum over the next level. -/
private theorem WGraph.IsFork.up_eq_sum (hf : G.IsFork n c P Q) :
    G.up P = ∑ y ∈ G.level (n + 3), (G.adj P y : ℝ) * G.wt y := by
  rw [WGraph.up, hf.depth_left]

/-- In the second graph: a fork at depth `3` whose first vertex has total weight `w` above it,
where `(d ^ 2 - 2) * w = d ^ 2 - 1`, is impossible: that vertex has a single child, of weight `w`,
and the total weight above the child is `w / d`, strictly between `0` and `1`. -/
theorem WGraph.IsFork.false_of_up_eq (hf : G.IsFork 1 c P Q) (h : G.IsGraded d) (hd0 : 0 < d)
    (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) {w : ℝ}
    (hw : (d ^ 2 - 2) * w = d ^ 2 - 1) (hup : G.up P = w) : False := by
  classical
  have hd2 : 2 < d := by nlinarith
  have hc : G.IsChainOf 3 c := hf.chain
  have hdepP : G.depth P = 3 := hf.depth_left
  have w2 : G.wt (c 2) = d ^ 2 - 1 := h.wt_chain_two (n := 0) hc
  have hPeq : G.up P + G.wt (c 2) = d * G.wt P := hf.up_add_wt h
  have hw1 : 1 < w := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ d ^ 2 - 2)]
  have hw2 : w < 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ d ^ 2 - 2)]
  -- a child `z` of `P`
  obtain ⟨z, hz, hPz⟩ : ∃ z, G.depth z = 4 ∧ G.adj P z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : G.up P = 0 := (h.up_eq_zero_iff P).2 fun y hy => hcon y (by rw [hy, hdepP])
    linarith
  have hsum : G.adj P z + G.adj Q z = 1 := hf.adj_add_adj h hd0 hd hd' hz
  have hPz1 : G.adj P z = 1 := by omega
  have hQz0 : G.adj Q z = 0 := by omega
  -- it is the only one
  have huniq : ∀ z', G.depth z' = 4 → z' ≠ z → G.adj P z' = 0 := by
    intro z' hz' hne
    by_contra h0
    have h2 := h.sum_le_up P {z, z'} (by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨by rw [hz, hdepP], hPz⟩
      · exact ⟨by rw [hz', hdepP], h0⟩)
    rw [Finset.sum_pair hne.symm] at h2
    linarith [h.one_le_wt z, h.one_le_wt z']
  have hwz : G.wt z = w := by
    have h3 : G.up P = ∑ y ∈ G.level 4, (G.adj P y : ℝ) * G.wt y := hf.up_eq_sum
    rw [Finset.sum_eq_single z, hPz1, hup] at h3
    · simpa using h3.symm
    · intro y hy hyz
      rw [huniq y (h.mem_level.1 hy) hyz]
      simp
    · intro hz'
      exact absurd (h.mem_level.2 hz) hz'
  have hzeq : G.up z + ((G.adj P z : ℝ) * G.wt P + (G.adj Q z : ℝ) * G.wt Q) = d * G.wt z :=
    hf.up_add_adj_mul_wt h hz
  rw [hPz1, hQz0, hwz] at hzeq
  rw [hup, w2] at hPeq
  have hkey : d * G.up z = w := by
    push_cast at hzeq
    linear_combination d * hzeq + hPeq + hw
  rcases h.up_eq_zero_or_one_le z with h0 | h1
  · rw [h0] at hkey
    linarith
  · nlinarith

/-- In the first graph: at a fork at depth `3` whose first vertex is a leaf, a partition of the
next level into two nonempty parts consists of two single vertices of the same weight `w`, and
`(d ^ 2 - 2) * w = d ^ 2 - 1`. -/
theorem WGraph.IsFork.exists_sum_eq_of_up_eq_zero [DecidableEq V] (hf : G.IsFork 1 c P Q)
    (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2)
    (hmf : ∀ y, G.depth y = 4 → G.adj P y + G.adj Q y = 1) (hup : G.up P = 0)
    {M : Finset V} (hM : M ⊆ G.level 4) (hne : M.Nonempty) (hne' : (G.level 4 \ M).Nonempty) :
    ∃ w : ℝ, (d ^ 2 - 2) * w = d ^ 2 - 1 ∧ ∑ y ∈ M, G.wt y = w := by
  classical
  have hg : (d ^ 2) ^ 2 - 5 * d ^ 2 + 3 < 0 := sq_sub_five_mul_add_three_neg hd hd'
  have hd2 : 2 < d := by nlinarith
  have hc : G.IsChainOf 3 c := hf.chain
  have hdepP : G.depth P = 3 := hf.depth_left
  have hdepQ : G.depth Q = 3 := hf.depth_right
  have w1 : G.wt (c 1) = d := h.wt_chain_one (n := 1) hc
  have w2 : G.wt (c 2) = d ^ 2 - 1 := h.wt_chain_two (n := 0) hc
  have hsum : G.wt P + G.wt Q + G.wt (c 1) = d * G.wt (c 2) := hf.wt_add_wt h
  have hPeq : G.up P + G.wt (c 2) = d * G.wt P := hf.up_add_wt h
  have hQeq : G.up Q + G.wt (c 2) = d * G.wt Q := hf.symm.up_add_wt h
  rw [hup, w2] at hPeq
  rw [w2] at hQeq
  rw [w1, w2] at hsum
  -- the weight of `Q`
  have hb : d * G.wt Q = (d ^ 2) ^ 2 - 3 * d ^ 2 + 1 := by
    linear_combination d * hsum + hPeq
  -- every vertex of the next level is a child of `Q` alone
  have hPy : ∀ y, G.depth y = 4 → G.adj P y = 0 := fun y hy =>
    (h.up_eq_zero_iff P).1 hup y (by rw [hy, hdepP])
  have hQy : ∀ y, G.depth y = 4 → G.adj Q y = 1 := fun y hy => by
    have := hmf y hy
    rw [hPy y hy] at this
    omega
  have hyeq : ∀ y, G.depth y = 4 → G.up y + G.wt Q = d * G.wt y := by
    intro y hy
    have h1 : G.up y + ((G.adj P y : ℝ) * G.wt P + (G.adj Q y : ℝ) * G.wt Q) = d * G.wt y :=
      hf.up_add_adj_mul_wt h hy
    rw [hPy y hy, hQy y hy] at h1
    simpa using h1
  have hchild : ∀ y, G.depth y = 4 → G.depth y = G.depth Q + 1 ∧ G.adj Q y ≠ 0 := fun y hy =>
    ⟨by rw [hy, hdepQ], by rw [hQy y hy]; exact one_ne_zero⟩
  obtain ⟨y₁, hy₁⟩ := hne
  obtain ⟨y₂, hy₂⟩ := hne'
  rw [Finset.mem_sdiff] at hy₂
  have hd₁ : G.depth y₁ = 4 := h.mem_level.1 (hM hy₁)
  have hd₂ : G.depth y₂ = 4 := h.mem_level.1 hy₂.1
  have hne12 : y₁ ≠ y₂ := fun e => hy₂.2 (e ▸ hy₁)
  have e1 := hyeq y₁ hd₁
  have e2 := hyeq y₂ hd₂
  have u1 := h.up_nonneg y₁
  have u2 := h.up_nonneg y₂
  have hs2 : 0 < d ^ 2 - 2 := by linarith
  have hT : d * G.up Q = d * (d * G.wt Q) - d * (d ^ 2 - 1) := by linear_combination d * hQeq
  -- there is no third vertex
  have hlev : ∀ y, G.depth y = 4 → y = y₁ ∨ y = y₂ := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have h3 := h.sum_le_up Q {y₁, y₂, y} (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hchild _ hd₁
      · exact hchild _ hd₂
      · exact hchild _ hy)
    rw [Finset.sum_insert (by simp [hne12, hcon.1.symm]), Finset.sum_pair hcon.2.symm] at h3
    have e3 := hyeq y hy
    have u3 := h.up_nonneg y
    have h4 : 3 * G.wt Q ≤ d * (d * G.wt Q) - d * (d ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left h3 hd0.le
      linarith
    have h5 : 3 * (d * G.wt Q) ≤ d ^ 2 * (d * G.wt Q) - d ^ 2 * (d ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left h4 hd0.le
      linarith
    rw [hb] at h5
    have h6 := mul_neg_of_pos_of_neg hs2 hg
    linarith
  -- no vertex of the next level has a child
  have h2 := h.sum_le_up Q {y₁, y₂} (by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hchild _ hd₁
    · exact hchild _ hd₂)
  rw [Finset.sum_pair hne12] at h2
  have hlt : G.up y₁ + G.up y₂ < 1 := by
    have h4 : G.up y₁ + G.up y₂ + 2 * G.wt Q ≤ d * (d * G.wt Q) - d * (d ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left h2 hd0.le
      linarith
    have h5 : d * (G.up y₁ + G.up y₂) + 2 * (d * G.wt Q) ≤
        d ^ 2 * (d * G.wt Q) - d ^ 2 * (d ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left h4 hd0.le
      linarith
    rw [hb] at h5
    have h6 := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < d ^ 2 - 1) hg
    nlinarith
  have hu1 : G.up y₁ = 0 := by
    rcases h.up_eq_zero_or_one_le y₁ with h0 | h1
    · exact h0
    · linarith
  have hu2 : G.up y₂ = 0 := by
    rcases h.up_eq_zero_or_one_le y₂ with h0 | h1
    · exact h0
    · linarith
  rw [hu1, zero_add] at e1
  rw [hu2, zero_add] at e2
  have hw12 : G.wt y₂ = G.wt y₁ := by
    have : d * G.wt y₂ = d * G.wt y₁ := by rw [← e1, ← e2]
    exact mul_left_cancel₀ hd0.ne' this
  -- the total weight above `Q`
  have hupQ : G.up Q = G.wt y₁ + G.wt y₂ := by
    have hlev' : G.level 4 = {y₁, y₂} := by
      ext y
      rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hlev y
      · rintro (rfl | rfl)
        · exact hd₁
        · exact hd₂
    have h3 : G.up Q = ∑ y ∈ G.level 4, (G.adj Q y : ℝ) * G.wt y := hf.symm.up_eq_sum
    rw [hlev', Finset.sum_pair hne12, hQy _ hd₁, hQy _ hd₂] at h3
    simpa using h3
  refine ⟨G.wt y₁, ?_, ?_⟩
  · rw [hupQ, hw12] at hQeq
    linear_combination -hQeq - d * e1
  · refine Finset.sum_eq_single_of_mem y₁ hy₁ fun y hy hne => ?_
    rcases hlev y (h.mem_level.1 (hM hy)) with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hy hy₂.2

/-- Depth `3`: a fork one of whose branches is a leaf while the next level is cut into two
nonempty parts by the second graph is impossible. -/
theorem WGraph.IsFork.false_of_up_eq_zero_three [DecidableEq V₁] {c₁ : ℕ → V₁} {c₂ : ℕ → V₂}
    {P Q : V₁} {P' Q' : V₂} (hf₁ : G₁.IsFork 1 c₁ P Q) (hf₂ : G₂.IsFork 1 c₂ P' Q')
    (h₁ : G₁.IsGraded d) (h₂ : G₂.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2)
    (hd' : d ^ 2 < (5 + √13) / 2)
    (hmf : ∀ y, G₁.depth y = 4 → G₁.adj P y + G₁.adj Q y = 1) (hup : G₁.up P = 0)
    {M : Finset V₁} (hM : M ⊆ G₁.level 4) (hne : M.Nonempty)
    (hne' : (G₁.level 4 \ M).Nonempty) (hP' : G₂.up P' = ∑ y ∈ M, G₁.wt y)
    (_hQ' : G₂.up Q' = ∑ y ∈ G₁.level 4 \ M, G₁.wt y) : False := by
  obtain ⟨w, hw, hMw⟩ := hf₁.exists_sum_eq_of_up_eq_zero h₁ hd0 hd hd' hmf hup hM hne hne'
  exact hf₂.false_of_up_eq h₂ hd0 hd hd' hw (hP'.trans hMw)

end Subfactor.Gap
