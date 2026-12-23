import Canon.Lemmas.Subfactor.Gap.Level

/-!
# The level after a chain of length at least three has at most two vertices

If a weighted graded graph with eigenvalue `d`,
`4 < d² < (5 + √13) / 2`, is a chain up to depth `n + 3`, then it has at most two vertices of
depth `n + 3`. Three such vertices, the end of the chain and the two vertices of the chain before
it would form a star with four legs, one of them prolonged, and the local inequalities at these
six vertices give `d⁴ - 5 d² + 3 ≥ 0`.
-/

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- The elimination for a star with four legs, one of them prolonged: weights `t` (the end of
the prolonged leg), `u` (its middle), `x` (the centre) and `p₁`, `p₂`, `p₃` (the other legs),
with `t` and `x` positive, that satisfy the local inequalities of an eigenvalue `d > 0` force
`d⁴ - 5 d² + 3 ≥ 0`. -/
private theorem star_four_prolonged {d t u x p₁ p₂ p₃ : ℝ} (hd0 : 0 < d) (ht : 0 < t)
    (hx : 0 < x) (h₁ : x ≤ d * p₁) (h₂ : x ≤ d * p₂) (h₃ : x ≤ d * p₃)
    (ht' : u ≤ d * t) (hu' : t + x ≤ d * u) (hx' : u + (p₁ + (p₂ + p₃)) ≤ d * x) :
    0 ≤ (d ^ 2) ^ 2 - 5 * d ^ 2 + 3 := by
  -- `(d² - 1) u ≥ d x`
  have e1 : d * x ≤ (d ^ 2 - 1) * u := by nlinarith
  -- `d² x ≥ d u + 3 x`
  have e2 : d * u + 3 * x ≤ d ^ 2 * x := by nlinarith
  by_contra hneg
  rw [not_le] at hneg
  have hs1 : 0 < d ^ 2 - 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_pos hd0 hx]
  -- multiply `e2` by `d² - 1` and use `e1`
  have e3 : (d ^ 2 - 1) * (d * u) + 3 * (d ^ 2 - 1) * x ≤ (d ^ 2 - 1) * (d ^ 2 * x) := by
    nlinarith
  have e4 : d * (d * x) ≤ d * ((d ^ 2 - 1) * u) := mul_le_mul_of_nonneg_left e1 hd0.le
  have e5 : ((d ^ 2) ^ 2 - 5 * d ^ 2 + 3) * x ≥ 0 := by nlinarith
  nlinarith

/-- After a chain of length `n + 3` there are at most two vertices of the next depth. -/
theorem WGraph.IsGraded.card_level_le_two (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2)
    (hd' : d ^ 2 < (5 + √13) / 2) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 3) c) :
    (G.level (n + 3)).card ≤ 2 := by
  classical
  by_contra hcard
  rw [not_le, Finset.two_lt_card] at hcard
  obtain ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, h₁₂, h₁₃, h₂₃⟩ := hcard
  have hgap : (d ^ 2) ^ 2 - 5 * d ^ 2 + 3 < 0 := sq_sub_five_mul_add_three_neg hd hd'
  rw [h.mem_level] at hP₁ hP₂ hP₃
  -- the chain
  have hdn : G.depth (c n) = n := (hc.1 n (by omega)).1
  have hdn1 : G.depth (c (n + 1)) = n + 1 := (hc.1 (n + 1) (by omega)).1
  have hdn2 : G.depth (c (n + 2)) = n + 2 := (hc.1 (n + 2) (by omega)).1
  have ha : G.adj (c n) (c (n + 1)) = 1 := hc.2 n (by omega)
  have hb : G.adj (c (n + 1)) (c (n + 2)) = 1 := hc.2 (n + 1) (by omega)
  -- the three vertices are joined to the end of the chain
  have hm : ∀ P, G.depth P = n + 3 → (1 : ℝ) ≤ G.adj (c (n + 2)) P := fun P hP => by
    obtain ⟨p, hp, hadj⟩ := h.exists_parent P (by omega)
    rw [(hc.1 (n + 2) (by omega)).2 p (by omega)] at hadj
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hadj
  have hne : ∀ P, G.depth P = n + 3 → c (n + 1) ≠ P := fun P hP e => by
    rw [← e, hdn1] at hP
    omega
  -- the local inequality at each of the three vertices
  have hleg : ∀ P, G.depth P = n + 3 → G.wt (c (n + 2)) ≤ d * G.wt P := fun P hP => by
    have h1 := h.sum_adj_mul_wt_le P {c (n + 2)}
    rw [Finset.sum_singleton, h.adj_comm P (c (n + 2))] at h1
    have h2 := hm P hP
    have h3 := h.wt_pos (c (n + 2))
    nlinarith
  -- at `c n`
  have ht : G.wt (c (n + 1)) ≤ d * G.wt (c n) := by
    have h1 := h.sum_adj_mul_wt_le (c n) {c (n + 1)}
    rwa [Finset.sum_singleton, ha, Nat.cast_one, one_mul] at h1
  -- at `c (n + 1)`
  have hu : G.wt (c n) + G.wt (c (n + 2)) ≤ d * G.wt (c (n + 1)) := by
    have hne' : c n ≠ c (n + 2) := fun e => by
      rw [e, hdn2] at hdn
      omega
    have h1 := h.sum_adj_mul_wt_le (c (n + 1)) {c n, c (n + 2)}
    rwa [Finset.sum_pair hne', h.adj_comm (c (n + 1)) (c n), ha, hb, Nat.cast_one, one_mul,
      one_mul] at h1
  -- at `c (n + 2)`
  have hx : G.wt (c (n + 1)) + (G.wt P₁ + (G.wt P₂ + G.wt P₃)) ≤ d * G.wt (c (n + 2)) := by
    have h1 := h.sum_adj_mul_wt_le (c (n + 2)) {c (n + 1), P₁, P₂, P₃}
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne P₁ hP₁, hne P₂ hP₂, hne P₃ hP₃⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h₁₂, h₁₃⟩),
      Finset.sum_pair h₂₃, h.adj_comm (c (n + 2)) (c (n + 1)), hb, Nat.cast_one, one_mul] at h1
    have e₁ := hm P₁ hP₁
    have e₂ := hm P₂ hP₂
    have e₃ := hm P₃ hP₃
    have w₁ := h.wt_pos P₁
    have w₂ := h.wt_pos P₂
    have w₃ := h.wt_pos P₃
    nlinarith
  have := star_four_prolonged hd0 (h.wt_pos (c n))
    (h.wt_pos (c (n + 2))) (hleg P₁ hP₁) (hleg P₂ hP₂) (hleg P₃ hP₃) ht hu hx
  linarith

end Subfactor.Gap
