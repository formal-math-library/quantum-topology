import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.PrincipalGraph.GapArithmetic

/-!
# The level after a chain of length two has at most two vertices

A weighted graded graph with eigenvalue `d`, `4 < d ^ 2 < (5 + √13) / 2`, that is a chain up to
depth `2` has at most two vertices of depth `2`. Every such vertex `w` is joined to the end `x`
of the chain by `m w ≥ 1` edges and has weight `m w + up w / d`, while the weights of these
vertices, counted with `m w`, add up to `d ^ 2 - 1 < 4`. So there are at most three of them,
and if there are three then the numbers `up w` add up to at most `d * (d ^ 2 - 4) < 1`, hence
all vanish, and `d ^ 2 - 1` is the sum of the squares `m w ^ 2`: an integer in the open
interval from `3` to `4`.
-/

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- A weighted graded graph with `4 < d ^ 2 < (5 + √13) / 2` that is a chain up to depth `2` has
at most two vertices of depth `2`. -/
theorem WGraph.IsGraded.card_level_two_le_two (h : G.IsGraded d) (hd0 : 0 < d)
    (hd : 4 < d ^ 2) (hd' : d ^ 2 < (5 + √13) / 2) {c : ℕ → V} (hc : G.IsChainOf 2 c) :
    (G.level 2).card ≤ 2 := by
  have hd2 : 2 < d := by nlinarith
  have hgap : (d ^ 2) ^ 2 - 5 * d ^ 2 + 3 < 0 := sq_sub_five_mul_add_three_neg hd hd'
  have hlt : d * (d ^ 2 - 4) < 1 := GapArithmetic.mul_sub_four_lt_one hd2 rfl hgap
  have hs5 : d ^ 2 < 5 := by nlinarith
  -- the end `c 1` of the chain has weight `d`, and the level above it has weight `d ^ 2 - 1`
  have hx : G.depth (c 1) = 1 := (hc.1 1 (by norm_num)).1
  have hw0 : G.wt (c 0) = 1 := h.wt_chain_zero (n := 1) hc
  have hw1 : G.wt (c 1) = d := h.wt_chain_one (n := 0) hc
  have hsum : ∑ w ∈ G.level 2, (G.adj (c 1) w : ℝ) * G.wt w = d ^ 2 - 1 := by
    have hup := h.up_chain_top (n := 0) hc
    simp only [zero_add] at hup
    rw [hw0, hw1, WGraph.up, hx] at hup
    linarith
  -- every vertex of depth `2` is joined to `c 1`, and its weight is `m + up / d`
  have key : ∀ w ∈ G.level 2,
      G.adj (c 1) w ≠ 0 ∧ d * G.wt w = (G.adj (c 1) w : ℝ) * d + G.up w := by
    intro w hw
    have hdw : G.depth w = 2 := h.mem_level.1 hw
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hadj⟩ := h.exists_parent w (by omega)
      have hu1 : u = c 1 := (hc.1 1 (by norm_num)).2 u (by omega)
      rwa [hu1] at hadj
    · have hup := h.up_add_sum_level (x := w) (k := 1) hdw
      rw [h.level_eq_of_isChainOf hc (by norm_num : 1 < 2), Finset.sum_singleton, hw1,
        h.adj_comm w (c 1)] at hup
      linarith
  have hone : ∀ w ∈ G.level 2, (1 : ℝ) ≤ (G.adj (c 1) w : ℝ) := fun w hw => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (key w hw).1
  -- the count: `card * d + ∑ up ≤ d * (d ^ 2 - 1)`
  have hterm : ∀ w ∈ G.level 2, d + G.up w ≤ d * ((G.adj (c 1) w : ℝ) * G.wt w) := by
    intro w hw
    have h1 := hone w hw
    have h2 := h.up_nonneg w
    have h3 := (key w hw).2
    have h4 : d * ((G.adj (c 1) w : ℝ) * G.wt w) =
        (G.adj (c 1) w : ℝ) * ((G.adj (c 1) w : ℝ) * d + G.up w) := by
      rw [← h3]; ring
    rw [h4]
    have h5 : (0 : ℝ) ≤ (G.adj (c 1) w : ℝ) + 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h2,
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h5) hd0.le]
  have hcount : ((G.level 2).card : ℝ) * d + ∑ w ∈ G.level 2, G.up w ≤ d * (d ^ 2 - 1) := by
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum] at this
    exact this
  have hupsum : 0 ≤ ∑ w ∈ G.level 2, G.up w := Finset.sum_nonneg fun w _ => h.up_nonneg w
  by_contra hcard
  rw [not_le] at hcard
  -- exactly three vertices
  have hcard3 : (G.level 2).card = 3 := by
    have hle : ((G.level 2).card : ℝ) < 4 := by
      by_contra h4
      rw [not_lt] at h4
      nlinarith
    have : (G.level 2).card < 4 := by exact_mod_cast hle
    omega
  rw [hcard3] at hcount
  -- all `up w` vanish
  have hupz : ∀ w ∈ G.level 2, G.up w = 0 := by
    intro w hw
    have hle : G.up w ≤ ∑ y ∈ G.level 2, G.up y :=
      Finset.single_le_sum (fun y _ => h.up_nonneg y) hw
    rcases h.up_eq_zero_or_one_le w with h0 | h1
    · exact h0
    · push_cast at hcount
      nlinarith
  -- so `d ^ 2 - 1` is a sum of squares of integers
  have hsq : ((∑ w ∈ G.level 2, G.adj (c 1) w * G.adj (c 1) w : ℕ) : ℝ) = d ^ 2 - 1 := by
    rw [← hsum]
    push_cast
    refine Finset.sum_congr rfl fun w hw => ?_
    have h3 := (key w hw).2
    rw [hupz w hw, add_zero, mul_comm d] at h3
    rw [mul_right_cancel₀ hd0.ne' h3]
  have hgt : 3 < ∑ w ∈ G.level 2, G.adj (c 1) w * G.adj (c 1) w := by
    have : (3 : ℝ) < ((∑ w ∈ G.level 2, G.adj (c 1) w * G.adj (c 1) w : ℕ) : ℝ) := by
      rw [hsq]; linarith
    exact_mod_cast this
  have hlt4 : ∑ w ∈ G.level 2, G.adj (c 1) w * G.adj (c 1) w < 4 := by
    have : ((∑ w ∈ G.level 2, G.adj (c 1) w * G.adj (c 1) w : ℕ) : ℝ) < 4 := by
      rw [hsq]; linarith
    exact_mod_cast this
  omega

end Subfactor.Gap
