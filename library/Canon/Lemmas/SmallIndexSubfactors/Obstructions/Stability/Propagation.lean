import Canon.Lemmas.Subfactor.Gap.Level
import Canon.SmallIndexSubfactors.StableAtDepth
import Mathlib.Tactic

/-!
# A drop of the weights propagates along a graded graph

Let a weighted graded graph have eigenvalue `d = p + p⁻¹`, `0 < p < 1`. If it is stable at
depth `k` (no merge, split or multiple edge between the depths `k` and `k + 1`) and the weight
drops at least by the factor `p` along each of these edges, the same holds at every greater
depth, and the graph has only finitely many depths.

## Main definitions

* `SmallIndexSubfactors.IsStableDepth`: stability at a depth.
* `SmallIndexSubfactors.HasDropAt`: the weights drop by the factor `p` between two depths.

## Main results

* `SmallIndexSubfactors.stable_and_drop_of_le`: stability propagates.
* `SmallIndexSubfactors.exists_bound_depth`: the graph ends.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap Subfactor.Gap.WGraph

variable {V : Type*}

/-- A weighted graded graph is stable at depth `k`. -/
abbrev IsStableDepth (G : WGraph V) (k : ℕ) : Prop :=
  IsStableAtDepth G.adj G.depth k

/-- The weight drops at least by the factor `p` along every edge from depth `k` to depth
`k + 1`. -/
def HasDropAt (G : WGraph V) (p : ℝ) (k : ℕ) : Prop :=
  ∀ v w : V, G.depth v = k → G.depth w = k + 1 → G.adj v w ≠ 0 → G.wt w ≤ p * G.wt v

variable {G : WGraph V} {d p : ℝ} {k : ℕ}

/-- At a vertex above a stable depth with a drop, the weight one level up is at most `p` times
the weight of the vertex. -/
theorem up_le_of_drop (h : G.IsGraded d) (hp : 0 < p) (hd : p + p⁻¹ = d)
    (hs : IsStableDepth G k) (hb : HasDropAt G p k) {w : V} (hw : G.depth w = k + 1) :
    G.up w ≤ p * G.wt w := by
  classical
  obtain ⟨v, hv, hvw⟩ := h.exists_parent w (by omega)
  have hv' : G.depth v = k := by omega
  have hsum : ∑ z ∈ G.level k, (G.adj w z : ℝ) * G.wt z = G.wt v := by
    rw [Finset.sum_eq_single_of_mem v (h.mem_level.2 hv')]
    · rw [h.adj_comm, (hs v v w w hv' hv' hw hw hvw hvw).2, Nat.cast_one, one_mul]
    · intro z hz hzv
      by_contra h0
      have hz0 : G.adj z w ≠ 0 := fun h1 => h0 (by rw [h.adj_comm, h1, Nat.cast_zero, zero_mul])
      exact hzv ((hs z v w w (h.mem_level.1 hz) hv' hw hw hz0 hvw).1.2 rfl)
  have heq := h.up_add_sum_level hw
  rw [hsum] at heq
  have hle := hb v w hv' hw hvw
  have h1 : p⁻¹ * G.wt w ≤ G.wt v := by rwa [inv_mul_le_iff₀ hp]
  rw [← hd, add_mul] at heq
  linarith

/-- Stability and the drop pass from depth `k` to depth `k + 1`. -/
theorem stable_and_drop_succ (h : G.IsGraded d) (hp : 0 < p) (hp1 : p < 1)
    (hd : p + p⁻¹ = d) (hs : IsStableDepth G k) (hb : HasDropAt G p k) :
    IsStableDepth G (k + 1) ∧ HasDropAt G p (k + 1) := by
  classical
  have hpq : 1 < p⁻¹ := (one_lt_inv₀ hp).2 hp1
  have hdrop : ∀ v w : V, G.depth v = k + 1 → G.depth w = k + 1 + 1 →
      (G.adj v w : ℝ) * G.wt w ≤ p * G.wt v := by
    intro v w hv hw
    refine le_trans ?_ (up_le_of_drop h hp hd hs hb hv)
    rw [WGraph.up, hv]
    exact Finset.single_le_sum (fun y _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos y).le)
      (h.mem_level.2 hw)
  -- each parent carries at least `p⁻¹` times the child, once for each edge
  have hparent : ∀ v w : V, G.depth v = k + 1 → G.depth w = k + 1 + 1 →
      (G.adj v w : ℝ) ^ 2 * (p⁻¹ * G.wt w) ≤ (G.adj w v : ℝ) * G.wt v := by
    intro v w hv hw
    have h1 := hdrop v w hv hw
    have h2 : (G.adj v w : ℝ) * (p⁻¹ * G.wt w) ≤ G.wt v := by
      rw [mul_left_comm, inv_mul_le_iff₀ hp]
      exact h1
    rw [h.adj_comm w v, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hlt : d < 2 * p⁻¹ := by linarith
  refine ⟨fun v v' w w' hv hv' hw hw' hvw hv'w' => ⟨⟨?_, ?_⟩, ?_⟩, fun v w hv hw hvw => ?_⟩
  · -- no split
    rintro rfl
    by_contra hne
    have h1 := h.sum_le_up v {w, w'} (fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨by omega, hvw⟩
      · rw [Finset.mem_singleton.1 hy]
        exact ⟨by omega, hv'w'⟩)
    rw [Finset.sum_pair hne] at h1
    have h2 := h1.trans (up_le_of_drop h hp hd hs hb hv)
    have h3 : ∀ y, G.adj v y ≠ 0 → G.wt v ≤ d * G.wt y := fun y hy => by
      have := h.sum_adj_mul_wt_le y {v}
      rw [Finset.sum_singleton] at this
      refine le_trans (le_mul_of_one_le_left (h.wt_pos v).le ?_) this
      rw [h.adj_comm]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
    have h4 := h3 w hvw
    have h5 := h3 w' hv'w'
    have h6 : d * (G.wt w + G.wt w') ≤ d * (p * G.wt v) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h7 : 2 * G.wt v ≤ d * p * G.wt v := by linarith
    have h8 : d * p = p ^ 2 + 1 := by rw [← hd]; field_simp
    nlinarith [h.wt_pos v, mul_lt_mul_of_pos_right hp1 hp]
  · -- no merge
    rintro rfl
    by_contra hne
    have h1 := h.sum_adj_mul_wt_le w {v, v'}
    rw [Finset.sum_pair hne] at h1
    have h2 := hparent v w hv hw
    have h3 := hparent v' w hv' hw
    have h4 : (1 : ℝ) ≤ (G.adj v w : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero hvw)
    have h5 : (1 : ℝ) ≤ (G.adj v' w : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero hv'w')
    have hpos : 0 < p⁻¹ * G.wt w := mul_pos (by linarith) (h.wt_pos w)
    nlinarith [h.wt_pos w]
  · -- no multiple edge
    by_contra hne
    have h1 := h.sum_adj_mul_wt_le w {v}
    rw [Finset.sum_singleton] at h1
    have h2 := hparent v w hv hw
    have h4 : (4 : ℝ) ≤ (G.adj v w : ℝ) ^ 2 := by
      have : 2 ≤ G.adj v w := by omega
      exact_mod_cast Nat.pow_le_pow_left this 2
    have hpos : 0 < p⁻¹ * G.wt w := mul_pos (by linarith) (h.wt_pos w)
    nlinarith [h.wt_pos w]
  · refine le_trans (le_mul_of_one_le_left (h.wt_pos w).le ?_) (hdrop v w hv hw)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hvw

/-- Stability with a drop holds at every greater depth. -/
theorem stable_and_drop_of_le (h : G.IsGraded d) (hp : 0 < p) (hp1 : p < 1)
    (hd : p + p⁻¹ = d) (hs : IsStableDepth G k) (hb : HasDropAt G p k) {l : ℕ} (hkl : k ≤ l) :
    IsStableDepth G l ∧ HasDropAt G p l := by
  induction l, hkl using Nat.le_induction with
  | base => exact ⟨hs, hb⟩
  | succ l _ ih => exact stable_and_drop_succ h hp hp1 hd ih.1 ih.2

/-- A stable depth with a drop leaves only finitely many depths. -/
theorem exists_bound_depth (h : G.IsGraded d) (hp : 0 < p) (hp1 : p < 1)
    (hd : p + p⁻¹ = d) (hs : IsStableDepth G k) (hb : HasDropAt G p k) :
    ∃ N, ∀ v, G.depth v < N := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ v, G.depth v = k → G.wt v ≤ B :=
    ⟨∑ v ∈ G.level k, G.wt v, fun v hv =>
      Finset.single_le_sum (fun y _ => (h.wt_pos y).le) (h.mem_level.2 hv)⟩
  have hbound : ∀ i v, G.depth v = k + i → G.wt v ≤ p ^ i * B := by
    intro i
    induction i with
    | zero => intro v hv; simpa using hB v (by omega)
    | succ i ih =>
      intro v hv
      obtain ⟨u, hu, huv⟩ := h.exists_parent v (by omega)
      have h1 := (stable_and_drop_of_le h hp hp1 hd hs hb (Nat.le_add_right k i)).2 u v (by omega)
        (by omega) huv
      rw [pow_succ']
      calc G.wt v ≤ p * G.wt u := h1
        _ ≤ p * (p ^ i * B) := mul_le_mul_of_nonneg_left (ih u (by omega)) hp.le
        _ = p * p ^ i * B := by ring
  by_cases hB0 : B ≤ 0
  · refine ⟨k, fun v => ?_⟩
    by_contra hv
    rw [not_lt] at hv
    have := hbound (G.depth v - k) v (by omega)
    nlinarith [h.one_le_wt v, pow_pos hp (G.depth v - k)]
  rw [not_le] at hB0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / B by positivity) hp1
  refine ⟨k + N, fun v => ?_⟩
  by_contra hv
  rw [not_lt] at hv
  have h1 := hbound (G.depth v - k) v (by omega)
  have h2 : p ^ (G.depth v - k) ≤ p ^ N := pow_le_pow_of_le_one hp.le hp1.le (by omega)
  have h3 : p ^ N * B < 1 := by rwa [lt_div_iff₀ hB0] at hN
  nlinarith [h.one_le_wt v]

end SmallIndexSubfactors
