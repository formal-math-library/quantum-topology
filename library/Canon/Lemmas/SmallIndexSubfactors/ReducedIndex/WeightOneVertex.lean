import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Canon.Lemmas.Subfactor.Gap.Level

/-!
# A vertex of weight one

Below modulus `1 + √2`, a vertex of weight `1` of a standard λ-lattice of modulus above `2` has
one edge: the weights of its neighbours add up to `d < 1 + √2`, and each is `1` or at least `√2`.

## Main results

* `SmallIndexSubfactors.wt_eq_modulus_of_adj_of_wt_eq_one`: the neighbour has weight `d` and the
  edge is simple.
* `SmallIndexSubfactors.eq_of_adj_of_wt_eq_one`: there is only one neighbour.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- Below modulus `1 + √2` a neighbour of a vertex of weight `1` is its only neighbour. -/
theorem eq_of_adj_of_wt_eq_one (hst : L.IsStandard) (hd : 2 < L.modulus)
    (hd' : L.modulus < 1 + √2) {v u u' : L.PrincipalVertex} (hv : L.wgraph.wt v = 1)
    (hu : L.wgraph.adj v u ≠ 0) (hu' : L.wgraph.adj v u' ≠ 0) : u = u' := by
  classical
  set G := L.wgraph
  have h : G.IsGraded L.modulus := L.isGraded_wgraph hst
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra hne
  have hle := h.sum_adj_mul_wt_le v {u, u'}
  rw [Finset.sum_pair hne, hv, mul_one] at hle
  have h1 : G.wt u ≤ (G.adj v u : ℝ) * G.wt u :=
    le_mul_of_one_le_left (h.wt_pos u).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu)
  have h2 : G.wt u' ≤ (G.adj v u' : ℝ) * G.wt u' :=
    le_mul_of_one_le_left (h.wt_pos u').le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu')
  rcases wt_eq_one_or_sqrt_two_le hst u with hw | hw <;>
    rcases wt_eq_one_or_sqrt_two_le hst u' with hw' | hw'
  · -- two neighbours of weight `1`; what is left is less than `√2`
    have hall := h.eigen v (G.level (G.depth v + 1) ∪ G.level (G.depth v - 1)) fun w hw'' => by
      rw [Finset.mem_union, h.mem_level, h.mem_level]
      omega
    rw [hv, mul_one] at hall
    by_cases hthird : ∃ w, w ≠ u ∧ w ≠ u' ∧ G.adj v w ≠ 0
    · obtain ⟨w, hwu, hwu', hadj⟩ := hthird
      have hle3 := h.sum_adj_mul_wt_le v {w, u, u'}
      rw [Finset.sum_insert (by simp [hwu, hwu']), Finset.sum_pair hne, hv, mul_one] at hle3
      have h3 : G.wt w ≤ (G.adj v w : ℝ) * G.wt w :=
        le_mul_of_one_le_left (h.wt_pos w).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hadj)
      nlinarith [h.one_le_wt w, Real.sqrt_nonneg 2]
    · push Not at hthird
      have hge : L.modulus ≤ (G.adj v u : ℝ) + (G.adj v u' : ℝ) := by
        rw [← hall]
        calc ∑ w ∈ G.level (G.depth v + 1) ∪ G.level (G.depth v - 1), (G.adj v w : ℝ) * G.wt w
            = ∑ w ∈ (G.level (G.depth v + 1) ∪ G.level (G.depth v - 1)).filter
                (fun w => w = u ∨ w = u'), (G.adj v w : ℝ) * G.wt w := by
              refine (Finset.sum_filter_of_ne fun w _ hne0 => ?_).symm
              by_contra hw3
              rw [not_or] at hw3
              rw [hthird w hw3.1 hw3.2, Nat.cast_zero, zero_mul] at hne0
              exact hne0 rfl
          _ ≤ ∑ w ∈ {u, u'}, (G.adj v w : ℝ) * G.wt w := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw'' => ?_)
                fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le
              rw [Finset.mem_filter] at hw''
              rw [Finset.mem_insert, Finset.mem_singleton]
              exact hw''.2
          _ = (G.adj v u : ℝ) + (G.adj v u' : ℝ) := by
              rw [Finset.sum_pair hne, hw, hw', mul_one, mul_one]
      rw [hw, hw', mul_one, mul_one] at hle
      have hlt : (G.adj v u : ℝ) + (G.adj v u' : ℝ) < 3 := by nlinarith [Real.sqrt_nonneg 2]
      have hn : G.adj v u + G.adj v u' < 3 := by exact_mod_cast hlt
      have hn2 : (G.adj v u : ℝ) + (G.adj v u' : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hn
      linarith
  · linarith [hw, hw']
  · linarith [hw, hw']
  · nlinarith [Real.sqrt_nonneg 2]

/-- Below modulus `1 + √2` the neighbour of a vertex of weight `1` has weight `d`, and the edge
is simple. -/
theorem wt_eq_modulus_of_adj_of_wt_eq_one (hst : L.IsStandard) (hd : 2 < L.modulus)
    (hd' : L.modulus < 1 + √2) {v u : L.PrincipalVertex} (hv : L.wgraph.wt v = 1)
    (hu : L.wgraph.adj v u ≠ 0) : L.wgraph.adj v u = 1 ∧ L.wgraph.wt u = L.modulus := by
  classical
  set G := L.wgraph
  have h : G.IsGraded L.modulus := L.isGraded_wgraph hst
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hall := h.eigen v (insert u (G.level (G.depth v + 1) ∪ G.level (G.depth v - 1)))
    fun w hw => by
      rw [Finset.mem_insert, Finset.mem_union, h.mem_level, h.mem_level]
      exact Or.inr (by omega)
  have hsingle : ∑ w ∈ insert u (G.level (G.depth v + 1) ∪ G.level (G.depth v - 1)),
      (G.adj v w : ℝ) * G.wt w = (G.adj v u : ℝ) * G.wt u := by
    refine Finset.sum_eq_single_of_mem u (Finset.mem_insert_self _ _) fun w _ hwu => ?_
    rcases Nat.eq_zero_or_pos (G.adj v w) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
    · exact absurd (eq_of_adj_of_wt_eq_one hst hd hd' hv hpos.ne' hu) hwu
  rw [hsingle, hv, mul_one] at hall
  have hadj : G.adj v u = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ (G.adj v u : ℝ) := by
      have hpos : 1 < G.adj v u := Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 hu) (Ne.symm hne)
      exact_mod_cast hpos
    rcases wt_eq_one_or_sqrt_two_le hst u with hw | hw
    · rw [hw, mul_one] at hall
      have hlt : (G.adj v u : ℝ) < 3 := by nlinarith [Real.sqrt_nonneg 2]
      have hn : G.adj v u < 3 := by exact_mod_cast hlt
      have hn2 : (G.adj v u : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hn
      linarith
    · nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hadj, by rw [← hall, hadj, Nat.cast_one, one_mul]⟩

end SmallIndexSubfactors
