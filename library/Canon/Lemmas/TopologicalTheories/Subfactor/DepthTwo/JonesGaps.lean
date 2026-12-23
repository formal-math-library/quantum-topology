import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.WeightOneVertex

/-!
# Gaps between the small weights

The weights below `2` of a standard λ-lattice are the numbers `2 cos (π / n)`, so an interval
between two consecutive ones contains no weight. Also, above a vertex of weight other than `d`
nothing has total weight below `√2` unless there is nothing.

## Main results

* `FarTopology.Subfactor.false_of_wt_mem_gap`: no weight between two consecutive values.
* `FarTopology.Subfactor.up_eq_zero_of_lt_sqrt_two`: the empty level above.
-/

open LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- No weight lies strictly between `2 cos (π / m)` and `2 cos (π / (m + 1))`. -/
theorem false_of_wt_mem_gap (hst : L.IsStandard) (v : L.PrincipalVertex) {m : ℕ} (hm : 3 ≤ m)
    (h1 : 2 * Real.cos (Real.pi / m) < L.wgraph.wt v)
    (h2 : L.wgraph.wt v < 2 * Real.cos (Real.pi / (m + 1 : ℕ))) : False := by
  obtain ⟨n, hn, hw⟩ := exists_wt_eq_two_cos hst v
    (h2.trans_le (by linarith [Real.cos_le_one (Real.pi / (m + 1 : ℕ))]))
  have mono : ∀ {a b : ℕ}, 3 ≤ a → a ≤ b → Real.cos (Real.pi / a) ≤ Real.cos (Real.pi / b) := by
    intro a b ha hab
    have hb : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ a)))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by exact_mod_cast (by omega : 0 < a))
        (by exact_mod_cast hab))
  rcases le_or_gt n m with h | h
  · linarith [mono hn h]
  · linarith [mono (a := m + 1) (b := n) (by omega) h]

/-- `2 cos (π / 7) < 2 cos (π / 8)` leave out the interval from `1804 / 1000` to `1844 / 1000`. -/
theorem not_wt_mem_Ioo_seven (hst : L.IsStandard) (v : L.PrincipalVertex)
    (h1 : 1804 / 1000 < L.wgraph.wt v) (h2 : L.wgraph.wt v < 1844 / 1000) : False := by
  refine false_of_wt_mem_gap hst v (m := 7) (by norm_num) ?_ ?_
  · have hb := Real.cos_bound (x := Real.pi / (7 : ℕ)) (by
      rw [abs_of_pos (by positivity)]
      push_cast
      linarith [Real.pi_lt_d4])
    rw [abs_le, abs_of_pos (by positivity : 0 < Real.pi / (7 : ℕ))] at hb
    push_cast at hb ⊢
    have e1 : 4487 / 10000 ≤ Real.pi / 7 := by linarith [Real.pi_gt_d4]
    have e2 : Real.pi / 7 ≤ 449 / 1000 := by linarith [Real.pi_lt_d4]
    have e3 := pow_le_pow_left₀ (by positivity) e2 4
    have e4 := pow_le_pow_left₀ (by norm_num) e1 2
    linarith [hb.2]
  · have e2 : Real.pi / (7 + 1 : ℕ) ≤ 393 / 1000 := by
      push_cast
      linarith [Real.pi_lt_d4]
    have e4 := pow_le_pow_left₀ (by positivity) e2 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / (7 + 1 : ℕ))]

/-- `2 cos (π / 9) < 2 cos (π / 10)` leave out the interval from `1881 / 1000` to `1901 / 1000`. -/
theorem not_wt_mem_Ioo_nine (hst : L.IsStandard) (v : L.PrincipalVertex)
    (h1 : 1881 / 1000 < L.wgraph.wt v) (h2 : L.wgraph.wt v < 1901 / 1000) : False := by
  refine false_of_wt_mem_gap hst v (m := 9) (by norm_num) ?_ ?_
  · have hb := Real.cos_bound (x := Real.pi / (9 : ℕ)) (by
      rw [abs_of_pos (by positivity)]
      push_cast
      linarith [Real.pi_lt_d4])
    rw [abs_le, abs_of_pos (by positivity : 0 < Real.pi / (9 : ℕ))] at hb
    push_cast at hb ⊢
    have e1 : 349 / 1000 ≤ Real.pi / 9 := by linarith [Real.pi_gt_d4]
    have e2 : Real.pi / 9 ≤ 3491 / 10000 := by linarith [Real.pi_lt_d4]
    have e3 := pow_le_pow_left₀ (by positivity) e2 4
    have e4 := pow_le_pow_left₀ (by norm_num) e1 2
    linarith [hb.2]
  · have e2 : Real.pi / (9 + 1 : ℕ) ≤ 31416 / 100000 := by
      push_cast
      linarith [Real.pi_lt_d4]
    have e4 := pow_le_pow_left₀ (by positivity) e2 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / (9 + 1 : ℕ))]

/-- Above a vertex whose weight is not `d` the total weight is `0` or at least `√2`, when
`2 < d < 1 + √2`. -/
theorem up_eq_zero_of_lt_sqrt_two (hst : L.IsStandard) (hd : 2 < L.modulus)
    (hd' : L.modulus < 1 + √2) {v : L.PrincipalVertex} (hv : L.wgraph.wt v ≠ L.modulus)
    (hup : L.wgraph.up v < √2) : L.wgraph.up v = 0 := by
  have h := L.isGraded_wgraph hst
  by_contra hne
  obtain ⟨y, hy, hvy⟩ : ∃ y : L.PrincipalVertex, y.1 = v.1 + 1 ∧ L.wgraph.adj v y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((h.up_eq_zero_iff v).2 hcon)
  have hs := h.sum_le_up v {y} fun t ht => by
    rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨hy, hvy⟩
  rw [Finset.sum_singleton] at hs
  rcases wt_eq_one_or_sqrt_two_le hst y with hy1 | hy2
  · exact hv (wt_eq_modulus_of_adj_of_wt_eq_one hst hd hd' hy1 (by rwa [h.adj_comm])).2
  · linarith

end FarTopology.Subfactor
