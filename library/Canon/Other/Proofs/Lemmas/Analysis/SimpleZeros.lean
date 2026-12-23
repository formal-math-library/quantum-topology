import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Sign

/-!
# The parity of the number of simple zeros

A real function of one variable with only simple zeros in an interval has finitely many of them,
and their number is even exactly when it has the same sign at both ends.
-/

open Set Filter
open scoped Topology

namespace Canon

variable {g : ℝ → ℝ} {a b : ℝ}

/-- A simple zero has points of opposite signs arbitrarily near it, on its two sides. -/
theorem exists_mul_neg_of_deriv_ne_zero {z : ℝ} (hz : g z = 0) (hd : deriv g z ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), g (z - δ) * g (z + δ) < 0 := by
  have hh : HasDerivAt g (deriv g z) z := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have ht := hh.tendsto_slope
  have key : ∀ᶠ y in 𝓝[≠] z, 0 < slope g z y * deriv g z := by
    have := (ht.mul_const (deriv g z)).eventually_const_lt (u := 0) (mul_self_pos.2 hd)
    exact this
  have hp : Tendsto (fun δ => z + δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 z (add_zero z)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
      exact (mem_Ioi.1 hδ).ne'
  have hm : Tendsto (fun δ => z - δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).tendsto' 0 z (sub_zero z)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [mem_compl_iff, mem_singleton_iff, sub_eq_self]
      exact (mem_Ioi.1 hδ).ne'
  filter_upwards [hp.eventually key, hm.eventually key, self_mem_nhdsWithin] with δ h1 h2 hδ
  rw [mem_Ioi] at hδ
  simp only [slope_def_field, hz, sub_zero, add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
  have h3 : 0 < g (z + δ) * deriv g z := by
    rw [div_mul_eq_mul_div, div_pos_iff_of_pos_right hδ] at h1
    exact h1
  have h4 : g (z - δ) * deriv g z < 0 := by
    rw [div_mul_eq_mul_div, div_neg, neg_pos] at h2
    rwa [div_lt_iff₀ hδ, zero_mul] at h2
  nlinarith [mul_neg_of_neg_of_pos h4 h3, mul_self_pos.2 hd]

/-- Simple zeros of a continuous function are finitely many in a compact interval. -/
theorem finite_zeros_of_deriv_ne_zero (hg : ContinuousOn g (Icc a b))
    (hs : ∀ z ∈ Icc a b, g z = 0 → deriv g z ≠ 0) : {z ∈ Icc a b | g z = 0}.Finite := by
  have hc : IsCompact {z ∈ Icc a b | g z = 0} :=
    isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton : IsClosed {(0 : ℝ)}))
      fun z hz => hz.1
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  have := ((differentiableAt_of_deriv_ne_zero (hs z hz.1 hz.2)).hasDerivAt).eventually_ne
    (hs z hz.1 hz.2) (c := 0)
  exact inf_principal_eq_bot.2 (mem_of_superset this fun y hy h => hy h.2)

/-- The number of simple zeros in an interval is even exactly when the function has the same sign
at both ends. -/
theorem even_ncard_zeros_iff (hab : a < b) (hg : ContinuousOn g (Icc a b)) (ha : g a ≠ 0)
    (hb : g b ≠ 0) (hs : ∀ z ∈ Icc a b, g z = 0 → deriv g z ≠ 0) :
    Even {z ∈ Ioo a b | g z = 0}.ncard ↔ 0 < g a * g b := by
  have hfin : {z ∈ Ioo a b | g z = 0}.Finite :=
    (finite_zeros_of_deriv_ne_zero hg hs).subset fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  generalize hn : {z ∈ Ioo a b | g z = 0}.ncard = n
  induction n generalizing a with
  | zero =>
    refine iff_of_true Even.zero ((mul_ne_zero ha hb).lt_or_gt.resolve_left fun hneg => ?_)
    have h0 : (0 : ℝ) ∈ g '' Ioo a b := by
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact intermediate_value_Ioo' hab.le hg ⟨h2, h1⟩
      · exact intermediate_value_Ioo hab.le hg ⟨h1, h2⟩
    obtain ⟨z, hz, hz0⟩ := h0
    exact ((Set.ncard_eq_zero hfin).1 hn).subset ⟨hz, hz0⟩
  | succ k ih =>
    have hne : {z ∈ Ioo a b | g z = 0}.Nonempty :=
      (Set.ncard_pos hfin).1 (hn ▸ Nat.succ_pos k)
    obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ := hfin.exists_minimal hne
    have hfirst : ∀ y ∈ Ioo a z, g y ≠ 0 := fun y hy hy0 =>
      hy.2.not_ge (hmin ⟨⟨hy.1, hy.2.trans hz.2⟩, hy0⟩ hy.2.le)
    have hrest : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ {y ∈ Ioo a b | g y = 0}, z < y → z + δ < y := by
      refine (hfin.eventually_all).2 fun y hy => ?_
      by_cases h : z < y
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h))] with δ hδ _
        linarith [mem_Iio.1 hδ]
      · exact Eventually.of_forall fun δ h' => absurd h' h
    obtain ⟨δ, ⟨hsign, hafter, hδb⟩, hδ⟩ := ((exists_mul_neg_of_deriv_ne_zero hz0
      (hs z (Ioo_subset_Icc_self hz) hz0)).and (hrest.and (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < min (b - z) (z - a) from
          lt_min (sub_pos.2 hz.2) (sub_pos.2 hz.1)))))).and self_mem_nhdsWithin |>.exists
    replace hδb : δ < b - z ∧ δ < z - a := lt_min_iff.1 hδb
    replace hδ : 0 < δ := hδ
    have hsub : Icc (z + δ) b ⊆ Icc a b := Icc_subset_Icc (by linarith [hz.1]) le_rfl
    have hset : {y ∈ Ioo (z + δ) b | g y = 0} = {y ∈ Ioo a b | g y = 0} \ {z} := by
      ext y
      constructor
      · rintro ⟨hy, hy0⟩
        exact ⟨⟨⟨by linarith [hy.1, hz.1], hy.2⟩, hy0⟩, fun e => by
          rw [mem_singleton_iff] at e; linarith [hy.1]⟩
      · rintro ⟨hy, hne'⟩
        refine ⟨⟨hafter y hy (lt_of_le_of_ne (le_of_not_gt fun h => hfirst y ⟨hy.1.1, h⟩ hy.2)
          (Ne.symm hne')), hy.1.2⟩, hy.2⟩
    have hsame : 0 < g a * g (z - δ) := by
      refine (mul_ne_zero ha (left_ne_zero_of_mul hsign.ne)).lt_or_gt.resolve_left fun hneg => ?_
      have hsub' : Icc a (z - δ) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith [hz.2])
      have h0 : (0 : ℝ) ∈ g '' Ioo a (z - δ) := by
        rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_Ioo' (by linarith) (hg.mono hsub') ⟨h2, h1⟩
        · exact intermediate_value_Ioo (by linarith) (hg.mono hsub') ⟨h1, h2⟩
      obtain ⟨y, hy, hy0⟩ := h0
      exact hfirst y ⟨hy.1, by linarith [hy.2]⟩ hy0
    have hk := ih (a := z + δ) (by linarith) (hg.mono hsub) (right_ne_zero_of_mul hsign.ne)
      (fun y hy => hs y (hsub hy)) (by rw [hset]; exact hfin.sdiff) (by
        rw [hset, Set.ncard_sdiff_singleton_of_mem (show z ∈ {y ∈ Ioo a b | g y = 0} from ⟨hz, hz0⟩),
          hn, Nat.add_sub_cancel])
    rw [Nat.even_add_one]
    refine (not_congr hk).trans ?_
    constructor
    · intro h
      have h' : g (z + δ) * g b < 0 :=
        (not_lt.1 h).lt_of_ne (mul_ne_zero (right_ne_zero_of_mul hsign.ne) hb)
      rcases mul_neg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases mul_neg_iff.1 hsign with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        nlinarith [hsame]
    · intro h h'
      rcases mul_neg_iff.1 hsign with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith [hsame]

end Canon
