import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zeros through which a function decreases

A function of a real variable with negative derivative at each of its zeros on an interval has at
most one zero there.

## Main results

* `Canon.eq_of_zero_of_deriv_neg`
-/

open Set Filter
open scoped Topology

namespace Canon

/-- A function that decreases through each of its zeros has at most one. -/
theorem eq_of_zero_of_deriv_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : f a = 0) (hb : f b = 0)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ y ∈ Icc a b, f y = 0 → ∃ d, d < 0 ∧ HasDerivAt f d y) : a = b := by
  by_contra hne
  have hlt := lt_of_le_of_ne hab hne
  have hside : ∀ y ∈ Icc a b, f y = 0 → (∀ᶠ z in 𝓝[>] y, f z < 0) ∧ ∀ᶠ z in 𝓝[<] y, 0 < f z := by
    intro y hy hfy
    obtain ⟨d, hd, hD⟩ := h y hy hfy
    have ht := hasDerivAt_iff_tendsto_slope.1 hD
    have he : ∀ᶠ z in 𝓝[≠] y, slope f y z < 0 := ht.eventually (eventually_lt_nhds hd)
    constructor
    · filter_upwards [he.filter_mono (nhdsGT_le_nhdsNE y), self_mem_nhdsWithin] with z hz hzy
      rw [slope_def_field, hfy, sub_zero, div_neg_iff] at hz
      rcases hz with ⟨-, h1⟩ | ⟨h1, -⟩
      · linarith [show y < z from hzy]
      · exact h1
    · filter_upwards [he.filter_mono (nhdsLT_le_nhdsNE y), self_mem_nhdsWithin] with z hz hzy
      rw [slope_def_field, hfy, sub_zero, div_neg_iff] at hz
      rcases hz with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1
      · linarith [show z < y from hzy]
  obtain ⟨u, ⟨hau, hub⟩, hfu⟩ :=
    ((show ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a b from Ioo_mem_nhdsGT hlt).and
      (hside a ⟨le_rfl, hab⟩ ha).1).exists
  have hcl : IsClosed {y ∈ Icc u b | f y = 0} :=
    (hc.mono (Icc_subset_Icc hau.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  obtain ⟨z, ⟨⟨huz, hzb⟩, hfz⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hcl
    fun y hy => hy.1).exists_isLeast ⟨b, ⟨hub.le, le_rfl⟩, hb⟩
  have huz' : u < z := huz.lt_of_ne fun e => hfu.ne (e ▸ hfz)
  obtain ⟨w, ⟨huw, hwz⟩, hfw⟩ :=
    ((show ∀ᶠ v in 𝓝[<] z, v ∈ Ioo u z from Ioo_mem_nhdsLT huz').and
      (hside z ⟨(hau.trans huz').le, hzb⟩ hfz).2).exists
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo huw.le
    (hc.mono (Icc_subset_Icc hau.le (hwz.le.trans hzb))) ⟨hfu, hfw⟩
  linarith [hmin ⟨⟨hy.1.le, hy.2.le.trans (hwz.le.trans hzb)⟩, hfy⟩, hy.2]

end Canon
