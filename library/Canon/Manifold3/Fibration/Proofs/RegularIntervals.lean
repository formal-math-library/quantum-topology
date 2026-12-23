/-
The intervals where a function is at least a regular value.
-/
import Canon.Other.Proofs.Lemmas.Analysis.FiniteLevelSets
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The intervals above a regular value

Where a function on the unit interval is at least a regular value, which exceeds its values at
the ends, is the union of finitely many disjoint intervals, at whose ends it crosses the value.

## Main result

* `Real.exists_regularIntervals`
-/

open Set Filter
open scoped Topology

namespace Real

/-- The part of `[0, 1]` where a function is at least a regular value exceeding its values at both
ends is a disjoint union of finitely many intervals of positive length. -/
theorem exists_regularIntervals {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (h0 : g 0 < s)
    (h1 : g 1 < s) (hd : ∀ t ∈ Icc (0 : ℝ) 1, g t = s → deriv g t ≠ 0) :
    ∃ J : Finset (ℝ × ℝ),
      (∀ i ∈ J, i.1 < i.2 ∧ Icc i.1 i.2 ⊆ Ioo 0 1 ∧ g i.1 = s ∧ g i.2 = s ∧
        (∀ t ∈ Ioo i.1 i.2, s < g t) ∧ 0 < deriv g i.1 ∧ deriv g i.2 < 0) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Icc i.1 i.2) (Icc j.1 j.2)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, s ≤ g t → ∃ i ∈ J, t ∈ Icc i.1 i.2 := by
  classical
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, g t = s → HasDerivAt g (deriv g t) t := fun t ht hts =>
    (differentiableAt_of_deriv_ne_zero (hd t ht hts)).hasDerivAt
  have hZfin : {t ∈ Icc (0 : ℝ) 1 | g t = s}.Finite :=
    Canon.finite_setOf_of_forall_eventually_not isCompact_Icc fun t ht => by
      by_cases hts : g t = s
      · exact ((hder t ht hts).eventually_ne (hd t ht hts)).mono fun u hu h => hu h
      · exact (hg.continuousAt.eventually_ne hts).filter_mono nhdsWithin_le_nhds
  set Z := hZfin.toFinset
  have hZ : ∀ t, t ∈ Z ↔ t ∈ Icc (0 : ℝ) 1 ∧ g t = s := fun t => hZfin.mem_toFinset
  have hZI : ∀ t ∈ Z, t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    obtain ⟨ht01, hts⟩ := (hZ t).1 ht
    exact ⟨ht01.1.lt_of_ne fun h => h0.ne (h ▸ hts), ht01.2.lt_of_ne fun h => h1.ne (h ▸ hts)⟩
  let J := (Z ×ˢ Z).filter fun i : ℝ × ℝ => i.1 < i.2 ∧ ∀ t ∈ Ioo i.1 i.2, s < g t
  have hJ : ∀ i ∈ J, i.1 < i.2 ∧ Icc i.1 i.2 ⊆ Ioo 0 1 ∧ g i.1 = s ∧ g i.2 = s ∧
      (∀ t ∈ Ioo i.1 i.2, s < g t) ∧ 0 < deriv g i.1 ∧ deriv g i.2 < 0 := fun i hi => by
    obtain ⟨hiZ, hlt, hpos⟩ := Finset.mem_filter.1 hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hiZ
    obtain ⟨hu01, hus⟩ := (hZ _).1 hu
    obtain ⟨hv01, hvs⟩ := (hZ _).1 hv
    refine ⟨hlt, fun t ht => ⟨(hZI _ hu).1.trans_le ht.1, ht.2.trans_lt (hZI _ hv).2⟩,
      hus, hvs, hpos, lt_of_le_of_ne ?_ (hd _ hu01 hus).symm,
      lt_of_le_of_ne ?_ (hd _ hv01 hvs)⟩
    · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hder _ hu01 hus)).mono_left
        (nhdsWithin_mono i.1 (show Ioi i.1 ⊆ {i.1}ᶜ from fun t ht => ht.ne'))) ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      rw [slope_def_field]
      exact div_nonneg (by linarith [hpos t ht]) (by linarith [ht.1])
    · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hder _ hv01 hvs)).mono_left
        (nhdsWithin_mono i.2 (show Iio i.2 ⊆ {i.2}ᶜ from fun t ht => ht.ne))) ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (by linarith [hpos t ht]) (by linarith [ht.2])
  refine ⟨J, hJ, fun i hi j hj hne => ?_, ?_⟩
  · have key : ∀ i ∈ J, ∀ j ∈ J, i.1 ≤ j.1 → i ≠ j → Disjoint (Icc i.1 i.2) (Icc j.1 j.2) := by
      intro i hi j hj hle hne
      obtain ⟨-, -, -, hiv, hip, -, hid⟩ := hJ i hi
      obtain ⟨hjlt, -, hju, hjv, hjp, hjd, -⟩ := hJ j hj
      refine disjoint_left.2 fun t hti htj => ?_
      rcases hle.lt_or_eq with h | h
      · rcases (htj.1.trans hti.2).lt_or_eq with h' | h'
        · exact (hip _ ⟨h, h'⟩).ne' hju
        · rw [h'] at hjd
          linarith
      · rcases lt_trichotomy i.2 j.2 with h' | h' | h'
        · exact (hjp _ ⟨h ▸ (hJ i hi).1, h'⟩).ne' hiv
        · exact hne (Prod.ext h h')
        · exact (hip _ ⟨h ▸ hjlt, h'⟩).ne' hjv
    rcases le_total i.1 j.1 with h | h
    exacts [key i hi j hj h hne, (key j hj i hi h (Ne.symm hne)).symm]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, s < g t → ∃ i ∈ J, t ∈ Icc i.1 i.2 := fun t ht hts => by
    obtain ⟨a, ha, has⟩ := intermediate_value_Icc ht.1 hg.continuousOn ⟨h0.le, hts.le⟩
    obtain ⟨b, hb, hbs⟩ := intermediate_value_Icc' ht.2 hg.continuousOn ⟨h1.le, hts.le⟩
    have hl : (Z.filter (· ≤ t)).Nonempty :=
      ⟨a, Finset.mem_filter.2 ⟨(hZ a).2 ⟨⟨ha.1, ha.2.trans ht.2⟩, has⟩, ha.2⟩⟩
    have hr : (Z.filter (t ≤ ·)).Nonempty :=
      ⟨b, Finset.mem_filter.2 ⟨(hZ b).2 ⟨⟨ht.1.trans hb.1, hb.2⟩, hbs⟩, hb.1⟩⟩
    obtain ⟨huZ, hut⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    obtain ⟨hvZ, htv⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
    set u := (Z.filter (· ≤ t)).max' hl
    set v := (Z.filter (t ≤ ·)).min' hr
    have hut' : u < t := hut.lt_of_ne fun h => hts.ne' (h ▸ ((hZ u).1 huZ).2)
    have htv' : t < v := htv.lt_of_ne fun h => hts.ne' (h ▸ ((hZ v).1 hvZ).2)
    refine ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨huZ, hvZ⟩, hut'.trans htv',
      fun w hw => ?_⟩, hut, htv⟩
    by_contra hws
    rw [not_lt] at hws
    have h01 : ∀ z, u ≤ z → z ≤ v → z ∈ Icc (0 : ℝ) 1 := fun z h h' =>
      ⟨(hZI u huZ).1.le.trans h, h'.trans (hZI v hvZ).2.le⟩
    rcases le_total w t with hwt | hwt
    · obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc hwt hg.continuousOn ⟨hws, hts.le⟩
      exact not_le.2 (hw.1.trans_le hz.1) (Finset.le_max' _ z (Finset.mem_filter.2
        ⟨(hZ z).2 ⟨h01 z (hw.1.le.trans hz.1) (hz.2.trans htv), hzs⟩, hz.2⟩))
    · obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc' hwt hg.continuousOn ⟨hws, hts.le⟩
      exact not_le.2 (hz.2.trans_lt hw.2) (Finset.min'_le _ z (Finset.mem_filter.2
        ⟨(hZ z).2 ⟨h01 z (hut.trans hz.1) (hz.2.trans hw.2.le), hzs⟩, hz.1⟩))
  intro t ht hts
  rcases hts.lt_or_eq with hts | hts
  · exact hpos t ht hts
  have hclosed : IsClosed (⋃ i ∈ J, Icc i.1 i.2) :=
    J.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
  suffices h : t ∈ closure {w | w ∈ Icc (0 : ℝ) 1 ∧ s < g w} by
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (hclosed.closure_subset_iff.2
      (fun w hw => mem_iUnion₂.2 (by obtain ⟨i, hi, h⟩ := hpos w hw.1 hw.2; exact ⟨i, hi, h⟩)) h)
    exact ⟨i, hi, hti⟩
  have htI := hZI t ((hZ t).2 ⟨ht, hts.symm⟩)
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hder t ht hts.symm)
  rw [mem_closure_iff_frequently]
  rcases lt_or_gt_of_ne (hd t ht hts.symm) with hneg | hp
  · have hev : ∀ᶠ w in 𝓝[<] t, w ∈ Icc (0 : ℝ) 1 ∧ s < g w := by
      filter_upwards [(hslope.mono_left (nhdsWithin_mono t fun w (hw : w < t) => hw.ne)).eventually
        (gt_mem_nhds hneg), Ioo_mem_nhdsLT htI.1] with w hw hwI
      refine ⟨⟨hwI.1.le, hwI.2.le.trans ht.2⟩, ?_⟩
      rw [slope_def_field, div_lt_iff_of_neg (by linarith [hwI.2])] at hw
      linarith
    exact hev.frequently.filter_mono nhdsWithin_le_nhds
  · have hev : ∀ᶠ w in 𝓝[>] t, w ∈ Icc (0 : ℝ) 1 ∧ s < g w := by
      filter_upwards [(hslope.mono_left (nhdsWithin_mono t fun w (hw : t < w) => hw.ne')).eventually
        (lt_mem_nhds hp), Ioo_mem_nhdsGT htI.2] with w hw hwI
      refine ⟨⟨ht.1.trans hwI.1.le, hwI.2.le⟩, ?_⟩
      rw [slope_def_field, lt_div_iff₀ (by linarith [hwI.1])] at hw
      linarith
    exact hev.frequently.filter_mono nhdsWithin_le_nhds

end Real
