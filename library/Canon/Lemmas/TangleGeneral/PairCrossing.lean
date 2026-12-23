import Canon.Lemmas.TangleGeneral.PairProfile

/-!
# The outer crossings of a pair profile

A pair profile takes each level between the bottom and the gap exactly once, before `0`, and each
level between the gap and the top exactly once, after `0`; it lies below such a level to the left
of the crossing and above it to the right.

## Main results

* `TangleGeneral.IsPairProfile.exists_eq_left`, `exists_eq_right`: the crossings.
* `TangleGeneral.IsPairProfile.lt_iff_lt_of_le`, `lt_iff_lt_of_ge`: the sides of a crossing.
-/

open Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.IsPairProfile

variable {D : Set ℝ} {bot lo hi top : ℝ} {h : ℝ → ℝ} (hh : IsPairProfile D bot lo hi top h)
  (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
include hh hD hc h0

/-- Up to a point at or below the gap the height increases. -/
theorem strictMonoOn_inter_Iic {v : ℝ} (hv : v ∈ D) (hle : h v ≤ lo) :
    StrictMonoOn h (D ∩ Iic v) := by
  have hv0 : v ≤ 0 := le_of_not_gt fun h' ↦ (hh.above v hv h'.le).not_ge hle
  refine strictMonoOn_of_deriv_pos (hc.inter ordConnected_Iic).convex
    (hh.smooth.continuousOn.mono inter_subset_left) fun u hu ↦ ?_
  obtain ⟨huD, huv⟩ := interior_subset hu
  exact (hh.deriv_pos_of_le hD hc h0 hv hle).trans_le
    ((hh.strictAntiOn_deriv hD hc).antitoneOn ⟨huD, le_trans huv hv0⟩ ⟨hv, hv0⟩ huv)

/-- From a point at or above the gap on the height increases. -/
theorem strictMonoOn_inter_Ici {v : ℝ} (hv : v ∈ D) (hge : hi ≤ h v) :
    StrictMonoOn h (D ∩ Ici v) := by
  have hv0 : 0 ≤ v := le_of_not_gt fun h' ↦ (hh.below v hv h'.le).not_ge hge
  refine strictMonoOn_of_deriv_pos (hc.inter ordConnected_Ici).convex
    (hh.smooth.continuousOn.mono inter_subset_left) fun u hu ↦ ?_
  obtain ⟨huD, huv⟩ := interior_subset hu
  exact (hh.deriv_pos_of_ge hD hc h0 hv hge).trans_le
    ((hh.strictMonoOn_deriv hD hc).monotoneOn ⟨hv, hv0⟩ ⟨huD, le_trans hv0 huv⟩ huv)

omit hD in
/-- A level between the bottom and the gap is taken before `0`. -/
theorem exists_eq_left {y : ℝ} (hy : bot < y) (hy' : y < lo) :
    ∃ u ∈ D, u < 0 ∧ h u = y := by
  obtain ⟨a, ha, ha'⟩ := hh.exit_bot y hy
  have ha0 : a < 0 := lt_of_not_ge fun h' ↦
    ((hh.above a ha h').trans (ha' a ha le_rfl)).not_gt hy'
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo ha0.le
    (hh.smooth.continuousOn.mono (hc.out ha h0))
    (⟨ha' a ha le_rfl, hy'.trans (hh.above 0 h0 le_rfl)⟩ : y ∈ Ioo (h a) (h 0))
  exact ⟨u, hc.out ha h0 ⟨hu.1.le, hu.2.le⟩, hu.2, hu'⟩

omit hD in
/-- A level between the gap and the top is taken after `0`. -/
theorem exists_eq_right {y : ℝ} (hy : hi < y) (hy' : y < top) :
    ∃ u ∈ D, 0 < u ∧ h u = y := by
  obtain ⟨b, hb, hb'⟩ := hh.exit_top y hy'
  have hb0 : 0 < b := lt_of_not_ge fun h' ↦
    ((hb' b hb le_rfl).trans (hh.below b hb h')).not_gt hy
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo hb0.le
    (hh.smooth.continuousOn.mono (hc.out h0 hb))
    (⟨(hh.below 0 h0 le_rfl).trans hy, hb' b hb le_rfl⟩ : y ∈ Ioo (h 0) (h b))
  exact ⟨u, hc.out h0 hb ⟨hu.1.le, hu.2.le⟩, hu.1, hu'⟩

/-- Below a level at or below the gap the times are those before its crossing. -/
theorem lt_iff_lt_of_le {u v : ℝ} (hu : u ∈ D) (hle : h u ≤ lo) (hv : v ∈ D) :
    h v < h u ↔ v < u := by
  refine ⟨fun h' ↦ lt_of_not_ge fun huv ↦ h'.not_ge ?_, fun h' ↦
    hh.strictMonoOn_inter_Iic hD hc h0 hu hle ⟨hv, h'.le⟩ ⟨hu, mem_Iic.2 le_rfl⟩ h'⟩
  exact (hh.strictMonoOn_inter_Iic hD hc h0 hv (h'.le.trans hle)).monotoneOn ⟨hu, huv⟩
    ⟨hv, mem_Iic.2 le_rfl⟩ huv

/-- Above a level at or above the gap the times are those after its crossing. -/
theorem lt_iff_lt_of_ge {u v : ℝ} (hu : u ∈ D) (hge : hi ≤ h u) (hv : v ∈ D) :
    h u < h v ↔ u < v := by
  refine ⟨fun h' ↦ lt_of_not_ge fun huv ↦ h'.not_ge ?_, fun h' ↦
    hh.strictMonoOn_inter_Ici hD hc h0 hu hge ⟨hu, mem_Ici.2 le_rfl⟩ ⟨hv, h'.le⟩ h'⟩
  exact (hh.strictMonoOn_inter_Ici hD hc h0 hv (hge.trans h'.le)).monotoneOn
    ⟨hv, mem_Ici.2 le_rfl⟩ ⟨hu, huv⟩ huv

/-- A level at or below the gap is taken once. -/
theorem eq_of_eq_of_le {u v : ℝ} (hu : u ∈ D) (hle : h u ≤ lo) (hv : v ∈ D) (e : h v = h u) :
    v = u :=
  le_antisymm
    (le_of_not_gt fun h' ↦ ((hh.lt_iff_lt_of_le hD hc h0 hv (e.trans_le hle) hu).2 h').ne e.symm)
    (le_of_not_gt fun h' ↦ ((hh.lt_iff_lt_of_le hD hc h0 hu hle hv).2 h').ne e)

/-- A level at or above the gap is taken once. -/
theorem eq_of_eq_of_ge {u v : ℝ} (hu : u ∈ D) (hge : hi ≤ h u) (hv : v ∈ D) (e : h v = h u) :
    v = u :=
  le_antisymm
    (le_of_not_gt fun h' ↦ ((hh.lt_iff_lt_of_ge hD hc h0 hu hge hv).2 h').ne e.symm)
    (le_of_not_gt fun h' ↦ ((hh.lt_iff_lt_of_ge hD hc h0 hv (hge.trans_eq e.symm) hu).2 h').ne e)

end TangleGeneral.IsPairProfile
