/-
A flat cover is locally compact.
-/
import Canon.Lemmas.Surface.FlatCover.Star
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Local compactness

A regular point has a compact disc of a chart around it, and a singular point the finitely many
closed quarters of a smaller star.

* `Surface.FlatCover.locallyCompactSpace`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- **A flat cover is locally compact.** -/
theorem locallyCompactSpace [T2Space X] (D : FlatCover G X) : LocallyCompactSpace X := by
  classical
  suffices WeaklyLocallyCompactSpace X from inferInstance
  refine ⟨fun x => ?_⟩
  by_cases h : ∀ q, D.point q ≠ some x
  · obtain ⟨e, -, hx⟩ := D.exists_chart x h
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source hx))
    refine ⟨e.symm '' Metric.closedBall (e x) r,
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub),
      mem_of_superset (inter_mem (e.open_source.mem_nhds hx)
        ((e.continuousAt hx) (Metric.closedBall_mem_nhds _ hr))) fun y hy => ?_⟩
    exact ⟨e y, hy.2, e.left_inv hy.1⟩
  push Not at h
  obtain ⟨q, hq⟩ := h
  have hper : 0 < D.period q := Nat.pos_of_ne_zero fun h => by
    rw [(D.period_eq_zero_iff q).1 h] at hq
    simp at hq
  set s := D.radius / 2
  have hs : s ∈ Ioo 0 D.radius := ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
  -- a closed quarter with its centre
  set K : Set ℂ := Metric.closedBall 0 s ∩ {z | 0 ≤ z.re ∧ 0 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_const continuous_im))
  have hKQ : ∀ z ∈ K, z ≠ 0 → z ∈ quarterDisc D.radius := fun z hz h0 =>
    ⟨hz.2.1, hz.2.2, h0, (mem_closedBall_zero_iff.1 hz.1).trans_lt hs.2⟩
  let Φ : ℤ → ℂ → X := fun k z => if z = 0 then x else D.quarter q k z
  have hΦ : ∀ k, ContinuousOn (Φ k) K := by
    intro k z hz
    by_cases h0 : z = 0
    · subst h0
      refine (continuousWithinAt_sdiff_self).1 ?_
      have hlim : Tendsto (D.quarter q k) (𝓝[K \ {0}] 0) (𝓝 x) :=
        (D.tendsto_point q x hq k).mono_left
          (nhdsWithin_mono _ fun w hw => hKQ w hw.1 hw.2)
      rw [ContinuousWithinAt, show Φ k 0 = x from if_pos rfl]
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => (if_neg hw.2).symm)
    · have hcont : ContinuousOn (D.quarter q k) (quarterDisc D.radius) := by
        have h := (IsNatural.continuousOn (D.quarter_natural q k)).comp
          (f := fun z => I ^ k * z) (by fun_prop) (mapsTo_image _ (quarterDisc D.radius))
        exact h.congr fun z _ => by simp [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)]
      have hmem : K \ {0} ∈ 𝓝[K] z :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0))
      have := (hcont.mono fun w (hw : w ∈ K \ {0}) => hKQ w hw.1 hw.2) z ⟨hz, h0⟩
      exact (this.congr (fun w hw => if_neg hw.2) (if_neg h0)).mono_of_mem_nhdsWithin hmem
  refine ⟨insert x (⋃ j ∈ Finset.range (D.period q), Φ j '' K),
    ((Finset.range (D.period q)).isCompact_biUnion fun j _ =>
      hK.image_of_continuousOn (hΦ j)).insert x,
    mem_of_superset (D.mem_nhds_point q x hq s hs) ?_⟩
  rintro y (rfl | hy)
  · exact mem_insert _ _
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
  have hp : (0 : ℤ) < D.period q := by exact_mod_cast hper
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hp.ne')
  refine Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 ?_, z, ⟨?_, hz.1, hz.2.1⟩, ?_⟩)
  · exact_mod_cast hj ▸ Int.emod_lt_of_pos k hp
  · exact mem_closedBall_zero_iff.2 hz.2.2.2.le
  · rw [show Φ j z = D.quarter q j z from if_neg hz.2.2.1,
      quarter_eq_of_dvd q (Int.dvd_sub_self_of_emod_eq hj)]

end Surface.FlatCover
