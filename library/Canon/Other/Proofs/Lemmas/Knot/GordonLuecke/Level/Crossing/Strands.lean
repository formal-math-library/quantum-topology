import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.ArcEnds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.SameEnds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Window
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.CoreHeight

/-!
# Strands of the knot over a window

Over the interval of levels of a window the knot has no critical height, so on each of its strands
the height is injective. A point of the frontier of the outside of the tube lies at the height of
the point of the core below it, and points near it lie over the same strand.

## Main results

* `Canon.GordonLuecke.LevelWindow.deriv_height_ne_zero`
* `Canon.GordonLuecke.LevelWindow.eq_of_mem_strand`
* `Canon.GordonLuecke.LevelWindow.coreOf_mem_strand`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.LevelWindow

open ThinPosition

variable {S : SurgeryPair} (W : LevelWindow S)

/-- Over the interval of the knot its height has no critical point. -/
theorem deriv_height_ne_zero {t : ℝ} (ht : height S.knot t ∈ Icc W.lo W.hi) :
    deriv (height S.knot) t ≠ 0 := fun h => by
  obtain ⟨s, hs, hd, -⟩ := exists_angle_of_critical S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.coreCircle_tube h
  exact W.knot_interval.deriv_tubeHeight_ne_zero (by rw [tubeHeight, hs]; exact ht) hd

/-- Some point of the knot is outside the interval. -/
theorem exists_height_notMem : ∃ t, height S.knot t ∉ Icc W.lo W.hi := by
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (contDiff_height S.knot).continuous.continuousOn
  refine ⟨t, fun hI => W.deriv_height_ne_zero hI (IsLocalMax.deriv_eq_zero ?_)⟩
  refine Filter.Eventually.of_forall fun u => ?_
  obtain ⟨v, hv, e⟩ := (periodic_height S.knot).exists_mem_Ico₀ one_pos u
  rw [e]
  exact ht ⟨hv.1, hv.2.le⟩

/-- Two points of one strand at one height are equal. -/
theorem eq_of_mem_strand {p q : SphereThree}
    (h : q ∈ connectedComponentIn (S.knot.1.sphereImage ∩ {p | p.1 3 ∈ Ioo W.lo W.hi}) p)
    (he : q.1 3 = p.1 3) : q = p := by
  obtain ⟨x, rfl⟩ := (range_sphereCurve S.knot).superset
    (connectedComponentIn_nonempty_iff.1 ⟨q, h⟩).1
  obtain ⟨y, rfl⟩ := (range_sphereCurve S.knot).superset (connectedComponentIn_subset _ _ h).1
  obtain ⟨t₀, ht₀⟩ := W.exists_height_notMem
  obtain ⟨k, hk⟩ := exists_uIcc_of_mem_strand (fun h' => ht₀ (Ioo_subset_Icc_self h')) h
  have hper : height S.knot (y + k) = height S.knot y := by
    simpa using (periodic_height S.knot).int_mul k y
  have hc : ∀ a b, ContinuousOn (height S.knot) (Icc a b) := fun a b =>
    (contDiff_height S.knot).continuous.continuousOn
  have hend : x = y + k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, hc', hd⟩ := exists_deriv_eq_zero hlt (hc _ _) (he.symm.trans hper.symm)
      exact W.deriv_height_ne_zero
        (Ioo_subset_Icc_self (hk c (mem_uIcc_of_le hc'.1.le hc'.2.le))) hd
    · obtain ⟨c, hc', hd⟩ := exists_deriv_eq_zero hlt (hc _ _) (hper.trans he)
      exact W.deriv_height_ne_zero
        (Ioo_subset_Icc_self (hk c (mem_uIcc_of_ge hc'.1.le hc'.2.le))) hd
  rw [hend]
  simpa using ((periodic_sphereCurve S.knot).int_mul k y).symm

/-- A frontier point of the outside over the interval is at the height of the point of the core
below it, which is on the knot; near it the strand below stays the same. -/
theorem coreOf_mem_strand {e : SphereThree} (he : e ∈ frontier S.outside)
    (hh : (S.heights e).1 ∈ Ioo W.lo W.hi) :
    S.coreOf e ∈ S.knot.1.sphereImage ∧ (S.coreOf e).1 3 = (S.heights e).1 ∧
      ∃ O ∈ 𝓝 e, ∀ z ∈ O, S.coreOf z ∈ connectedComponentIn
        (S.knot.1.sphereImage ∩ {p | p.1 3 ∈ Ioo W.lo W.hi}) (S.coreOf e) := by
  obtain ⟨z, w, hw, rfl⟩ := SurgeryPair.mem_frontier_outside_iff.1 he
  rw [SurgeryPair.coreOf_tube]
  have hst : (S.tube (z, 0)).1 3 = (S.heights (S.tube (z, w))).1 :=
    (W.knot_interval.straight z w (by rw [hw]; norm_num)
      (Or.inl (Ioo_subset_Icc_self hh))).symm
  have hknot : ∀ u : Circle, S.tube (u, 0) ∈ S.knot.1.sphereImage := fun u => by
    rw [← S.coreCircle_tube]
    exact ⟨u, rfl⟩
  refine ⟨hknot z, hst, ?_⟩
  set A : Set Circle := {u | (S.tube (u, 0)).1 3 ∈ Ioo W.lo W.hi}
  have hcont : Continuous fun u : Circle => S.tube (u, 0) :=
    S.seifert.1.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hA : IsOpen A := isOpen_Ioo.preimage
    ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp hcont))
  have hzA : z ∈ A := by
    show (S.tube (z, 0)).1 3 ∈ Ioo W.lo W.hi
    rw [hst]
    exact hh
  set U := connectedComponentIn A z
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  refine ⟨S.tube '' (U ×ˢ univ), (S.seifert.1.isOpenEmbedding.isOpenMap _
    (hA.connectedComponentIn.prod isOpen_univ)).mem_nhds
      ⟨(z, w), ⟨mem_connectedComponentIn hzA, trivial⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩
  rw [SurgeryPair.coreOf_tube]
  refine (isPreconnected_connectedComponentIn.image _ hcont.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hzA)) ?_
      (mem_image_of_mem _ hu)
  rintro _ ⟨u', hu', rfl⟩
  exact ⟨hknot u', connectedComponentIn_subset A z hu'⟩

end Canon.GordonLuecke.LevelWindow

end
