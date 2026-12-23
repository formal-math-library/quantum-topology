/-
The regions of a planar diagram at the boundary circles of its discs.
-/
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The regions at the discs of a planar diagram

An interval of the boundary circle of a disc between its marked points lies next to exactly one
region of the diagram.

## Main results

* `PlanarAlgebra.PlanarDiagram.notMem_support`: the strings meet a boundary circle in marked points.
* `PlanarAlgebra.PlanarDiagram.exists_region_nhds`: the region near a point of a boundary circle.
* `PlanarAlgebra.PlanarDiagram.exists_region`: the region next to an interval of a boundary circle.
* `PlanarAlgebra.PlanarDiagram.isPreconnected_circle`: the boundary circles are connected.
-/

open Set Metric Filter Topology

namespace PlanarAlgebra.PlanarDiagram

/-- A point of the unit circle has small neighbourhoods which meet the open unit disc, and the
outside of the closed unit disc, in connected sets. -/
theorem exists_isPreconnected_inter {q : ℂ} (hq : ‖q‖ = 1) {V : Set ℂ} (hV : V ∈ 𝓝 q) :
    (∃ W ∈ 𝓝 q, W ⊆ V ∧ IsPreconnected (W ∩ ball 0 1)) ∧
      ∃ W ∈ 𝓝 q, W ⊆ V ∧ IsPreconnected (W ∩ (closedBall 0 1)ᶜ) := by
  constructor
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨ball q ε, ball_mem_nhds _ hε, h,
      ((convex_ball q ε).inter (convex_ball 0 1)).isPreconnected⟩
  · have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
    have hq0' : q⁻¹ ≠ 0 := inv_ne_zero hq0
    have hV' : (fun z : ℂ => z⁻¹) ⁻¹' V ∈ 𝓝 q⁻¹ := by
      refine (continuousAt_inv₀ hq0').preimage_mem_nhds ?_
      rwa [inv_inv]
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (inter_mem hV' (isOpen_ne.mem_nhds hq0'))
    refine ⟨(fun z : ℂ => z⁻¹) ⁻¹' ball q⁻¹ ε,
      (continuousAt_inv₀ hq0).preimage_mem_nhds (ball_mem_nhds _ hε), fun z hz => ?_, ?_⟩
    · have := (h hz).1
      rwa [mem_preimage, inv_inv] at this
    · have e : (fun z : ℂ => z⁻¹) ⁻¹' ball q⁻¹ ε ∩ (closedBall 0 1)ᶜ =
          (fun z : ℂ => z⁻¹) '' (ball q⁻¹ ε ∩ ball 0 1) := by
        ext z
        rw [Set.image_inv_eq_inv, Set.mem_inv]
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le,
          mem_ball_zero_iff]
        refine and_congr_right fun hz => ?_
        have hz0 : z ≠ 0 := fun h0 => (h hz).2 (by simp [h0])
        rw [norm_inv, inv_lt_one₀ (norm_pos_iff.2 hz0)]
      rw [e]
      exact ((convex_ball q⁻¹ ε).inter (convex_ball 0 1)).isPreconnected.image _
        fun z hz => (continuousAt_inv₀ (h hz.1).2).continuousWithinAt

variable (D : PlanarDiagram)

/-- The strings of a diagram meet the boundary circle of a disc in its marked points only. -/
theorem notMem_support {i : Fin (D.n + 1)} {p : ℂ} (hp : p ∈ D.chart i '' sphere 0 1)
    (hm : p ∉ D.marks i) : p ∉ D.curves.support := by
  have hcirc : ∀ k : Fin (D.n + 1), D.chart k '' sphere 0 1 ⊆ D.chart k '' closedBall 0 1 :=
    fun k => image_mono sphere_subset_closedBall
  have hzero : D.chart 0 '' sphere 0 1 = sphere 0 1 := by rw [D.chart_zero]; exact image_id _
  intro hs
  by_cases he : p ∈ range D.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨k, hk⟩ := D.ends.mapsTo (mem_univ x)
    have hk' := D.marks_sub k hk
    refine hm ?_
    suffices h : k = i from h ▸ hk
    by_contra hne
    induction k using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero => exact hne rfl
      | succ i =>
        rw [hzero] at hk'
        exact sphere_disjoint_ball.le_bot ⟨hk', D.inside i (hcirc _ hp)⟩
    | succ k =>
      induction i using Fin.cases with
      | zero =>
        rw [hzero] at hp
        exact sphere_disjoint_ball.le_bot ⟨hp, D.inside k (hcirc _ hk')⟩
      | succ i =>
        exact disjoint_left.1 (D.disjoint fun h => hne (congrArg Fin.succ h)) (hcirc _ hk')
          (hcirc _ hp)
  · obtain ⟨hb, hd⟩ := D.interior ⟨hs, he⟩
    induction i using Fin.cases with
    | zero =>
      rw [hzero] at hp
      exact sphere_disjoint_ball.le_bot ⟨hp, hb⟩
    | succ i => exact hd (mem_iUnion.2 ⟨i, hcirc _ hp⟩)

/-- Near a point of the boundary circle of a disc which is not a marked point, there is exactly one
region. -/
theorem exists_region_nhds {i : Fin (D.n + 1)} {p : ℂ} (hp : p ∈ D.chart i '' sphere 0 1)
    (hm : p ∉ D.marks i) : p ∈ closure D.complement ∧ ∃ x ∈ D.complement,
      ∀ᶠ w in 𝓝 p, w ∈ D.complement → w ∈ connectedComponentIn D.complement x := by
  have hs : ∀ᶠ w in 𝓝 p, w ∉ D.curves.support :=
    (isCompact_iUnion fun s => isCompact_Icc.image (D.curves.smooth s).continuous
      ).isClosed.isOpen_compl.mem_nhds (notMem_support D hp hm)
  have hclosed : ∀ k, IsClosed (D.chart k '' closedBall 0 1) := fun k =>
    (D.chart k).isClosedMap _ isClosed_closedBall
  obtain ⟨q, hq, rfl⟩ := hp
  have hq1 : ‖q‖ = 1 := by simpa using hq
  obtain ⟨S, hS, hSq, hSW⟩ : ∃ S : Set ℂ,
      (∀ᶠ w in 𝓝 (D.chart i q), w ∈ D.complement ↔ (D.chart i).symm w ∈ S) ∧ q ∈ closure S ∧
        ∀ V ∈ 𝓝 q, ∃ W ∈ 𝓝 q, W ⊆ V ∧ IsPreconnected (W ∩ S) := by
    induction i using Fin.cases with
    | zero =>
      refine ⟨ball 0 1, ?_, ?_, fun V hV => (exists_isPreconnected_inter hq1 hV).1⟩
      · have h0 : ∀ w, (D.chart 0).symm w = w := fun w => by rw [D.chart_zero]; rfl
        have hd : ∀ᶠ w in 𝓝 (D.chart 0 q), ∀ k : Fin D.n, w ∉ D.disc k.succ := by
          refine eventually_all.2 fun k => (hclosed k.succ).isOpen_compl.mem_nhds fun h => ?_
          have h1 := D.inside k h
          rw [D.chart_zero] at h1
          exact sphere_disjoint_ball.le_bot ⟨hq, h1⟩
        filter_upwards [hs, hd] with w h1 h2
        simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion, h0]
        tauto
      · rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hq
    | succ i =>
      refine ⟨(closedBall 0 1)ᶜ, ?_, ?_, fun V hV => (exists_isPreconnected_inter hq1 hV).2⟩
      · have hp' : D.chart i.succ q ∈ D.chart i.succ '' closedBall 0 1 :=
          mem_image_of_mem _ (sphere_subset_closedBall hq)
        have hd : ∀ᶠ w in 𝓝 (D.chart i.succ q), ∀ k : Fin D.n, k ≠ i → w ∉ D.disc k.succ := by
          refine eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk =>
            (hclosed k.succ).isOpen_compl.mem_nhds fun h => ?_
          exact disjoint_left.1 (D.disjoint hk) h hp'
        filter_upwards [hs, hd, isOpen_ball.mem_nhds (D.inside i hp')] with w h1 h2 h3
        have h4 : w ∈ D.disc i.succ ↔ (D.chart i.succ).symm w ∈ closedBall 0 1 := by
          rw [PlanarDiagram.disc, Homeomorph.image_eq_preimage_symm, mem_preimage]
        simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion, mem_compl_iff]
        rw [← h4]
        constructor
        · rintro ⟨-, h5⟩ h6
          exact h5 (Or.inr ⟨i, h6⟩)
        · rintro h5
          refine ⟨h3, ?_⟩
          rintro (h6 | ⟨k, h6⟩)
          · exact h1 h6
          · by_cases hk : k = i
            · exact h5 (hk ▸ h6)
            · exact h2 k hk h6
      · rw [closure_compl, interior_closedBall _ one_ne_zero]
        exact fun h => sphere_disjoint_ball.le_bot ⟨hq, h⟩
  have hcl : D.chart i q ∈ closure D.complement := by
    rw [mem_closure_iff_frequently] at hSq ⊢
    have h1 : ∃ᶠ w in 𝓝 (D.chart i q), (D.chart i).symm w ∈ S := by
      rw [← (D.chart i).map_nhds_eq, frequently_map]
      simpa using hSq
    exact (h1.and_eventually hS).mono fun w hw => hw.2.2 hw.1
  obtain ⟨W, hW, hWV, hpre⟩ := hSW _ ((D.chart i).continuous.continuousAt.preimage_mem_nhds hS)
  have hpW : D.chart i '' W ∈ 𝓝 (D.chart i q) := (D.chart i).isOpenMap.image_mem_nhds hW
  have e : D.chart i '' W ∩ D.complement = D.chart i '' (W ∩ S) := by
    ext w
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      have h1 := (hWV hz).1 hw
      rw [Homeomorph.symm_apply_apply] at h1
      exact ⟨z, ⟨hz, h1⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hWV hz).2 (by rwa [Homeomorph.symm_apply_apply])⟩
  obtain ⟨x, hxW, hx⟩ := mem_closure_iff_nhds.1 hcl _ hpW
  refine ⟨hcl, x, hx, ?_⟩
  filter_upwards [hpW] with w hw hwc
  exact (e ▸ hpre.image _ (D.chart i).continuous.continuousOn :
    IsPreconnected (D.chart i '' W ∩ D.complement)).subset_connectedComponentIn ⟨hxW, hx⟩
      inter_subset_right ⟨hw, hwc⟩

/-- An interval on the boundary circle of a disc between its marked points lies in the closure of
exactly one region. -/
theorem exists_region {i : Fin (D.n + 1)} {A : Set ℂ}
    (hA : A ⊆ D.chart i '' sphere 0 1 \ ↑(D.marks i)) (hc : IsConnected A) : ∃ x ∈ D.complement,
      A ⊆ closure (connectedComponentIn D.complement x) ∧
        ∀ p ∈ A, ∀ᶠ w in 𝓝 p, w ∈ D.complement → w ∈ connectedComponentIn D.complement x := by
  have h := fun p (hp : p ∈ A) => exists_region_nhds D (hA hp).1 (hA hp).2
  obtain ⟨p₀, hp₀⟩ := hc.nonempty
  obtain ⟨-, x, hx, hx'⟩ := h p₀ hp₀
  have hA' : A ⊆ {p | ∀ᶠ w in 𝓝 p, w ∈ D.complement → w ∈ connectedComponentIn D.complement x} := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hc.isPreconnected _
      {p | ∀ᶠ w in 𝓝 p, w ∈ D.complement → w ∉ connectedComponentIn D.complement x}
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds (fun p hp => ?_) ?_
      ).resolve_right fun h1 => ?_
    · obtain ⟨-, y, hy, hy'⟩ := h p hp
      by_cases hxy : y ∈ connectedComponentIn D.complement x
      · left
        rw [connectedComponentIn_eq hxy]
        exact hy'
      · right
        filter_upwards [hy'] with w hw hwc hwx
        exact hxy (connectedComponentIn_eq hwx ▸ connectedComponentIn_eq (hw hwc) ▸
          mem_connectedComponentIn hy)
    · refine eq_empty_of_forall_notMem fun p ⟨hp, h1, h2⟩ => ?_
      obtain ⟨w, hw, h3, h4⟩ :=
        ((mem_closure_iff_frequently.1 (h p hp).1).and_eventually (h1.and h2)).exists
      exact h4 hw (h3 hw)
    · obtain ⟨w, hw, h3, h4⟩ :=
        ((mem_closure_iff_frequently.1 (h p₀ hp₀).1).and_eventually (hx'.and (h1 hp₀))).exists
      exact h4 hw (h3 hw)
  refine ⟨x, hx, fun p hp => ?_, hA'⟩
  have h1 := (h p hp).1
  rw [mem_closure_iff_frequently] at h1 ⊢
  exact (h1.and_eventually (hA' hp)).mono fun w hw => hw.2 hw.1

/-- The boundary circle of a disc is connected. -/
theorem isPreconnected_circle (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    IsPreconnected (D.chart i '' sphere 0 1) :=
  (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
    (D.chart i).continuous.continuousOn

end PlanarAlgebra.PlanarDiagram
