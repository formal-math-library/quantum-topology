import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# Sides with connected outside

In a simply connected manifold each component of a compact side with connected outside has
connected edge, and a cut along a meridian disc keeps the outside connected.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_zero_mem_component`
* `Canon.Chartwise.IsCompactSide.isConnected_edge_component`
* `Canon.Chartwise.IsHandleCut.isPreconnected_neg`
* `Canon.Chartwise.IsCompactSide.isPreconnected_neg_of_nonpos`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ}

/-- The edge lies in the closure of the outside. -/
theorem IsCompactSide.zero_mem_closure_neg (hh : IsCompactSide h) {z : N} (hz : h z = 0) :
    z ∈ closure {x | h x < 0} := by
  have : z ∉ interior {x | 0 ≤ h x} := fun hi => (show 0 < h z from hh.interior_eq.le hi).ne' hz
  rw [← mem_compl_iff, ← closure_compl] at this
  exact closure_mono (fun x hx => show h x < 0 from not_le.1 hx) this

/-- A component of a compact side without a point of the edge is open and closed in the manifold. -/
theorem IsCompactSide.isClopen_component [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsCompactSide h) {x : N} (hx : 0 ≤ h x)
    (hno : ∀ z ∈ connectedComponentIn {y | 0 ≤ h y} x, h z ≠ 0) :
    IsClopen (connectedComponentIn {y | 0 ≤ h y} x) := by
  have := hh.locallyPathConnectedSpace
  set X := {y | 0 ≤ h y}
  set C := connectedComponentIn X x
  refine ⟨closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hh.isCompact.isClosed)), ?_⟩
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have hOX : O ∩ X = C := by
    rw [show C = connectedComponentIn X x from rfl,
      connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc, Subtype.image_preimage_coe,
      inter_comm]
  convert hO.inter hh.isOpen_pos using 1
  exact Subset.antisymm (fun y hy => ⟨(hOX.ge hy).1,
    lt_of_le_of_ne (show y ∈ X from (hOX.ge hy).2) (hno y hy).symm⟩)
    fun y hy => hOX.le ⟨hy.1, show 0 ≤ h y from le_of_lt hy.2⟩

variable [PreconnectedSpace N]

/-- Every component of a proper compact side in a connected manifold meets its edge. -/
theorem IsCompactSide.exists_zero_mem_component [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsCompactSide h)
    (hne : {x | 0 ≤ h x} ≠ univ) {x : N} (hx : 0 ≤ h x) :
    ∃ z ∈ connectedComponentIn {y | 0 ≤ h y} x, h z = 0 := by
  by_contra! hno
  exact hne (univ_subset_iff.1 (((hh.isClopen_component hx hno).eq_univ
    ⟨x, mem_connectedComponentIn hx⟩).ge.trans (connectedComponentIn_subset _ _)))

/-- In a simply connected manifold a component of a proper compact side with connected outside
has connected edge. -/
theorem IsCompactSide.isConnected_edge_component [SimplyConnectedSpace N]
    [LocallyPathConnectedSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] [NormalSpace N]
    (hh : IsCompactSide h)
    [LocallyPathConnectedSpace {x | 0 ≤ h x}] (hne : {x | 0 ≤ h x} ≠ univ)
    (hout : IsPreconnected {x | h x < 0}) {x : N} (hx : 0 ≤ h x) :
    IsConnected (connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0}) := by
  set X := {y | 0 ≤ h y}
  set P := connectedComponentIn X x with hPdef
  have hPX : P ⊆ X := connectedComponentIn_subset _ _
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have hOP : O ∩ X = P := by
    rw [hPdef, connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc,
      Subtype.image_preimage_coe, inter_comm]
  have hPc : IsClosed P := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal hPX (isClosed_le continuous_const hh.contMDiff.continuous)))
  obtain ⟨b, hb⟩ : ∃ b, h b < 0 := by
    by_contra! hall
    exact hne (eq_univ_of_forall hall)
  have hcompl : IsPreconnected Pᶜ := by
    refine isPreconnected_of_forall b fun y hy => ?_
    have hsub : {z | h z < 0} ⊆ Pᶜ := fun z (hz : h z < 0) hzP => hz.not_ge (hPX hzP)
    by_cases hy0 : h y < 0
    · exact ⟨_, hsub, hb, hy0, hout⟩
    push Not at hy0
    obtain ⟨z, hz, hz0⟩ := hh.exists_zero_mem_component hne hy0
    refine ⟨insert z {w | h w < 0} ∪ connectedComponentIn X y, ?_, .inl (.inr hb),
      .inr (mem_connectedComponentIn hy0), IsPreconnected.union z (mem_insert _ _) hz
        (hout.subset_closure (subset_insert _ _)
          (insert_subset (hh.zero_mem_closure_neg hz0) subset_closure))
        isPreconnected_connectedComponentIn⟩
    have hdisj : connectedComponentIn X y ⊆ Pᶜ := fun w hw hwP => hy (by
      rw [hPdef, connectedComponentIn_eq hwP, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hy0)
    exact union_subset (insert_subset (hdisj hz) hsub) hdisj
  have hint : P ∩ closure Pᶜ = P ∩ {y | h y = 0} := by
    ext y
    refine and_congr_right fun hy => ⟨fun hyc => ?_, fun hy0 => ?_⟩
    · refine ((show 0 ≤ h y from hPX hy).eq_of_not_lt fun hlt => ?_).symm
      obtain ⟨w, hw, hwP⟩ := mem_closure_iff.1 hyc _ (hO.inter hh.isOpen_pos)
        ⟨(hOP.ge hy).1, hlt⟩
      exact hwP (hOP.le ⟨hw.1, le_of_lt (show 0 < h w from hw.2)⟩)
    · exact closure_mono (fun w (hw : h w < 0) hwP => hw.not_ge (hPX hwP))
        (hh.zero_mem_closure_neg hy0)
  refine ⟨?_, hint ▸ isPreconnected_inter_of_isClosed_of_union_eq_univ hPc isClosed_closure
    isPreconnected_connectedComponentIn hcompl.closure (eq_univ_of_forall fun y =>
      (em (y ∈ P)).imp_right fun hy => subset_closure hy)⟩
  obtain ⟨z, hz, hz0⟩ := hh.exists_zero_mem_component hne hx
  exact ⟨z, hz, hz0⟩

omit [PreconnectedSpace N] in
/-- A cut along a meridian disc keeps the outside connected. -/
theorem IsHandleCut.isPreconnected_neg {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}
    (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) {b : N} (hb : h b < 0)
    (hout : IsPreconnected {x | h x < 0}) : IsPreconnected {x | h₁ x < 0} := by
  have hsub : {x | h x < 0} ⊆ {x | h₁ x < 0} := fun x hx =>
    not_le.1 fun hle => (not_le.2 (show h x < 0 from hx)) (hc.nonneg_of_nonneg he hle)
  refine isPreconnected_of_forall b fun x (hx : h₁ x < 0) => ?_
  by_cases hx0 : h x < 0
  · exact ⟨_, hsub, hb, hx0, hout⟩
  push Not at hx0
  obtain ⟨⟨w, s⟩, hp, rfl⟩ : x ∈ e '' slab τ := by
    by_contra hxs
    rcases hx0.lt_or_eq with hlt | heq
    · exact hx.not_gt ((hc.pos_iff x hxs).2 hlt)
    · exact hx.ne ((hc.eq_zero_iff x hxs).2 heq.symm)
  have hτ := hc.pos
  have hw : ‖w‖ ≤ 1 + τ := mem_closedBall_zero_iff.1 hp.1
  obtain ⟨u, hu, hwu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ w = ‖w‖ • u := by
    rcases eq_or_ne w 0 with rfl | hne
    · exact ⟨1, norm_one, by simp⟩
    · exact ⟨‖w‖⁻¹ • w, by simp [hne], by simp [hne]⟩
  -- outwards along the radius
  have hmem : ∀ r ∈ Icc ‖w‖ (1 + τ), ((r • u, s) : ℂ × ℝ) ∈ slab τ := fun r hr =>
    ⟨by rw [mem_closedBall_zero_iff, norm_smul_of_nonneg ((norm_nonneg w).trans hr.1), hu,
      mul_one]; exact hr.2, hp.2⟩
  have hneg : ∀ r ∈ Icc ‖w‖ (1 + τ), h₁ (e (r • u, s)) < 0 := fun r hr => by
    have hsrc := hc.slab_subset (hmem r hr)
    have hmod : handleModel τ (w, s) < 0 := by
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hlt | heq
      · exact hx.not_gt ((hc.pos_iff_chart _ (hc.slab_subset hp)).2 hlt)
      · exact hx.ne ((hc.eq_zero_iff_chart _ (hc.slab_subset hp)).2 heq.symm)
    have hmod' : handleModel τ (r • u, s) < 0 := by
      have hr0 := (norm_nonneg w).trans hr.1
      simp only [handleModel, norm_smul_of_nonneg hr0, hu, mul_one] at hmod ⊢
      linarith [pow_le_pow_left₀ (norm_nonneg w) hr.1 2]
    refine lt_of_not_ge fun hle => ?_
    rcases (show 0 ≤ h₁ (e (r • u, s)) from hle).lt_or_eq with hlt | heq
    · exact hmod'.not_gt ((hc.pos_iff_chart _ hsrc).1 hlt)
    · exact hmod'.ne ((hc.eq_zero_iff_chart _ hsrc).1 heq.symm)
  have hend : h (e (((1 + τ) • u : ℂ), s)) < 0 := by
    have hsrc := hc.slab_subset (hmem _ (right_mem_Icc.2 hw))
    have hn : ‖((1 + τ) • u : ℂ)‖ = 1 + τ := by
      rw [norm_smul_of_nonneg (by linarith), hu, mul_one]
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun heq => ?_
    · linarith [hn ▸ (he.pos_iff _ hsrc).1 hlt]
    · linarith [hn ▸ (he.eq_zero_iff _ hsrc).1 heq]
  refine ⟨{y | h y < 0} ∪ (fun r : ℝ => e (r • u, s)) '' Icc ‖w‖ (1 + τ),
    union_subset hsub (image_subset_iff.2 hneg), .inl hb,
    .inr ⟨‖w‖, left_mem_Icc.2 hw, by simp only [← hwu]⟩, ?_⟩
  refine IsPreconnected.union (e (((1 + τ) • u : ℂ), s)) hend
    ⟨1 + τ, right_mem_Icc.2 hw, rfl⟩ hout (isPreconnected_Icc.image _ ?_)
  exact e.continuousOn.comp (by fun_prop) fun r hr => hc.slab_subset (hmem r hr)

omit [PreconnectedSpace N] in
/-- The open outside is connected when the closed outside is: a collar of the edge pushes the
closed outside into the open one. -/
theorem IsCompactSide.isPreconnected_neg_of_nonpos [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsCompactSide h) (hout : IsPreconnected {x | h x ≤ 0}) :
    IsPreconnected {x | h x < 0} := by
  rcases {x | h x < 0}.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · rw [h0]
    exact isPreconnected_empty
  have hcont := hh.contMDiff.continuous
  have hE : IsCompact {x | h x = 0} :=
    hh.isCompact.of_isClosed_subset (isClosed_eq hcont continuous_const) fun x hx => ge_of_eq hx
  obtain ⟨F, X, δ, Ω, hF, hEΩ, -, hδ⟩ := exists_isFlowCollar (H := h) isOpen_univ
    hh.contMDiff.contMDiffOn hE (subset_univ _) (fun x hx => hh.regular x hx) fun x hx => hx
  have hline : ∀ x, Continuous fun s => F s x := fun x =>
    hF.continuous_flow.comp (continuous_id.prodMk continuous_const)
  -- backwards in time the flow keeps to the outside
  have hneg : ∀ x, h x ≤ 0 → ∀ s ∈ Ico (-(δ / 2)) 0, h (F s x) < 0 := fun x hx s hs => by
    by_cases hzero : ∃ r ∈ Icc s 0, h (F r x) = 0
    · obtain ⟨r, hr, hr0⟩ := hzero
      obtain ⟨h1, h2⟩ := hF.move _ (hEΩ hr0) (-r)
        (by rw [hr0, zero_add, abs_neg, abs_lt]; constructor <;> linarith [hr.1, hr.2, hs.1])
      rw [← hF.add, neg_add_cancel, hF.zero, hr0, zero_add] at h2
      have hr' : r = 0 := by linarith [hr.2]
      subst hr'
      rw [hF.zero] at hr0
      rw [(hF.move x (hEΩ hr0) s
        (by rw [hr0, zero_add, abs_lt]; constructor <;> linarith [hs.1, hs.2])).2, hr0, zero_add]
      exact hs.2
    push Not at hzero
    by_contra! hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.2.le
      (hcont.comp (hline x)).continuousOn ⟨by simpa [hF.zero] using hx, hle⟩
    exact hzero r hr hr0
  refine isPreconnected_of_forall (F (-(δ / 2)) b) fun y (hy : h y < 0) => ?_
  have hη : -(δ / 2) ∈ Ico (-(δ / 2)) 0 := ⟨le_rfl, neg_neg_iff_pos.2 (half_pos hδ)⟩
  refine ⟨F (-(δ / 2)) '' {x | h x ≤ 0} ∪ (fun s => F s y) '' Icc (-(δ / 2)) 0, ?_,
    .inl ⟨b, (show h b < 0 from hb).le, rfl⟩, .inr ⟨0, ⟨hη.2.le, le_rfl⟩, hF.zero y⟩,
    IsPreconnected.union _ ⟨y, hy.le, rfl⟩ ⟨-(δ / 2), ⟨le_rfl, hη.2.le⟩, rfl⟩
      (hout.image _ (hF.continuous_flow.comp
        (continuous_const.prodMk continuous_id)).continuousOn)
      (isPreconnected_Icc.image _ (hline y).continuousOn)⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact hneg x hx _ hη
  · rcases hs.2.lt_or_eq with hlt | rfl
    · exact hneg y hy.le s ⟨hs.1, hlt⟩
    · simpa [hF.zero] using hy

end Canon.Chartwise

end
