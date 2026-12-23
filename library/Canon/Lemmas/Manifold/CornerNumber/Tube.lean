/-
The tube of a four-manifold with corners and the collar of the cobordism.
-/
import Canon.Lemmas.Manifold.CornerNumber.TubedCobordism
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# The tube and the collar

In a cobordism with a tube, a closed thinner tube is a closed set, and near the boundary of the
cobordism it is straight: the points of the tube which have a small coordinate in the collar are
those of its two ends.

## Main results

* `Manifold.TubedCobordism.isOpen_region`: the region left by a thinner tube is open.
* `Manifold.TubedCobordism.exists_tube_eq_collar`: near the boundary the tube is straight.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {a r : ℝ}

namespace TubedCobordism

variable (W : TubedCobordism o e r)

/-- The tube is continuous. -/
theorem continuousOn_tube (he : ContinuousOn e (ball 0 r)) (hr : r ≤ 1) :
    ContinuousOn W.tube (Icc 0 1 ×ˢ ball 0 r) := by
  obtain ⟨δ, hδ, h⟩ := W.tube_ends
  have hc : Continuous W.cobordism.collar :=
    W.cobordism.isLocalDiffeomorph_collar.contMDiff.continuous
  have h₀ : ContinuousOn W.infinity (ball 0 r) := fun w hw =>
    (W.isEndParametrisation.1 ⟨w, ball_subset_ball hr hw⟩).contMDiffAt.continuousAt
      |>.continuousWithinAt
  rintro ⟨t, w⟩ ⟨ht, hw⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · have hl : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        W.cobordism.collar (halfLineMk p.1, Sum.inl (W.infinity p.2))) (Icc 0 1 ×ˢ ball 0 r) :=
      hc.comp_continuousOn ((continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
        (continuous_inl.comp_continuousOn (h₀.comp continuousOn_snd fun p hp => hp.2)))
    refine (hl (0, w) ⟨ht, hw⟩).congr_of_eventuallyEq ?_ (h 0 ⟨le_rfl, hδ⟩ w hw).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage continuous_fst).mem_nhds
        (show ((0 : ℝ), w).1 < δ from hδ))] with p hp hp'
    exact (h p.1 ⟨hp.1.1, hp'⟩ p.2 hp.2).1
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · have hl : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        W.cobordism.collar (halfLineMk (1 - p.1), Sum.inr (e p.2))) (Icc 0 1 ×ˢ ball 0 r) :=
      hc.comp_continuousOn ((continuous_halfLineMk.comp (continuous_const.sub
        continuous_fst)).continuousOn.prodMk
        (continuous_inr.comp_continuousOn (he.comp continuousOn_snd fun p hp => hp.2)))
    have h' (p : ℝ × EuclideanSpace ℝ (Fin 3)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ ball 0 r)
        (hp' : 1 - p.1 < δ) :
        W.tube p = W.cobordism.collar (halfLineMk (1 - p.1), Sum.inr (e p.2)) := by
      have := (h (1 - p.1) ⟨sub_nonneg.2 hp.1.2, hp'⟩ p.2 hp.2).2
      rwa [sub_sub_cancel] at this
    refine (hl (1, w) ⟨ht, hw⟩).congr_of_eventuallyEq ?_ (h' _ ⟨ht, hw⟩ (by simpa using hδ))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage (continuous_const.sub continuous_fst)).mem_nhds
        (show 1 - ((1 : ℝ), w).1 < δ by simpa using hδ))] with p hp hp'
    exact h' p hp hp'
  · exact (W.isLocalDiffeomorphOn_tube ⟨(t, w), ⟨h0, h1⟩, hw⟩).contMDiffAt.continuousAt
      |>.continuousWithinAt

/-- The region left by a thinner closed tube is open. -/
theorem isOpen_region (he : ContinuousOn e (ball 0 r)) (hr : r ≤ 1) (ha : a < r) :
    IsOpen (W.region a) :=
  ((isCompact_Icc.prod (isCompact_closedBall 0 a)).image_of_continuousOn
    ((W.continuousOn_tube he hr).mono (prod_mono_right (closedBall_subset_ball ha)))).isClosed
      |>.isOpen_compl

/-- **Near the boundary the tube is straight**: a point of a thinner closed tube that has a small
coordinate in the collar belongs to one of the two ends. -/
theorem exists_tube_eq_collar (he : ContinuousOn e (ball 0 r)) (hr : r ≤ 1) (ha : a < r) :
    ∃ ε > 0, (∀ t ∈ Ico 0 ε, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        W.tube (t, w) = W.cobordism.collar (halfLineMk t, Sum.inl (W.infinity w)) ∧
          W.tube (1 - t, w) = W.cobordism.collar (halfLineMk t, Sum.inr (e w))) ∧
      ∀ p, p.1.1 0 < ε → ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) a,
        W.tube (t, w) = W.cobordism.collar p →
          t < ε ∧ p = (halfLineMk t, Sum.inl (W.infinity w)) ∨
          1 - t < ε ∧ p = (halfLineMk (1 - t), Sum.inr (e w)) := by
  obtain ⟨δ, hδ, h⟩ := W.tube_ends
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) a ⊆ ball 0 r := closedBall_subset_ball ha
  have := W.cobordism.compactSpace_boundary
  set K : Set W.cobordism.carrier :=
    W.tube '' (Icc (δ / 2) (1 - δ / 2) ×ˢ closedBall 0 a) with hK
  have hKc : IsClosed K :=
    ((isCompact_Icc.prod (isCompact_closedBall 0 a)).image_of_continuousOn
      ((W.continuousOn_tube he hr).mono
        (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) hsub))).isClosed
  -- the middle part of the tube does not meet the boundary
  have hO : IsOpen (W.cobordism.collar ⁻¹' Kᶜ) := hKc.isOpen_compl.preimage
    W.cobordism.isLocalDiffeomorph_collar.contMDiff.continuous
  have hin : ∀ p ∈ ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ
      (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ M)),
      p ∈ W.cobordism.collar ⁻¹' Kᶜ := by
    rintro ⟨_, q⟩ ⟨rfl, -⟩ ⟨⟨t, w⟩, ⟨ht, hw⟩, he'⟩
    have h1 := (W.isLocalDiffeomorphOn_tube ⟨(t, w), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hsub hw⟩).isInteriorPoint_iff (by simp)
    have h2 : ((𝓡∂ 1).prod (𝓡 3)).IsInteriorPoint (W.tube (t, w)) :=
      h1.1 BoundarylessManifold.isInteriorPoint
    have h3 : W.tube (t, w) ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary W.cobordism.carrier := by
      rw [W.cobordism.boundary_eq, he']
      exact ⟨_, (halfLineCoord_mk 0).trans (max_self 0), rfl⟩
    exact (ModelWithCorners.disjoint_interior_boundary).le_bot ⟨h2, h3⟩
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hin
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (h0 rfl)
  refine ⟨min ε (δ / 2), lt_min hε (by linarith), fun t ht w hw =>
    h t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).trans (by linarith)⟩ w hw, ?_⟩
  intro p hp t ht w hw hpt
  have hp' : W.cobordism.collar p ∉ K :=
    huv ⟨hεu p.1 (hp.trans_le (min_le_left _ _)), hv (mem_univ _)⟩
  have key : t < δ / 2 ∨ 1 - δ / 2 < t := by
    by_contra! hcon
    exact hp' ⟨(t, w), ⟨hcon, hw⟩, hpt⟩
  have hcoord (s : ℝ) (hs : 0 ≤ s) (q) (hq : p = (halfLineMk s, q)) :
      s < min ε (δ / 2) := by
    have h1 : (halfLineMk s).1 0 = s := (halfLineCoord_mk s).trans (max_eq_left hs)
    rw [hq] at hp
    exact h1 ▸ hp
  rcases key with h' | h'
  · have h1 := W.cobordism.injective_collar
      (hpt.symm.trans (h t ⟨ht.1, by linarith⟩ w (hsub hw)).1)
    exact Or.inl ⟨hcoord t ht.1 _ h1, h1⟩
  · have h2 := (h (1 - t) ⟨by linarith [ht.2], by linarith⟩ w (hsub hw)).2
    rw [sub_sub_cancel] at h2
    have h1 := W.cobordism.injective_collar (hpt.symm.trans h2)
    exact Or.inr ⟨hcoord (1 - t) (by linarith [ht.2]) _ h1, h1⟩

/-- The points of the sphere off a closed ball around the point at infinity form an open ball. -/
theorem exists_space_eq (ha : 0 < a) (ha1 : a < 1)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : ∀ w, ‖w‖ ≤ a → q ≠ W.infinity w) : ∃ x, ‖x‖ < 1 / a ∧ W.space x = q := by
  obtain ⟨x, rfl⟩ : q ∈ range W.space := by
    rw [W.range_space]
    exact hq 0 (by simpa using ha.le)
  refine ⟨x, lt_of_not_ge fun hx => ?_, rfl⟩
  have hx0 : 0 < ‖x‖ := (one_div_pos.2 ha).trans_le hx
  have hn : ‖EuclideanGeometry.inversion 0 1 x‖ = 1 / ‖x‖ := by
    simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) x 1
  have hna : ‖EuclideanGeometry.inversion 0 1 x‖ ≤ a := by
    rw [hn]
    exact (one_div_le ha hx0).1 hx
  refine hq _ hna ?_
  rw [← W.space_inversion _ ?_ (hna.trans_lt ha1),
    EuclideanGeometry.inversion_inversion _ one_ne_zero]
  rw [← norm_pos_iff, hn]
  exact one_div_pos.2 hx0

/-- The points of an open ball of `ℝ³` do not lie in the closed ball around the point at
infinity. -/
theorem space_notMem (ha1 : a < 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1 / a) :
    W.space x ∉ W.infinity '' closedBall 0 a := by
  rintro ⟨w, hw, hwx⟩
  have hwa : ‖w‖ ≤ a := mem_closedBall_zero_iff.1 hw
  rcases eq_or_ne w 0 with rfl | h0
  · have h : W.space x ∈ ({W.infinity 0}ᶜ : Set _) := W.range_space ▸ mem_range_self x
    exact h hwx.symm
  · rw [← W.space_inversion w h0 (hwa.trans_lt ha1)] at hwx
    have hn : ‖EuclideanGeometry.inversion 0 1 w‖ = 1 / ‖w‖ := by
      simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) w 1
    rw [← W.injective_space hwx, hn] at hx
    exact absurd hx (not_lt.2 (one_div_le_one_div_of_le (norm_pos_iff.2 h0) hwa))

/-- The ends of the tube of radius `a` lie off the region that it leaves. -/
theorem collar_notMem_region {ε : ℝ} (hε : ε ≤ 1) (har : a < r)
    (h : ∀ t ∈ Ico 0 ε, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      W.tube (t, w) = W.cobordism.collar (halfLineMk t, Sum.inl (W.infinity w)) ∧
        W.tube (1 - t, w) = W.cobordism.collar (halfLineMk t, Sum.inr (e w)))
    {t : EuclideanHalfSpace 1} (ht : t.1 0 < ε) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ a) :
    W.cobordism.collar (t, Sum.inl (W.infinity w)) ∉ W.region a ∧
      W.cobordism.collar (t, Sum.inr (e w)) ∉ W.region a := by
  have h0 : 0 ≤ t.1 0 := t.2
  obtain ⟨h1, h2⟩ := h (t.1 0) ⟨h0, ht⟩ w (mem_ball_zero_iff.2 (hw.trans_lt har))
  rw [show halfLineMk (t.1 0) = t from halfLineMk_coord t] at h1 h2
  exact ⟨not_not_intro
      ⟨(t.1 0, w), ⟨⟨h0, (ht.trans_le hε).le⟩, mem_closedBall_zero_iff.2 hw⟩, h1⟩,
    not_not_intro ⟨(1 - t.1 0, w), ⟨⟨sub_nonneg.2 (ht.trans_le hε).le, sub_le_self 1 h0⟩,
      mem_closedBall_zero_iff.2 hw⟩, h2⟩⟩

end TubedCobordism

end Manifold

end
