/-
The vertex move on the surface at a marked point of the boundary.
-/
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph
import Canon.Lemmas.MarkedSurface.Moves.VertexHalfPlanar
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedHalfPlanar

/-!
# The vertex move at a marked point of the boundary

Let a subset `L` of a Hausdorff space be a star with arms in the open upper half-plane in a
half-planar chart whose image contains the closed half disc of radius `3`.  Every homeomorphism
`σ` of the space that fixes the centre `v` of the chart and is close enough to the identity is
matched near `v` by a homeomorphism `G` of the space supported in the half disc of radius `2` of
the chart: `G` fixes `v`, maps each arm of radius `2` onto an arc inside a prescribed open
neighbourhood of the arm which begins with the image under `σ` of the arm of radius `1 / 2`,
and the image of `L` under `G` meets the image under `σ` of the half disc of radius `1 / 2`
only in the image of `L` under `σ`.

The plane topology is the half planar vertex lemma
`MarkedSurface.exists_homeomorph_halfStar_of_dist_lt`, applied to the picture of `σ` in the
chart; `σ` maps the boundary points of the chart to boundary points by
`MarkedSurface.im_pos_of_charts`, and the homeomorphism of the plane which the lemma gives,
which preserves the closed upper half-plane, is carried to the space by the chart.

## Main results

* `MarkedSurface.im_eq_zero_of_homeomorph`: a homeomorphism of the space maps boundary points
  of a half-planar chart to boundary points.
* `MarkedSurface.exists_nhdsSet_forall_homeomorph_of_halfPlanar`: the vertex move.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Tools -/

/-- The closed half disc of radius `r` is a compact subset of the closed upper half-plane. -/
theorem isCompact_setOf_norm_le_halfPlane (r : ℝ) : IsCompact {z : halfPlane | ‖(z : ℂ)‖ ≤ r} := by
  have hcl : IsClosed (halfPlane : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
  have h := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (0 : ℂ) r)
  have he : {z : halfPlane | ‖(z : ℂ)‖ ≤ r} = Subtype.val ⁻¹' closedBall (0 : ℂ) r := by
    ext z
    rw [mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq]
  rw [he]
  exact h

/-- **A homeomorphism preserves the boundary.**  A homeomorphism of the space maps a point which
a half-planar chart sends to the bounding line of the half-plane to a point of the same kind, if
the image lies in the source of the chart. -/
theorem im_eq_zero_of_homeomorph (e : OpenPartialHomeomorph S halfPlane) (σ : S ≃ₜ S) {y : S}
    (hy : y ∈ e.source) (hσy : σ y ∈ e.source) (h : (e y : ℂ).im = 0) :
    (e (σ y) : ℂ).im = 0 := by
  by_contra hne
  have h1 : 0 < (e (σ y) : ℂ).im := lt_of_le_of_ne (e (σ y)).2 (Ne.symm hne)
  have h2 := im_pos_of_charts e (σ.toOpenPartialHomeomorph.trans e) hy ⟨mem_univ _, hσy⟩ h1
  exact h2.ne' h

/-! ### The vertex move -/

/-- **The vertex move at a marked point of the boundary.**  Let `e` be a half-planar chart of
the Hausdorff space `S` with source `Ω` and coordinate `c`, whose image contains the closed half
disc of radius `3`, and let `L` be in the chart the star with the unit directions `dirs` in the
open upper half-plane; let `O w` be an open set that contains the arm of radius `2` in the
direction `w`.  Then every homeomorphism `σ` of `S` which fixes the centre `v` and is close
enough to the identity is matched by a homeomorphism `G` of `S` supported in the half disc of
radius `2`: `G` fixes `v`, the image under `G` of the arm of radius `2` in the direction `w`
lies in `O w` and contains the image under `σ` of the arm of radius `1 / 2`, and the image of
`L` under `G` meets the image under `σ` of the half disc of radius `1 / 2` inside the image of
`L` under `σ`. -/
theorem exists_nhdsSet_forall_homeomorph_of_halfPlanar [T2Space S] {L Ω : Set S} {c : S → ℂ}
    {v : S} (e : OpenPartialHomeomorph S halfPlane) (hΩ : e.source = Ω)
    (hc : ∀ y ∈ Ω, (e y : ℂ) = c y) (hv : v ∈ Ω) (hcv : c v = 0)
    (he : {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)
    {dirs : Finset ℂ} (hd : ∀ w ∈ dirs, ‖w‖ = 1) (hpos : ∀ w ∈ dirs, 0 < w.im)
    (hL : L ∩ Ω = Ω ∩ c ⁻¹' star dirs)
    {O : ℂ → Set S} (hO : ∀ w ∈ dirs, IsOpen (O w))
    (hO' : ∀ w ∈ dirs, Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ O w) :
    ∃ V ∈ 𝓝ˢ (Set.diagonal S), ∀ σ : S ≃ₜ S, (∀ y, (y, σ y) ∈ V) → σ v = v →
      ∃ G : S ≃ₜ S, (∀ y, y ∉ Ω ∩ c ⁻¹' Metric.closedBall 0 2 → G y = y) ∧ G v = σ v ∧
        (∀ w ∈ dirs, σ '' (Ω ∩ c ⁻¹' segment ℝ 0 ((1 / 2 : ℝ) • w)) ⊆
            G '' (Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ∧
          G '' (Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ⊆ O w) ∧
        G '' (L ∩ (Ω ∩ c ⁻¹' Metric.closedBall 0 2)) ∩
          σ '' (Ω ∩ c ⁻¹' Metric.closedBall 0 (1 / 2)) ⊆ σ '' L := by
  classical
  subst hΩ
  -- the point of the chart over a point of the closed half disc of radius `3`
  have hpt : ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im →
      e.symm (halfPlaneFold z) ∈ e.source ∧ c (e.symm (halfPlaneFold z)) = z := by
    intro z hz hz'
    have h1 : halfPlaneFold z ∈ e.target := he (by
      show ‖(halfPlaneFold z : ℂ)‖ ≤ 3
      rwa [coe_halfPlaneFold hz'])
    refine ⟨e.map_target h1, ?_⟩
    rw [← hc _ (e.map_target h1), e.right_inv h1, coe_halfPlaneFold hz']
  have hfold : ∀ y ∈ e.source, e.symm (halfPlaneFold (c y)) = y := by
    intro y hy
    have h1 : halfPlaneFold (c y) = e y := by
      refine Subtype.ext ?_
      rw [← hc y hy, coe_halfPlaneFold (e y).2]
    rw [h1, e.left_inv hy]
  have him : ∀ y ∈ e.source, 0 ≤ (c y).im := fun y hy => by
    rw [← hc y hy]
    exact (e y).2
  -- two points of the chart with the same coordinate are equal
  have hinj : ∀ y ∈ e.source, ∀ y' ∈ e.source, c y = c y' → y = y' := by
    intro y hy y' hy' h
    rw [← hc y hy, ← hc y' hy'] at h
    exact e.injOn hy hy' (Subtype.ext h)
  -- the arms lie in the half discs
  have harm : ∀ w ∈ dirs, ∀ r : ℝ, 0 ≤ r → ∀ z ∈ segment ℝ 0 (r • w), ‖z‖ ≤ r ∧ 0 ≤ z.im := by
    intro w hw r hr z hz
    obtain ⟨s, hs0, hsr, rfl⟩ := (VertexArcs.mem_segment_zero_smul hr).1 hz
    refine ⟨?_, ?_⟩
    · rwa [norm_smul, hd w hw, mul_one, Real.norm_of_nonneg hs0]
    · rw [Complex.smul_im, smul_eq_mul]
      exact mul_nonneg hs0 (hpos w hw).le
  have hstar : ∀ z ∈ star dirs, 0 ≤ z.im := by
    rintro z ⟨u, hu, t, ht, rfl⟩
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg ht (hpos u hu).le
  -- the radius of the neighbourhoods of the arms
  have hδw : ∀ w ∈ dirs, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y ∈ e.source,
      c y ∈ thickening δ (segment ℝ 0 ((2 : ℝ) • w)) → y ∈ O w := by
    intro w hw
    obtain ⟨U', hU', hUU'⟩ := isOpen_induced_iff.1 (e.isOpen_inter_preimage_symm (hO w hw))
    have hK : IsCompact (segment ℝ (0 : ℂ) ((2 : ℝ) • w)) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hKU : segment ℝ (0 : ℂ) ((2 : ℝ) • w) ⊆ U' := by
      intro z hz
      obtain ⟨hz2, hz0⟩ := harm w hw 2 (by norm_num) z hz
      obtain ⟨h1, h2⟩ := hpt z (by linarith) hz0
      have h3 : halfPlaneFold z ∈ Subtype.val ⁻¹' U' := by
        rw [hUU']
        refine ⟨he ?_, hO' w hw ⟨h1, ?_⟩⟩
        · show ‖(halfPlaneFold z : ℂ)‖ ≤ 3
          rw [coe_halfPlaneFold hz0]
          linarith
        · show c (e.symm (halfPlaneFold z)) ∈ segment ℝ 0 ((2 : ℝ) • w)
          rwa [h2]
      have h4 : (halfPlaneFold z : ℂ) ∈ U' := h3
      rwa [coe_halfPlaneFold hz0] at h4
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU' hKU
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' y hy hcy
    have h1 : (e y : ℂ) ∈ U' := by
      rw [hc y hy]
      exact hsub (thickening_mono hδ'.2.le _ hcy)
    have h2 : e y ∈ Subtype.val ⁻¹' U' := h1
    rw [hUU'] at h2
    have h3 := h2.2
    rwa [mem_preimage, e.left_inv hy] at h3
  obtain ⟨δ, hδO, hδ⟩ := (((Filter.eventually_all_finset dirs).2 hδw).and
    self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨ε₀, hε₀, hF3⟩ := exists_homeomorph_halfStar_of_dist_lt hd hpos hδ0
  have hε : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  -- the half disc of radius `3` of the chart is closed
  have hD3 : IsClosed (e.source ∩ c ⁻¹' closedBall 0 3) := by
    have h1 : e.source ∩ c ⁻¹' closedBall 0 3 = e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} := by
      ext y
      constructor
      · rintro ⟨hy, hy3⟩
        refine ⟨e y, ?_, e.left_inv hy⟩
        show ‖(e y : ℂ)‖ ≤ 3
        rw [hc y hy]
        exact mem_closedBall_zero_iff.1 hy3
      · rintro ⟨z, hz, rfl⟩
        refine ⟨e.map_target (he hz), ?_⟩
        show c (e.symm z) ∈ closedBall 0 3
        rw [← hc _ (e.map_target (he hz)), e.right_inv (he hz)]
        exact mem_closedBall_zero_iff.2 hz
    rw [h1]
    exact ((isCompact_setOf_norm_le_halfPlane 3).image_of_continuousOn
      (e.continuousOn_symm.mono he)).isClosed
  refine ⟨{p : S × S | p.1 ∈ e.source ∩ c ⁻¹' closedBall 0 3 →
    p.2 ∈ e.source ∧ dist (c p.2) (c p.1) < min ε₀ 1}, ?_, fun σ hσ hσv => ?_⟩
  · -- the set is a neighbourhood of the diagonal
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨y, y'⟩ hyy'
    obtain rfl : y = y' := hyy'
    by_cases hy : y ∈ e.source
    · have h1 : ∀ᶠ p : S × S in 𝓝 (y, y), p.1 ∈ e.source :=
        continuousAt_fst.eventually (e.open_source.mem_nhds hy)
      have h2 : ∀ᶠ p : S × S in 𝓝 (y, y), p.2 ∈ e.source :=
        continuousAt_snd.eventually (e.open_source.mem_nhds hy)
      have hcont : ContinuousAt
          (fun p : S × S => dist ((e p.2 : halfPlane) : ℂ) ((e p.1 : halfPlane) : ℂ)) (y, y) :=
        Filter.Tendsto.dist
          (continuous_subtype_val.continuousAt.comp ((e.continuousAt hy).comp continuousAt_snd))
          (continuous_subtype_val.continuousAt.comp ((e.continuousAt hy).comp continuousAt_fst))
      have h3 : ∀ᶠ p : S × S in 𝓝 (y, y),
          dist ((e p.2 : halfPlane) : ℂ) ((e p.1 : halfPlane) : ℂ) < min ε₀ 1 :=
        hcont.eventually (Iio_mem_nhds (by simpa using hε))
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 _
      refine ⟨hp2, ?_⟩
      rw [← hc _ hp2, ← hc _ hp1]
      exact hp3
    · have h1 : ∀ᶠ p : S × S in 𝓝 (y, y), p.1 ∉ e.source ∩ c ⁻¹' closedBall 0 3 :=
        continuousAt_fst.eventually (hD3.isOpen_compl.mem_nhds fun h => hy h.1)
      filter_upwards [h1] with p hp hp'
      exact absurd hp' hp
  · -- the homeomorphism `σ` on the half disc of radius `3` of the chart
    have hσD : ∀ y ∈ e.source, ‖c y‖ ≤ 3 →
        σ y ∈ e.source ∧ dist (c (σ y)) (c y) < min ε₀ 1 :=
      fun y hy hy3 => hσ y ⟨hy, mem_closedBall_zero_iff.2 hy3⟩
    have hσz : ∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane,
        e.symm (halfPlaneFold z) ∈ e.source ∧ c (e.symm (halfPlaneFold z)) = z ∧
          σ (e.symm (halfPlaneFold z)) ∈ e.source ∧
          dist (c (σ (e.symm (halfPlaneFold z)))) z < min ε₀ 1 := by
      intro z hz
      obtain ⟨h1, h2⟩ := hpt z (mem_closedBall_zero_iff.1 hz.1) hz.2
      have h3 := hσD _ h1 (by rw [h2]; exact mem_closedBall_zero_iff.1 hz.1)
      rw [h2] at h3
      exact ⟨h1, h2, h3⟩
    -- the picture of `σ` in the chart
    set τ : ℂ → ℂ := fun z => if z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane then
      c (σ (e.symm (halfPlaneFold z))) else z
    have hτin : ∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane,
        τ z = c (σ (e.symm (halfPlaneFold z))) := fun z hz => if_pos hz
    have hτout : ∀ z, z ∉ closedBall (0 : ℂ) 3 ∩ halfPlane → τ z = z := fun z hz => if_neg hz
    have hτc : ∀ y ∈ e.source, ‖c y‖ ≤ 3 → τ (c y) = c (σ y) := by
      intro y hy hy3
      rw [hτin _ ⟨mem_closedBall_zero_iff.2 hy3, him y hy⟩, hfold y hy]
    have hτcont : ContinuousOn τ (closedBall 0 3 ∩ halfPlane) := by
      have h1 : ContinuousOn (fun z : ℂ => ((e (σ (e.symm (halfPlaneFold z))) : halfPlane) : ℂ))
          (closedBall 0 3 ∩ halfPlane) := by
        refine continuous_subtype_val.comp_continuousOn ?_
        refine e.continuousOn.comp (σ.continuous.comp_continuousOn
          (e.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn fun z hz => ?_))
          fun z hz => (hσz z hz).2.2.1
        refine he ?_
        show ‖(halfPlaneFold z : ℂ)‖ ≤ 3
        rw [coe_halfPlaneFold hz.2]
        exact mem_closedBall_zero_iff.1 hz.1
      refine h1.congr fun z hz => ?_
      rw [hτin z hz]
      exact (hc _ (hσz z hz).2.2.1).symm
    have hτinj : InjOn τ (closedBall 0 3 ∩ halfPlane) := by
      intro z hz z' hz' hzz'
      rw [hτin z hz, hτin z' hz'] at hzz'
      have h3 := σ.injective (hinj _ (hσz z hz).2.2.1 _ (hσz z' hz').2.2.1 hzz')
      rw [← (hσz z hz).2.1, ← (hσz z' hz').2.1, h3]
    have hτ0 : τ 0 = 0 := by
      have h1 := hτc v hv (by rw [hcv, norm_zero]; norm_num)
      rwa [hcv, hσv, hcv] at h1
    have hτprop : ∀ z ∈ closedBall (0 : ℂ) 3 ∩ halfPlane,
        dist (τ z) z < ε₀ ∧ 0 ≤ (τ z).im ∧ (z.im = 0 → (τ z).im = 0) := by
      intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hσz z hz
      rw [hτin z hz]
      refine ⟨lt_of_lt_of_le h4 (min_le_left _ _), him _ h3, fun hz0 => ?_⟩
      have h5 := im_eq_zero_of_homeomorph e σ h1 h3 (by rw [hc _ h1, h2]; exact hz0)
      rwa [hc _ h3] at h5
    obtain ⟨g, hg2, hg0, hgH, hgarm, hgstar⟩ := hF3 τ hτcont hτinj hτ0 hτprop
    -- the homeomorphism of the plane, on the half-plane and on the space
    obtain ⟨gh, hgh⟩ : ∃ gh : halfPlane ≃ₜ halfPlane, ∀ z : halfPlane, (gh z : ℂ) = g z :=
      ⟨(g.image halfPlane).trans (Homeomorph.setCongr hgH), fun z => rfl⟩
    have hC : ∀ z : halfPlane, ‖(z : ℂ)‖ ≤ 2 → z ∈ e.target := fun z hz =>
      he (le_trans hz (by norm_num))
    obtain ⟨G, hGoff, hGon⟩ := exists_homeomorph_implant_of_chart e
      (isCompact_setOf_norm_le_halfPlane 2) (fun z hz => hC z hz) gh fun z hz => by
        refine Subtype.ext ?_
        rw [hgh]
        exact hg2 _ (not_le.1 hz).le
    have hGc : ∀ y ∈ e.source, G y ∈ e.source ∧ c (G y) = g (c y) := by
      intro y hy
      obtain ⟨h1, h2⟩ := hGon y hy
      refine ⟨h1, ?_⟩
      rw [← hc _ h1, h2, hgh, hc y hy]
    refine ⟨G, fun y hy => hGoff y ?_, ?_, fun w hw => ⟨?_, ?_⟩, ?_⟩
    · -- the support
      rintro ⟨z, hz, rfl⟩
      refine hy ⟨e.map_target (hC z hz), ?_⟩
      show c (e.symm z) ∈ closedBall 0 2
      rw [← hc _ (e.map_target (hC z hz)), e.right_inv (hC z hz)]
      exact mem_closedBall_zero_iff.2 hz
    · -- the centre
      rw [hσv]
      obtain ⟨h1, h2⟩ := hGc v hv
      refine hinj _ h1 _ hv ?_
      rw [h2, hcv, hg0]
    · -- the image of the short arm under `σ` lies in the image of the long arm under `G`
      rintro _ ⟨y, ⟨hy, hyseg⟩, rfl⟩
      obtain ⟨hy2, -⟩ := harm w hw (1 / 2) (by norm_num) _ hyseg
      have hy3 : ‖c y‖ ≤ 3 := by linarith
      obtain ⟨z', hz', hz'eq⟩ := (hgarm w hw).1 ⟨c y, hyseg, rfl⟩
      obtain ⟨hz'2, hz'0⟩ := harm w hw 2 (by norm_num) z' hz'
      obtain ⟨h1, h2⟩ := hpt z' (by linarith) hz'0
      refine ⟨e.symm (halfPlaneFold z'), ⟨h1, ?_⟩, ?_⟩
      · show c (e.symm (halfPlaneFold z')) ∈ segment ℝ 0 ((2 : ℝ) • w)
        rwa [h2]
      · obtain ⟨h3, h4⟩ := hGc _ h1
        refine hinj _ h3 _ (hσD y hy hy3).1 ?_
        rw [h4, h2, hz'eq, hτc y hy hy3]
    · -- the image of the long arm under `G` lies in the open set
      rintro _ ⟨y, ⟨hy, hyseg⟩, rfl⟩
      obtain ⟨h3, h4⟩ := hGc y hy
      refine hδO w hw _ h3 ?_
      rw [h4]
      exact (hgarm w hw).2 ⟨c y, hyseg, rfl⟩
    · -- the star
      rintro x ⟨⟨y, ⟨hyL, hy, -⟩, rfl⟩, y₂, ⟨hy₂, hy₂'⟩, hxy⟩
      have hcy : c y ∈ star dirs := (hL.subset ⟨hyL, hy⟩).2
      obtain ⟨h3, h4⟩ := hGc y hy
      have hy₂3 : ‖c y₂‖ ≤ 3 := by
        have := mem_closedBall_zero_iff.1 hy₂'
        linarith
      have hσy₂ := hσD y₂ hy₂ hy₂3
      have hmem : c (G y) ∈ g '' star dirs ∩ τ '' (closedBall 0 (1 / 2) ∩ halfPlane) := by
        refine ⟨⟨c y, hcy, h4.symm⟩, c y₂, ⟨hy₂', him y₂ hy₂⟩, ?_⟩
        rw [hτc y₂ hy₂ hy₂3, hxy]
      obtain ⟨z₃, hz₃, hz₃eq⟩ := hgstar hmem
      have hz₃3 : ‖z₃‖ ≤ 3 := by
        by_contra hcon
        have h5 : τ z₃ = z₃ := hτout z₃ fun h => hcon (mem_closedBall_zero_iff.1 h.1)
        have h6 : dist (c (σ y₂)) (c y₂) < 1 := lt_of_lt_of_le hσy₂.2 (min_le_right _ _)
        have h7 : ‖c (σ y₂)‖ ≤ ‖c y₂‖ + dist (c (σ y₂)) (c y₂) := by
          rw [dist_eq_norm]
          have h8 := norm_add_le (c y₂) (c (σ y₂) - c y₂)
          rwa [add_sub_cancel] at h8
        have h9 := mem_closedBall_zero_iff.1 hy₂'
        rw [h5] at hz₃eq
        rw [hz₃eq, ← hxy] at hcon
        exact hcon (by linarith)
      have hz₃D : z₃ ∈ closedBall (0 : ℂ) 3 ∩ halfPlane :=
        ⟨mem_closedBall_zero_iff.2 hz₃3, hstar z₃ hz₃⟩
      obtain ⟨h8, h9, h10, -⟩ := hσz z₃ hz₃D
      refine ⟨e.symm (halfPlaneFold z₃), (hL.superset ⟨h8, ?_⟩).1, ?_⟩
      · show c (e.symm (halfPlaneFold z₃)) ∈ star dirs
        rwa [h9]
      · refine hinj _ h10 _ h3 ?_
        rw [← hz₃eq, hτin z₃ hz₃D]

end MarkedSurface
