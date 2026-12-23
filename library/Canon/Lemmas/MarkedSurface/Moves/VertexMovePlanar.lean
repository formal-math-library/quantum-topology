/-
The planar vertex move on a surface: a homeomorphism close to the identity is followed, near a
point where a set is a star in a planar chart, by a homeomorphism supported in a chart disc.
-/
import Canon.Lemmas.MarkedSurface.Moves.VertexPlanar
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph

/-!
# The planar vertex move on a surface

Let `e` be a planar chart of a Hausdorff space `S` whose target contains the closed disc of
radius `3`, and let the set `L` be a star with unit directions in this chart.  Every
homeomorphism `σ` of `S` whose graph lies in a suitable neighbourhood of the diagonal is
followed near the centre `v` of the star by a homeomorphism `G` of `S` that moves no point
outside the chart disc of radius `2`: `G v = σ v`, the image under `G` of each arm of radius `2`
begins with the image under `σ` of the arm of radius `1 / 2` and stays in a prescribed
neighbourhood of the arm, and the image of `L` under `G` meets the image under `σ` of the chart
disc of radius `1 / 2` only in `σ '' L`.

The homeomorphism `G` is the homeomorphism of the plane that the planar vertex lemma
`MarkedSurface.exists_homeomorph_star_of_dist_lt` gives for the picture of `σ` in the chart,
implanted through the chart (`MarkedSurface.exists_homeomorph_implant_of_chart`).

## Main results

* `MarkedSurface.exists_nhdsSet_forall_homeomorph_of_planar`: the planar vertex move.
-/

open Set Metric Topology

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **The planar vertex move on a surface.**  Let `e` be a planar chart of the Hausdorff space
`S` with source `Ω`, coordinate `c` and `c v = 0`, whose target contains the closed disc of
radius `3`, in which the set `L` is the star with the unit directions `dirs`, and let `O w` be
an open set that contains the arm of radius `2` in the direction `w`.  Then the diagonal of `S`
has a neighbourhood `V` such that for every homeomorphism `σ` of `S` with graph in `V` there is
a homeomorphism `G` of `S`, the identity off the chart disc of radius `2`, with `G v = σ v`,
which maps each arm of radius `2` into `O w` and onto a set that contains the image under `σ` of
the arm of radius `1 / 2`, and such that the image under `G` of the part of `L` in the chart
disc of radius `2` meets the image under `σ` of the chart disc of radius `1 / 2` only in
`σ '' L`. -/
theorem exists_nhdsSet_forall_homeomorph_of_planar [T2Space S] {L Ω : Set S} {c : S → ℂ} {v : S}
    (e : OpenPartialHomeomorph S ℂ) (hΩ : e.source = Ω) (hc : ∀ y ∈ Ω, e y = c y)
    (hv : v ∈ Ω) (hcv : c v = 0) (he : closedBall 0 3 ⊆ e.target)
    {dirs : Finset ℂ} (hd : ∀ w ∈ dirs, ‖w‖ = 1) (hL : L ∩ Ω = Ω ∩ c ⁻¹' star dirs)
    {O : ℂ → Set S} (hO : ∀ w ∈ dirs, IsOpen (O w))
    (hO' : ∀ w ∈ dirs, Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w) ⊆ O w) :
    ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ y, (y, σ y) ∈ V) →
      ∃ G : S ≃ₜ S, (∀ y, y ∉ Ω ∩ c ⁻¹' closedBall 0 2 → G y = y) ∧ G v = σ v ∧
        (∀ w ∈ dirs, σ '' (Ω ∩ c ⁻¹' segment ℝ 0 ((1 / 2 : ℝ) • w)) ⊆
            G '' (Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ∧
          G '' (Ω ∩ c ⁻¹' segment ℝ 0 ((2 : ℝ) • w)) ⊆ O w) ∧
        G '' (L ∩ (Ω ∩ c ⁻¹' closedBall 0 2)) ∩
          σ '' (Ω ∩ c ⁻¹' closedBall 0 (1 / 2)) ⊆ σ '' L := by
  classical
  subst hΩ
  -- the dictionary of the chart
  have hsub : ∀ {r : ℝ}, r ≤ 3 → closedBall (0 : ℂ) r ⊆ e.target := fun hr =>
    (closedBall_subset_closedBall hr).trans he
  have hsymm : ∀ z ∈ closedBall (0 : ℂ) 3, e.symm z ∈ e.source ∧ c (e.symm z) = z :=
    fun z hz => ⟨e.map_target (he hz), by rw [← hc _ (e.map_target (he hz)), e.right_inv (he hz)]⟩
  have hseg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 3 → ∀ w ∈ dirs,
      segment ℝ 0 (t • w) ⊆ closedBall (0 : ℂ) t := fun {t} ht _ w hw =>
    (convex_closedBall (0 : ℂ) t).segment_subset (mem_closedBall_self ht)
      (mem_closedBall_zero_iff.2 (by rw [norm_smul, hd w hw, mul_one, Real.norm_of_nonneg ht]))
  -- the arms have a common thickening inside the open sets
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ w ∈ dirs,
      thickening δ (segment ℝ 0 ((2 : ℝ) • w)) ⊆ e.target ∩ e.symm ⁻¹' O w := by
    have h1 : ∀ w ∈ dirs, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        thickening δ (segment ℝ 0 ((2 : ℝ) • w)) ⊆ e.target ∩ e.symm ⁻¹' O w := by
      intro w hw
      have hsw : segment ℝ 0 ((2 : ℝ) • w) ⊆ e.target ∩ e.symm ⁻¹' O w := fun z hz => by
        have hz3 : z ∈ closedBall (0 : ℂ) 3 :=
          closedBall_subset_closedBall (by norm_num) (hseg (by norm_num) (by norm_num) w hw hz)
        exact ⟨he hz3, hO' w hw ⟨(hsymm z hz3).1, by rwa [mem_preimage, (hsymm z hz3).2]⟩⟩
      have hcomp : IsCompact (segment ℝ 0 ((2 : ℝ) • w)) := by
        rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      obtain ⟨δw, hδw, hδw'⟩ := hcomp.exists_thickening_subset_open
        (e.isOpen_inter_preimage_symm (hO w hw)) hsw
      filter_upwards [Ioo_mem_nhdsGT hδw] with δ hδ
      exact (thickening_mono hδ.2.le _).trans hδw'
    obtain ⟨δ, hδ1, hδ0⟩ := (((Finset.eventually_all dirs).2 h1).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδ1⟩
  obtain ⟨ε₀, hε₀, hF2⟩ := exists_homeomorph_star_of_dist_lt hd hδ
  set ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  -- the neighbourhood of the diagonal
  have hK3 : IsClosed (e.symm '' closedBall 0 3) :=
    ((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
      (e.continuousOn_symm.mono he)).isClosed
  refine ⟨{p : S × S | p.1 ∈ e.symm '' closedBall 0 3 →
      p.2 ∈ e.source ∧ dist (c p.2) (c p.1) < ε}, ?_, fun σ hσ => ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    rintro ⟨y, y'⟩ hyy
    obtain rfl : y = y' := hyy
    by_cases hy : y ∈ e.source
    · have h1 : ∀ᶠ p : S × S in 𝓝 (y, y), p.1 ∈ e.source :=
        continuousAt_fst.eventually (e.open_source.mem_nhds hy)
      have h2 : ∀ᶠ p : S × S in 𝓝 (y, y), p.2 ∈ e.source :=
        continuousAt_snd.eventually (e.open_source.mem_nhds hy)
      have h3 : ∀ᶠ p : S × S in 𝓝 (y, y), dist (e p.2) (e p.1) < ε := by
        have hcont : Filter.Tendsto (fun p : S × S => dist (e p.2) (e p.1)) (𝓝 (y, y))
            (𝓝 (dist (e y) (e y))) :=
          Filter.Tendsto.dist
            (ContinuousAt.comp (f := Prod.snd) (g := e) (x := (y, y)) (e.continuousAt hy)
              continuousAt_snd)
            (ContinuousAt.comp (f := Prod.fst) (g := e) (x := (y, y)) (e.continuousAt hy)
              continuousAt_fst)
        rw [dist_self] at hcont
        exact hcont.eventually (gt_mem_nhds hε)
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 _
      exact ⟨hp2, by rwa [← hc _ hp2, ← hc _ hp1]⟩
    · have hy3 : y ∉ e.symm '' closedBall 0 3 := by
        rintro ⟨z, hz, rfl⟩
        exact hy (hsymm z hz).1
      have h1 : ∀ᶠ p : S × S in 𝓝 (y, y), p.1 ∈ (e.symm '' closedBall 0 3)ᶜ :=
        continuousAt_fst.eventually (hK3.isOpen_compl.mem_nhds hy3)
      filter_upwards [h1] with p hp hp'
      exact absurd hp' hp
  -- the picture of `σ` in the chart
  have hσ3 : ∀ z ∈ closedBall (0 : ℂ) 3,
      σ (e.symm z) ∈ e.source ∧ dist (e (σ (e.symm z))) z < ε := fun z hz => by
    obtain ⟨h1, h2⟩ := hσ (e.symm z) ⟨z, hz, rfl⟩
    exact ⟨h1, by rwa [← hc _ h1, (hsymm z hz).2] at h2⟩
  set τ : ℂ → ℂ := fun z => if z ∈ closedBall (0 : ℂ) 3 then e (σ (e.symm z)) else z
  have hτ : ∀ z ∈ closedBall (0 : ℂ) 3, τ z = e (σ (e.symm z)) := fun z hz => if_pos hz
  have hτ' : ∀ z, z ∉ closedBall (0 : ℂ) 3 → τ z = z := fun z hz => if_neg hz
  have hτc : ContinuousOn τ (closedBall 0 3) := by
    have h1 : ContinuousOn (fun z => e (σ (e.symm z))) (closedBall 0 3) :=
      ContinuousOn.comp (g := e) (f := fun z => σ (e.symm z)) e.continuousOn
        (σ.continuous.comp_continuousOn (e.continuousOn_symm.mono he))
        fun z hz => (hσ3 z hz).1
    exact h1.congr hτ
  have hτi : InjOn τ (closedBall 0 3) := by
    intro z₁ hz₁ z₂ hz₂ h
    rw [hτ z₁ hz₁, hτ z₂ hz₂] at h
    exact e.symm.injOn (he hz₁) (he hz₂)
      (σ.injective (e.injOn (hσ3 z₁ hz₁).1 (hσ3 z₂ hz₂).1 h))
  have hτd : ∀ z ∈ closedBall (0 : ℂ) 3, dist (τ z) z < ε₀ := fun z hz => by
    rw [hτ z hz]
    exact (hσ3 z hz).2.trans_le (min_le_left _ _)
  obtain ⟨g, hg2, hg0, hgarm, hgstar⟩ := hF2 τ hτc hτi hτd
  have hgball : ∀ z ∈ closedBall (0 : ℂ) 2, g z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    have h1 : g (g z) = g z := hg2 _ h.le
    rw [g.injective h1, ← not_le] at h
    exact h (mem_closedBall_zero_iff.1 hz)
  -- the implant
  obtain ⟨G, hGout, hGchart⟩ := exists_homeomorph_implant_of_chart e
    (isCompact_closedBall (0 : ℂ) 2) (hsub (by norm_num)) g
    fun z hz => hg2 z (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)
  have hGin : ∀ z ∈ closedBall (0 : ℂ) 2, G (e.symm z) = e.symm (g z) := fun z hz => by
    have hz3 : z ∈ closedBall (0 : ℂ) 3 := closedBall_subset_closedBall (by norm_num) hz
    obtain ⟨h1, h2⟩ := hGchart _ (hsymm z hz3).1
    rw [← e.left_inv h1, h2, e.right_inv (he hz3)]
  have hpre : ∀ {y : S}, y ∈ e.source → e.symm (c y) = y := fun hy => by
    rw [← hc _ hy, e.left_inv hy]
  refine ⟨G, fun y hy => hGout y ?_, ?_, fun w hw => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz3 : z ∈ closedBall (0 : ℂ) 3 := closedBall_subset_closedBall (by norm_num) hz
    exact hy ⟨(hsymm z hz3).1, by rwa [mem_preimage, (hsymm z hz3).2]⟩
  · have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 3 := mem_closedBall_self (by norm_num)
    have hv0 : e.symm 0 = v := by rw [← hcv, ← hc v hv, e.left_inv hv]
    have h1 := hGin 0 (mem_closedBall_self (by norm_num))
    rw [hv0, hg0, hτ 0 h0, hv0] at h1
    rw [h1, e.left_inv]
    have := (hσ3 0 h0).1
    rwa [hv0] at this
  · rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
    have hyc' : c y ∈ closedBall (0 : ℂ) (1 / 2) :=
      hseg (by norm_num) (by norm_num) w hw hyc
    have hy3 : c y ∈ closedBall (0 : ℂ) 3 := closedBall_subset_closedBall (by norm_num) hyc'
    obtain ⟨z', hz', hgz'⟩ := (hgarm w hw).1 ⟨c y, hyc, rfl⟩
    have hz'2 : z' ∈ closedBall (0 : ℂ) 2 := hseg (by norm_num) (by norm_num) w hw hz'
    have hz'3 : z' ∈ closedBall (0 : ℂ) 3 := closedBall_subset_closedBall (by norm_num) hz'2
    refine ⟨e.symm z', ⟨(hsymm z' hz'3).1, by rwa [mem_preimage, (hsymm z' hz'3).2]⟩, ?_⟩
    have h1 := (hσ3 (c y) hy3).1
    rw [hGin z' hz'2, hgz', hτ _ hy3, e.left_inv h1, hpre hy]
  · rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
    have hy2 : c y ∈ closedBall (0 : ℂ) 2 := hseg (by norm_num) (by norm_num) w hw hyc
    have h1 := hGin (c y) hy2
    rw [hpre hy] at h1
    rw [h1]
    exact (hδO w hw ((hgarm w hw).2 ⟨c y, hyc, rfl⟩)).2
  · rintro x ⟨⟨y, ⟨hyL, hy, hy2⟩, rfl⟩, y', ⟨hy', hy'c⟩, hxy⟩
    have hystar : c y ∈ star dirs := by
      have : y ∈ e.source ∩ c ⁻¹' star dirs := hL ▸ (⟨hyL, hy⟩ : y ∈ L ∩ e.source)
      exact this.2
    have hy'3 : c y' ∈ closedBall (0 : ℂ) 3 := closedBall_subset_closedBall (by norm_num) hy'c
    have hGy : G y = e.symm (g (c y)) := by
      have h1 := hGin (c y) hy2
      rwa [hpre hy] at h1
    have hσy' : σ y' ∈ e.source := by
      have := (hσ3 (c y') hy'3).1
      rwa [hpre hy'] at this
    -- in the chart the point is `g (c y) = τ (c y')`
    have heq : g (c y) = τ (c y') := by
      rw [hτ _ hy'3, hpre hy', hxy, hGy,
        e.right_inv (hsub (by norm_num) (hgball _ hy2))]
    obtain ⟨z, hzstar, hz⟩ := hgstar ⟨⟨c y, hystar, rfl⟩, ⟨c y', hy'c, heq.symm⟩⟩
    -- the point `z` lies in the disc of radius `3`
    have hz3 : z ∈ closedBall (0 : ℂ) 3 := by
      by_contra h
      rw [hτ' z h] at hz
      have h1 : dist (τ (c y')) (c y') < 1 := by
        rw [hτ _ hy'3]
        exact (hσ3 _ hy'3).2.trans_le (min_le_right _ _)
      have h2 : ‖τ (c y')‖ < 3 := by
        have h3 : ‖τ (c y')‖ ≤ dist (τ (c y')) (c y') + ‖c y'‖ := by
          rw [← dist_zero_right, ← dist_zero_right (c y')]
          exact dist_triangle _ _ _
        have h4 : ‖c y'‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hy'c
        linarith
      rw [← heq, ← hz] at h2
      exact h (mem_closedBall_zero_iff.2 h2.le)
    refine ⟨e.symm z, ?_, ?_⟩
    · have : e.symm z ∈ e.source ∩ c ⁻¹' star dirs :=
        ⟨(hsymm z hz3).1, by rwa [mem_preimage, (hsymm z hz3).2]⟩
      exact (hL ▸ this : e.symm z ∈ L ∩ e.source).1
    · refine e.injOn (hσ3 z hz3).1 ?_ ?_
      · rw [← hxy]
        exact hσy'
      · rw [← hτ z hz3, hz, hGy, e.right_inv (hsub (by norm_num) (hgball _ hy2))]

end MarkedSurface
