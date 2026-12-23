import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Data

/-!
# The sheet on the slid strips

After the slides the copies of the top arcs are on the sheet and in the screen, and the parts of
the strips beyond them are off the sheet.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.topArc_mem_screen`
* `Canon.Sutured.Frame.Slides.IsSlid.ne_one_of_lt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ} {q : ℝ × ℝ}

namespace Frame.Slides

/-- The points of the strips lie on or above the edge, on it at `x = 0` only. -/
theorem height_point_nonneg (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    0 ≤ P.height (S.point b m q) ∧ (P.height (S.point b m q) = 0 ↔ q.2 = 0) := by
  have he := S.isSlideChart b
  have hsrc := he.box_subset (he.slidRay_mem hm hq).1
  refine ⟨?_, he.isLevelChart.eq_zero_iff _ hsrc⟩
  rcases hq.2.1.eq_or_lt with h | h
  · exact ((he.isLevelChart.eq_zero_iff _ hsrc).2 h.symm).ge
  · exact ((he.isLevelChart.pos_iff _ hsrc).2 h).le

namespace IsSlid

/-- The copies of the top arcs lie on the sheet afterwards and in the screen. -/
theorem topArc_mem_screen (h : S.IsSlid F₂ G σ ψ φ') (hm : m ∈ S.slopes b)
    (hq : q ∈ slidStrip (S.shape b) m) (ha : q.2 = S.arc b (slidRay (S.shift b) m q).1.re) :
    φ' (S.point b m q) = 1 ∧ S.point b m q ∈ S.screen F₂ φ' := by
  have he := S.isSlideChart b
  obtain ⟨hm0, -⟩ := he.slopes m hm
  set T := {q ∈ slidStrip (S.shape b) m | q.2 = S.arc b (slidRay (S.shift b) m q).1.re}
  set γ := S.point b m '' T
  have hcont : ContinuousOn (S.point b m) (slidStrip (S.shape b) m) :=
    (S.chart b).continuousOn.comp (continuous_slidRay he.contDiff_profile.continuous m).continuousOn
      fun q hq => he.box_subset (he.slidRay_mem hm hq).1
  have hγ : IsPreconnected γ :=
    (he.isPreconnected_topArc hm).image _ (hcont.mono fun _ h => h.1)
  have hdisc : γ ⊆ discSet P F₂.core F₂.disc := image_subset_iff.2 fun q hq => h.point_mem hm hq.1
  have hφ : γ ⊆ φ ⁻¹' {1} := image_subset_iff.2 fun q hq =>
    (he.sheet_slidRay_iff hm hq.1 hq.2.ge).2 hq.2
  obtain ⟨hr, har, -⟩ := he.top_edge
  obtain ⟨q₁, hq₁, hy₁, ha₁⟩ := he.exists_mem_topArc hm (y := S.reach b) ⟨by linarith, le_rfl⟩
  have hmem₁ : q₁ ∈ T := ⟨hq₁, by rw [hy₁]; exact ha₁⟩
  have hedge : S.point b m q₁ ∈ P.edge := by
    show P.height _ = 0
    exact (S.height_point_nonneg hm hq₁).2.2 (by rw [ha₁, har])
  have hone : γ ⊆ φ' ⁻¹' {1} := fun z hz => h.arcs_kept z (hdisc hz) (hφ hz)
    ⟨S.point b m q₁, hγ.subset_connectedComponentIn hz (subset_inter hdisc hφ)
      (mem_image_of_mem _ hmem₁), hedge⟩
  have hstart : ((5 / 2 : ℝ), S.top b) ∈ T := by
    obtain ⟨-, h1, -⟩ := he.norm_ray_mem (m := m)
    obtain ⟨htop0, -, htop1⟩ := he.top_mem.2 _ he.top_mem.1
    refine ⟨⟨⟨by linarith, by norm_num⟩, htop0.le, by linarith⟩, ?_⟩
    rw [he.top_left _ ?_]
    simp only [slidRay, Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) - 5 / 2 ≤ 0 by norm_num)]
    linarith
  refine ⟨hone (mem_image_of_mem _ ⟨hq, ha⟩), mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, ?_⟩⟩⟩
  exact hγ.subset_connectedComponentIn (mem_image_of_mem _ hstart) (subset_inter hdisc hone)
    (mem_image_of_mem _ ⟨hq, ha⟩)

/-- Beyond the copies of the top arcs the strips are off the sheet. -/
theorem ne_one_of_lt (h : S.IsSlid F₂ G σ ψ φ') (hm : m ∈ S.slopes b)
    (hq : q ∈ slidStrip (S.shape b) m) (ha : S.arc b (slidRay (S.shift b) m q).1.re < q.2) :
    φ' (S.point b m q) ≠ 1 := fun h1 => by
  have hev := (h.eventuallyEq _ ⟨(S.height_point_nonneg hm hq).1, h1⟩
    (.inl (h.point_mem hm hq))).self_of_nhds
  exact ha.ne' (((S.isSlideChart b).sheet_slidRay_iff hm hq ha.le).1 (hev.symm.trans h1))

end IsSlid

end Frame.Slides

end Canon.Sutured

end
