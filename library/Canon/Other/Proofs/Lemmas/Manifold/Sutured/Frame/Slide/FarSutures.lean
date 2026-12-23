import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BaseRay
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs

/-!
# Sutures beyond the arcs after slides

If the sheet is not swapped, an arc at a level that leaves the boxes continues the arc at that
level from before, and each ray drawn back to `t = 5/2` carries what lies below the old arc off the
new one. So a suture below the old arc lies beyond the new one; at the top level, on the far side of
the arc of the screen.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_far_suture_of_belowLevel`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {b : S.Index} {m : ℝ}

/-- A ray drawn back to `t = 5/2`, and to its beginning at the top of the box. -/
private def drawBack (p : ℂ × ℝ) : ℂ × ℝ :=
  ((max p.1.im (min (5 / 2) (10 * (1 - p.2))) / p.1.im) • p.1, p.2)

/-- A point of a ray is drawn back along it. -/
private theorem drawBack_slidRay {m t x : ℝ} (ht : t ≠ 0) :
    drawBack (slidRay 0 m (t, x)) = slidRay 0 m (max t (min (5 / 2) (10 * (1 - x))), x) :=
  Prod.ext (Complex.ext (by simp [drawBack, slidRay]; field_simp)
    (by simp [drawBack, slidRay]; field_simp)) rfl

namespace Frame.Slides.IsSlid

/-- Outside the boxes a suture lies beyond each arc at a level with an end there, if no swap of
the sheet is made. -/
theorem exists_far_suture_of_belowLevel (h : S.IsSlid F₂ G σ ψ φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hbelow : S.HasSuturesBelowLevels) {l : ℝ} (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hout : ((S.levelArc F₂ φ b m l ∩ P.edge) \ S.boxes).Nonempty) :
    ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ b m l)
      (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty := by
  classical
  set K := S.levelArc F₂ φ b m l
  set A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
    (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, l))
  have he := S.isSlideChart b
  have htI : ∀ {b' : S.Index} {s t : ℝ}, 2 ≤ t → t ≤ 3 →
      t ∈ Icc ‖S.shape b' ⟨-s, 1⟩‖⁻¹ 3 := fun {b' s t} h2 h3 =>
    ⟨by linarith [((S.isSlideChart b').norm_ray_mem (m := s)).2.1], h3⟩
  have hfar : ∀ {b' : S.Index} {s t x : ℝ}, 2 ≤ t →
      S.point b' s (t, x) = S.chart b' (slidRay 0 s (t, x)) := fun ht => by
    rw [point, slidRay_of_two_le ht, slidRay_of_two_le ht]
  -- what is off the slides of the new arc is on the old one
  have hKA : ∀ w ∈ K, (w ∉ S.boxes ∨
      ∃ b', ∃ m' ∈ S.slopes b', ∃ x ∈ Icc (0 : ℝ) 1, S.point b' m' (5 / 2, x) = w) → w ∈ A :=
    fun w hw hw' => by
    have h₁ := h.mem_component_of_mem_levelArc hplanar hm hl hw hw'
    rw [hfar (by norm_num)] at h₁
    rw [show A = connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (S.chart b (slidRay 0 m (2, l))) by rw [← chart_two], connectedComponentIn_eq
        (he.ray_mem_component hm hl (t := 2) (htI le_rfl (by norm_num))
          (t' := 5 / 2) (htI (by norm_num) (by norm_num)))]
    exact h₁
  obtain ⟨e, ⟨heK, hee⟩, heb⟩ := hout
  obtain ⟨w, hwY, hws⟩ := hbelow b m hm l hl ⟨e, hKA e heK (.inl heb), hee⟩
  set Y := connectedComponentIn (discSet P F.core F.disc \ A)
    (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 0))
  have hwb := S.notMem_boxes_of_mem_sutures (connectedComponentIn_subset _ _ hwY).1 hws
  -- the rays drawn back
  let r : N → N := fun y => if hy : ∃ b', y ∈ S.chart b' '' slideBox (S.len b') then
    S.chart hy.choose (drawBack ((S.chart hy.choose).symm y)) else y
  have hrbox : ∀ {b' : S.Index} {p : ℂ × ℝ}, p ∈ slideBox (S.len b') →
      r (S.chart b' p) = S.chart b' (drawBack p) := fun {b' p} hp => by
    have hy : ∃ b'', S.chart b' p ∈ S.chart b'' '' slideBox (S.len b'') :=
      ⟨b', mem_image_of_mem _ hp⟩
    have hb : hy.choose = b' := by_contra fun hne =>
      (S.pairwise_disjoint hne).le_bot ⟨hy.choose_spec, mem_image_of_mem _ hp⟩
    simp only [r, dif_pos hy]
    rw [hb, (S.chart b').left_inv ((S.isSlideChart b').box_subset hp)]
  have hrout : ∀ y ∉ S.boxes, r y = y := fun y hy =>
    dif_neg fun ⟨b', hb'⟩ => hy (mem_iUnion.2 ⟨b', hb'⟩)
  have hray : ∀ {b' : S.Index} {p : ℂ × ℝ}, p ∈ slideBox (S.len b') →
      S.chart b' p ∈ discSet P F.core F.disc → ∃ s ∈ S.slopes b', ∃ t x : ℝ,
        (t, x) ∈ slidStrip (S.shape b') s ∧ slidRay 0 s (t, x) = p ∧ 0 < t ∧
        (max t (min (5 / 2) (10 * (1 - x))), x) ∈ slidStrip (S.shape b') s := fun {b' p} hp hd => by
    have he' := S.isSlideChart b'
    obtain ⟨s, hs, hst, heq⟩ := he'.exists_eq_ray hp ((he'.nonneg_iff hp).1 hd.1.1) hd
    exact ⟨s, hs, _, _, hst, heq, he'.norm_ray_mem.1.trans_le hst.1.1,
      ⟨le_max_of_le_left hst.1.1, max_le hst.1.2 ((min_le_left _ _).trans (by norm_num))⟩, hst.2⟩
  have hrc : ContinuousOn r (discSet P F.core F.disc) := by
    set D₀ := discSet P F.core F.disc
    have hcover : D₀ ⊆ closure (D₀ \ S.boxes) ∪
        ⋃ b', D₀ ∩ S.chart b' '' slideBox (S.len b') := fun y hy => by
      by_cases hyb : y ∈ S.boxes
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 hyb
        exact .inr (mem_iUnion.2 ⟨b', hy, hb'⟩)
      · exact .inl (subset_closure ⟨hy, hyb⟩)
    refine ContinuousOn.mono ?_ hcover
    have hd : IsClosed D₀ := F.isCompact_discSet.isClosed
    have hcl : ∀ b', IsClosed (D₀ ∩ S.chart b' '' slideBox (S.len b')) := fun b' =>
      hd.inter ((isClosed_boxes (S := S)).2 b')
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure (isClosed_iUnion_of_finite hcl)
    · refine continuousOn_id.congr fun y hy => ?_
      by_cases hyb : y ∈ S.boxes
      swap
      · exact hrout y hyb
      obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hyb
      obtain ⟨s, hs, t, x, hst, rfl, ht, -⟩ :=
        hray hp (hd.closure_subset (closure_mono sdiff_subset hy))
      rw [hrbox hp, drawBack_slidRay ht.ne']
      refine congrArg (S.chart b') (congrArg (slidRay 0 s) (Prod.ext (max_eq_left ?_) rfl))
      rcases hst.1.2.lt_or_eq with h3 | h3
      · rcases hst.2.2.lt_or_eq with h1 | h1
        · have hin : ∀ᶠ z in 𝓝 (S.chart b' (slidRay 0 s (t, x))), z ∈ S.boxes := by
            rw [← (S.chart b').map_nhds_eq ((S.isSlideChart b').box_subset hp), eventually_map]
            filter_upwards [(S.isSlideChart b').slideBox_mem_nhds_ray hs hst h3 h1] with z hz
            exact mem_iUnion.2 ⟨b', mem_image_of_mem _ hz⟩
          obtain ⟨z, hz, hzb⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually hin).exists
          exact absurd hzb hz.2
        · exact (min_le_right _ _).trans (by linarith [(show x = 1 from h1)])
      · exact (min_le_left _ _).trans (by linarith [(show t = 3 from h3)])
    · refine (locallyFinite_of_finite _).continuousOn_iUnion hcl fun b' => ?_
      have hmaps : MapsTo (S.chart b').symm (D₀ ∩ S.chart b' '' slideBox (S.len b'))
          {p | 0 < p.1.im ∧ drawBack p ∈ (S.chart b').source} := by
        rintro _ ⟨hd, p, hp, rfl⟩
        obtain ⟨s, hs, t, x, hst, rfl, ht, hst'⟩ := hray hp hd
        rw [(S.chart b').left_inv ((S.isSlideChart b').box_subset hp)]
        refine ⟨ht, ?_⟩
        rw [drawBack_slidRay ht.ne']
        exact (S.isSlideChart b').box_subset ((S.isSlideChart b').ray_mem hs hst').1
      have hback : ContinuousOn drawBack {p : ℂ × ℝ | 0 < p.1.im} := by
        have hnum : ContinuousOn (fun p : ℂ × ℝ => max p.1.im (min (5 / 2) (10 * (1 - p.2))))
          {p : ℂ × ℝ | 0 < p.1.im} := by fun_prop
        have hden : ContinuousOn (fun p : ℂ × ℝ => p.1.im) {p : ℂ × ℝ | 0 < p.1.im} := by fun_prop
        exact ((hnum.div hden fun p hp => ne_of_gt hp).smul continuousOn_fst).prodMk
          continuousOn_snd
      refine ((S.chart b').continuousOn.comp ((hback.mono fun p hp => hp.1).comp
        ((S.chart b').continuousOn_symm.mono ?_) hmaps) fun y hy => (hmaps hy).2).congr ?_
      · rintro _ ⟨-, p, hp, rfl⟩
        exact (S.chart b').map_source ((S.isSlideChart b').box_subset hp)
      · rintro _ ⟨-, p, hp, rfl⟩
        simp only [comp_apply, (S.chart b').left_inv ((S.isSlideChart b').box_subset hp)]
        exact hrbox hp
  have hst2 : ((2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    ⟨htI le_rfl (by norm_num), le_rfl, zero_le_one⟩
  have hbase : r (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 0)) = S.point b m (5 / 2, 0) := by
    rw [chart_two, hrbox (he.ray_mem hm hst2).1, drawBack_slidRay two_ne_zero,
      show max (2 : ℝ) (min (5 / 2) (10 * (1 - 0))) = 5 / 2 by norm_num, hfar (by norm_num)]
  refine ⟨w, ⟨?_, hws⟩, hwb⟩
  refine (isPreconnected_connectedComponentIn.image r
    (hrc.mono fun y hy => (connectedComponentIn_subset _ _ hy).1)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hwY⟩), hbase⟩ ?_
    ⟨w, hwY, hrout w hwb⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hyd, hyA⟩ := connectedComponentIn_subset _ _ hy
  by_cases hyb : y ∈ S.boxes
  swap
  · rw [hrout y hyb]
    exact ⟨(h.eq_of_notMem_boxes hyb).2.2 hyd, fun hK => hyA (hKA y hK (.inl hyb))⟩
  obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hyb
  obtain ⟨s, hs, t, x, hst, rfl, ht, hst'⟩ := hray hp hyd
  rw [hrbox hp, drawBack_slidRay ht.ne']
  set u := max t (min (5 / 2) (10 * (1 - x)))
  have he' := S.isSlideChart b'
  obtain ⟨hbox, hneg⟩ := he'.ray_mem hs hst'
  have hfix : S.chart b' (slidRay 0 s (u, x)) = S.point b' s (u, x) := by
    refine ((h.chart_map b' _ hbox).2.1 ?_).symm.trans (h.map_ray hs hst')
    rcases le_total x (3 / 4) with h4 | h4
    · exact .inl ((le_max_of_le_right (le_min (by norm_num) (by linarith))).trans (le_abs_self u))
    · exact .inr h4
  refine ⟨hfix ▸ h.point_mem hs hst', fun hK => hyA ?_⟩
  have hx : x ∈ S.levels b' := (he'.levels x hst.2 _
    ⟨(abs_le.1 hbox.1).1, hneg.le.trans zero_le_one⟩).1
    ((he'.sheet_iff _ hbox hst.2.1).1 (connectedComponentIn_subset _ _ hK).2)
  obtain ⟨-, hxt, htop⟩ := he'.top_mem.2 x hx
  have hu : 5 / 2 ≤ u := le_max_of_le_right (le_min le_rfl (by linarith))
  have hu2 : (2 : ℝ) ≤ u := by linarith
  -- down the segment
  have hseg : S.point b' s (5 / 2, x) ∈ K := by
    have hI : ∀ v ∈ Icc (5 / 2 : ℝ) u, (v, x) ∈ slidStrip (S.shape b') s := fun v hv =>
      ⟨htI (by linarith [hv.1]) (hv.2.trans hst'.1.2), hst.2⟩
    rw [hfix] at hK
    rw [show K = _ from connectedComponentIn_eq hK]
    refine (isPreconnected_Icc.image (fun v => S.point b' s (v, x))
      ((S.continuousOn_point hs).comp (by fun_prop) hI)).subset_connectedComponentIn
      (mem_image_of_mem _ (right_mem_Icc.2 hu)) ?_ (mem_image_of_mem _ (left_mem_Icc.2 hu))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨h.point_mem hs (hI v hv),
      (S.mem_levels_of_two_le hs (hI v hv) (by linarith [hv.1])).2 hx⟩
  have hA := hKA _ hseg (.inr ⟨b', s, hs, x, hst.2, rfl⟩)
  rw [hfar (by norm_num)] at hA
  exact (connectedComponentIn_eq hA).ge
    (he'.ray_mem_component hs hx (htI (by norm_num) (by norm_num)) hst.1)

end Frame.Slides.IsSlid

end Canon.Sutured

end
