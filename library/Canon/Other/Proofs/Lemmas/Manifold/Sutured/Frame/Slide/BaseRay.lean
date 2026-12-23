import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.NearSide

/-!
# The arc of the screen at a ray whose arc reaches the edge

Outside the boxes the discs are those from before the slides, and in them the rays from before
meet the sheet in the segments at the levels. So the top arc of a ray reaches the edge only where
the arc of the screen leaves the boxes. There the near side is, off the boxes, in the part above the
top arc, the sutures below the top arc lie on the far side, and the screen faces the body only if
the old arc faces the part above.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.topArc_subset_rays`
* `Canon.Sutured.Frame.Slides.IsSlid.belowTop_inter_sutures_subset`
* `Canon.Sutured.Frame.Slides.IsSlid.base_ray`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ}

namespace Frame.Slides

/-- The point at time two of a ray in the coordinates. -/
theorem chart_two (x : ℝ) : S.chart b (((-2 * m : ℝ) : ℂ) + 2 * Complex.I, x) =
    S.chart b (slidRay 0 m (2, x)) :=
  congrArg (S.chart b)
    (Prod.ext (Complex.ext (by simp [slidRay]; ring) (by simp [slidRay])) rfl)

/-- The top arc of a ray is the component of its point at time two. -/
theorem topArc_eq_component : S.topArc b m =
    connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (S.chart b (slidRay 0 m (2, S.top b))) := by
  rw [topArc, chart_two]

namespace IsSlid

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] (h : S.IsSlid F₂ G σ ψ φ') (hret : S.NoReturn)
include h hret

/-- The arc of the sheet at the top of a ray before the slides consists of the part of the arc of
the screen outside the boxes and segments on the rays whose copies that arc passes. -/
theorem topArc_subset_rays (hm : m ∈ S.slopes b) :
    S.topArc b m ⊆
      (S.screenArc F₂ φ' b m \ S.boxes) ∪ ⋃ b' : S.Index, ⋃ m' ∈ S.slopes b',
        ⋃ _ : S.screenArc F₂ φ' b' m' = S.screenArc F₂ φ' b m,
          (fun t => S.chart b' (slidRay 0 m' (t, S.top b'))) ''
            Icc ‖S.shape b' ⟨-m', 1⟩‖⁻¹ 3 := by
  rw [topArc_eq_component]
  set K := S.screenArc F₂ φ' b m
  set z₀ := S.chart b (slidRay 0 m (2, S.top b))
  set A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) z₀
  set seg : S.Index → ℝ → Set N := fun b' m' =>
    (fun t => S.chart b' (slidRay 0 m' (t, S.top b'))) '' Icc ‖S.shape b' ⟨-m', 1⟩‖⁻¹ 3
  set segs := ⋃ b' : S.Index, ⋃ m' ∈ S.slopes b', ⋃ _ : S.screenArc F₂ φ' b' m' = K, seg b' m'
  set X := (K \ S.boxes) ∪ segs
  have hmem : ∀ {b' m'}, m' ∈ S.slopes b' → S.screenArc F₂ φ' b' m' = K → ∀ {y}, y ∈ seg b' m' →
      y ∈ X := fun hm' hK' _ hy =>
    .inr (mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨_, hm', mem_iUnion.2 ⟨hK', hy⟩⟩⟩)
  have hstrip : ∀ {b' m'}, ∀ t ∈ Icc ‖S.shape b' ⟨-m', 1⟩‖⁻¹ 3,
      (t, S.top b') ∈ slidStrip (S.shape b') m' := fun {b' _} t ht =>
    ⟨ht, (S.top_mem_Ioo b').1.le, by linarith [(S.top_mem_Ioo b').2]⟩
  have hsegc : ∀ b', ∀ m' ∈ S.slopes b', IsClosed (seg b' m') := fun b' m' hm' =>
    (isCompact_Icc.image_of_continuousOn ((S.chart b').continuousOn.comp
      ((continuous_slidRay continuous_zero m').comp (by fun_prop)).continuousOn fun t ht =>
        (S.isSlideChart b').box_subset ((S.isSlideChart b').ray_mem hm' (hstrip t ht)).1)).isClosed
  have hsegs : IsClosed segs := isClosed_iUnion_of_finite fun b' =>
    (S.slopes b').finite_toSet.isClosed_biUnion fun m' hm' =>
      isClosed_iUnion_of_finite fun _ => hsegc b' m' hm'
  -- a point of the arc of the screen in a box is on a copy
  have hXc : IsClosed X := by
    refine closure_subset_iff_isClosed.1 fun z hz => ?_
    rw [closure_union, hsegs.closure_eq] at hz
    refine hz.elim (fun hz => ?_) .inr
    have hzK : z ∈ K := (h.isClosed_screenArc hm).closure_subset (closure_mono sdiff_subset hz)
    by_cases hzb : z ∈ S.boxes
    swap
    · exact .inl ⟨hzK, hzb⟩
    obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hzb
    have he' := S.isSlideChart b'
    obtain ⟨m', hm', hst, hpt, ha, hK'⟩ := h.exists_copy_of_mem_screenArc hret hm hp hzK
    rw [← hpt] at hz ⊢
    have hx1 : p.2 < 1 := by
      linarith [he'.top_arc_le (slidRay (S.shift b') m' (p.1.im, p.2)).1.re,
        (S.top_mem_Ioo b').2]
    rcases hst.1.2.lt_or_eq with ht | ht
    · obtain ⟨y, ⟨hyK, hyb⟩, hy⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
        (h.eventually_eq_point hm' hst ht hx1 univ_mem)).exists
      obtain ⟨q, hq, rfl⟩ := hy (connectedComponentIn_subset _ _ hyK).1
      exact absurd (mem_iUnion.2 ⟨b', mem_image_of_mem _ (he'.slidRay_mem hm' hq.1).1⟩) hyb
    · have h3 : p.1.im = 3 := ht
      have hx : p.2 = S.top b' := ha.trans (S.re_slidRay_of_two_le hm' (by linarith) _).2
      refine hmem hm' hK' ⟨3, right_mem_Icc.2 (by linarith [(he'.norm_ray_mem (m := m')).2.1]), ?_⟩
      show S.chart b' (slidRay 0 m' (3, S.top b')) = S.point b' m' (p.1.im, p.2)
      rw [h3, hx, point, slidRay_of_two_le (by norm_num), slidRay_of_two_le (by norm_num)]
  -- near it the sheet from before is it
  have hXo : ∀ w ∈ X, ∀ᶠ y in 𝓝 w, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ X := by
    have houter : ∀ {b' m'}, m' ∈ S.slopes b' → S.screenArc F₂ φ' b' m' = K →
        ∀ w ∈ S.screenArc F₂ φ' b' m', ∀ᶠ y in 𝓝 w,
          y ∉ S.boxes → y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ X := fun hm' hK' w hw => by
      obtain ⟨hwd, hw1⟩ := connectedComponentIn_subset _ _ hw
      filter_upwards [h.eventually_mem_screenArc hm' hw,
        h.eventuallyEq w ⟨hwd.1.1, hw1⟩ (.inl hwd)] with y hy hyeq hyb hyd hy1
      exact .inl ⟨hK' ▸ hy ((h.eq_of_notMem_boxes hyb).2.2 hyd) (hyeq.trans hy1), hyb⟩
    rintro w (⟨hwK, hwb⟩ | hw)
    · filter_upwards [houter hm rfl w hwK, (isClosed_boxes (S := S)).1.isOpen_compl.mem_nhds hwb]
        with y hy hyb using hy hyb
    obtain ⟨b', hw⟩ := mem_iUnion.1 hw
    obtain ⟨m', hm', hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨hK', t, ht, rfl⟩ := mem_iUnion.1 hw
    have he' := S.isSlideChart b'
    set p₀ := slidRay 0 m' (t, S.top b')
    obtain ⟨hp₀, -⟩ := he'.ray_mem hm' (hstrip t ht)
    have hsrc := he'.box_subset hp₀
    have ht0 : 0 < t := (he'.norm_ray_mem (m := m')).1.trans_le ht.1
    have hbox : ∀ᶠ y in 𝓝 (S.chart b' p₀), y ∈ S.boxes →
        y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ X := by
      have hother := eventually_notMem_box (S := S) hp₀
      have hpull : ∀ᶠ p in 𝓝 p₀, ∀ b'', b'' ≠ b' →
          S.chart b' p ∉ S.chart b'' '' slideBox (S.len b'') :=
        ((S.chart b').continuousAt hsrc).tendsto.eventually hother
      rw [← (S.chart b').map_nhds_eq hsrc, eventually_map]
      filter_upwards [hpull, he'.eventually_mem_segment hm' (hstrip t ht),
        (S.chart b').open_source.mem_nhds hsrc] with p hpo hps hpsrc hpb hpd hp1
      obtain ⟨b'', p', hp', hpp⟩ := mem_iUnion.1 hpb
      obtain rfl : b'' = b' := by_contra fun hne => hpo b'' hne ⟨p', hp', hpp⟩
      obtain rfl := (S.chart b'').injOn (he'.box_subset hp') hpsrc hpp
      obtain ⟨ht', heq⟩ := hps hp' hpd hp1
      exact hmem hm' hK' ⟨p'.1.im, ht', congrArg (S.chart b'') heq⟩
    rcases ht.2.lt_or_eq with ht3 | rfl
    · have hnhds := he'.slideBox_mem_nhds_ray hm' (hstrip t ht) ht3
        (by linarith [(S.top_mem_Ioo b').2])
      have hin : ∀ᶠ y in 𝓝 (S.chart b' p₀), y ∈ S.boxes := by
        rw [← (S.chart b').map_nhds_eq hsrc, eventually_map]
        filter_upwards [hnhds] with p hp using mem_iUnion.2 ⟨b', mem_image_of_mem _ hp⟩
      filter_upwards [hbox, hin] with y hy hyb using hy hyb
    · have hK3 : S.chart b' p₀ ∈ S.screenArc F₂ φ' b' m' := by
        rw [show S.chart b' p₀ = S.point b' m' (3, S.top b') by
          rw [point, slidRay_of_two_le (by norm_num)]
          simp only [p₀, slidRay_of_two_le (show (2 : ℝ) ≤ 3 by norm_num)]]
        exact h.topArc_mem_screenArc hm' (hstrip 3 ht)
          (S.re_slidRay_of_two_le hm' (by norm_num) _).2.symm
      filter_upwards [hbox, houter hm' hK' _ hK3] with y hy hy' hyd hy1
      by_cases hyb : y ∈ S.boxes
      exacts [hy hyb hyd hy1, hy' hyb hyd hy1]
  intro z hz
  by_contra hzX
  have hz₀ : z₀ ∈ A₀ := mem_connectedComponentIn <| by
    by_contra hn
    rw [show A₀ = ∅ from connectedComponentIn_eq_empty hn] at hz
    exact hz
  obtain ⟨w, hwA, hwX, hwcl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn X
    (closure (A₀ \ X)) hXc isClosed_closure
    (fun w hw => (em (w ∈ X)).imp id fun hwX => subset_closure ⟨hw, hwX⟩)
    ⟨z₀, hz₀, hmem hm rfl ⟨2, ⟨by linarith [((S.isSlideChart b).norm_ray_mem (m := m)).2.1],
      by norm_num⟩, rfl⟩⟩
    ⟨z, hz, subset_closure ⟨hz, hzX⟩⟩
  obtain ⟨y, ⟨hyA, hyX⟩, hy⟩ :=
    ((mem_closure_iff_frequently.1 hwcl).and_eventually (hXo w hwX)).exists
  exact hyX (hy (connectedComponentIn_subset _ _ hyA).1 (connectedComponentIn_subset _ _ hyA).2)

/-- Where an arc of the screen leaves the boxes, the near side is, off them, above the top arc. -/
theorem mem_above_of_notMem_farSide (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b) {x : N}
    (hx : x ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes) {w : N}
    (hw : w ∈ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) \
      S.screenArc F₂ φ' b m)
    (hwb : w ∉ S.boxes) (hwY : w ∉ S.farSide F₂ φ' b m) :
    w ∈ connectedComponentIn (connectedComponentIn (discSet P F.core F.disc)
        (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, S.top b)) \ S.topArc b m)
      (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 3 / 4)) := by
  have he := S.isSlideChart b
  obtain ⟨-, ht1, -⟩ := he.norm_ray_mem (m := m)
  simp only [chart_two, topArc_eq_component]
  set K := S.screenArc F₂ φ' b m
  set z₀ := S.chart b (slidRay 0 m (2, S.top b))
  set D := connectedComponentIn (discSet P F.core F.disc) z₀
  set A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) z₀
  set u₀ := S.chart b (slidRay 0 m (2, 3 / 4))
  set above := connectedComponentIn (D \ A₀) u₀
  set D₂ := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hrays : ∀ y ∈ A₀, (y ∈ K ∧ y ∉ S.boxes) ∨ ∃ (b' : S.Index) (m' t : ℝ), m' ∈ S.slopes b' ∧
      S.screenArc F₂ φ' b' m' = K ∧ (t, S.top b') ∈ slidStrip (S.shape b') m' ∧
      y = S.chart b' (slidRay 0 m' (t, S.top b')) := fun y hy => by
    refine (h.topArc_subset_rays hret hm (topArc_eq_component.ge hy)).imp id fun hy => ?_
    obtain ⟨b', hy⟩ := mem_iUnion.1 hy
    obtain ⟨m', hm', hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨hK', t, ht, rfl⟩ := mem_iUnion.1 hy
    exact ⟨b', m', t, hm', hK',
      ⟨ht, (S.top_mem_Ioo b').1.le, by linarith [(S.top_mem_Ioo b').2]⟩, rfl⟩
  -- the discs of the ray before and after
  have hD₂ := h.disc_mem_discs hm
  have hz₀st : ((2 : ℝ), S.top b) ∈ slidStrip (S.shape b) m :=
    ⟨⟨by linarith, by norm_num⟩, (S.top_mem_Ioo b).1.le, by linarith [(S.top_mem_Ioo b).2]⟩
  have hD : D ∈ F.discs := mem_image_of_mem _ (he.ray_mem_discSet hm hz₀st)
  have hGz₀ : G z₀ ∈ D₂ := by
    rw [(h.map_ray hm hz₀st)]
    exact h.point_mem_disc hm hz₀st
  have hback : ∀ w ∈ D₂, G.symm w ∈ D := fun w hw => by
    refine ((F₂.isPreconnected_of_mem_discs hD₂).image _
      G.symm.continuous.continuousOn).subset_connectedComponentIn
      ⟨G z₀, hGz₀, G.symm_apply_apply z₀⟩ ?_ (mem_image_of_mem _ hw)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', rfl⟩ := h.discSet_eq.le (F₂.subset_discSet hD₂ hy)
    rwa [G.symm_apply_apply]
  have hfix : ∀ w ∉ S.boxes, G.symm w = w := fun w hw => by
    conv_lhs => rw [← (h.eq_of_notMem_boxes hw).1]
    exact G.symm_apply_apply w
  obtain ⟨Z, hZ, hZsub, hZY, hcover, huZ⟩ := h.exists_near_side hret hm
  set B := S.point b m '' slidStrip (S.shape b) m
  have hBbox : B ⊆ S.boxes := image_subset_iff.2 fun q hq =>
    mem_iUnion.2 ⟨b, mem_image_of_mem _ (he.slidRay_mem hm hq).1⟩
  -- only the own strip of the near side comes from the old arc
  have hoff : ∀ w ∈ Z, w ∉ B → G.symm w ∈ D \ A₀ := fun w hw hwB => by
    refine ⟨hback w (hZsub hw).1, fun hA => ?_⟩
    rcases hrays _ hA with ⟨hK, hb⟩ | ⟨b', m', t, hm', hK', hst, heq⟩
    · refine (hZsub hw).2 ?_
      rw [← G.apply_symm_apply w, (h.eq_of_notMem_boxes hb).1]
      exact hK
    · obtain ⟨rfl, rfl⟩ := h.eq_of_screenArc_eq hm hx hm' hK'
      exact hwB ⟨_, hst, by rw [← (h.map_ray hm' hst), ← heq, G.apply_symm_apply]⟩
  -- the rays above the top are in the part above
  set U := Icc ‖S.shape b ⟨-m, 1⟩‖⁻¹ 3 ×ˢ Ioc (S.top b) 1
  have hUst : U ⊆ slidStrip (S.shape b) m := fun q hq =>
    ⟨hq.1, (S.top_mem_Ioo b).1.le.trans hq.2.1.le, hq.2.2⟩
  have habove : ∀ q ∈ U, S.chart b (slidRay 0 m q) ∈ above := fun q hq => by
    refine ((isPreconnected_Icc.prod isPreconnected_Ioc).image
      (fun q => S.chart b (slidRay 0 m q)) ((S.chart b).continuousOn.comp
        (continuous_slidRay continuous_zero m).continuousOn fun q hq =>
          he.box_subset (he.ray_mem hm (hUst hq)).1)).subset_connectedComponentIn
      ⟨(2, 3 / 4), ⟨⟨by linarith, by norm_num⟩, by linarith [(S.top_mem_Ioo b).2], by norm_num⟩,
        rfl⟩ ?_ (mem_image_of_mem _ hq)
    rintro _ ⟨p, hp, rfl⟩
    have hst := hUst hp
    refine ⟨?_, fun hA => ?_⟩
    · have := hback _ (h.point_mem_disc hm hst)
      rwa [← (h.map_ray hm hst), G.symm_apply_apply] at this
    · rcases hrays _ hA with ⟨-, hb⟩ | ⟨b', m', t, hm', hK', hst', heq⟩
      · exact hb (mem_iUnion.2 ⟨b, mem_image_of_mem _ (he.ray_mem hm hst).1⟩)
      · obtain ⟨rfl, rfl⟩ := h.eq_of_screenArc_eq hm hx hm' hK'
        exact hp.2.1.ne' (congrArg Prod.snd ((S.chart b').injOn
          (he.box_subset (he.ray_mem hm hst).1) (he.box_subset (he.ray_mem hm hst').1) heq))
  -- so the near side outside the strip lies in the part above
  set Q := {w | w ∈ B ∨ G.symm w ∈ above}
  have hA₀c : IsClosed A₀ := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (F.isCompact_discSet.isClosed.inter (isClosed_singleton.preimage
      hφ.contMDiff.continuous)) _
  have hloc : ∀ w ∈ Z, ∀ᶠ y in 𝓝[Z] w, (y ∈ Q ↔ w ∈ Q) := by
    have hBc : IsClosed B := ((isCompact_slidStrip _ _).image_of_continuousOn
      (S.continuousOn_point hm)).isClosed
    intro w hw
    have hnear : G.symm w ∈ D \ A₀ → ∀ᶠ y in 𝓝[Z] w,
        (G.symm y ∈ above ↔ G.symm w ∈ above) := fun hmem => by
      filter_upwards [nhdsWithin_le_nhds (G.symm.continuous.continuousAt.tendsto.eventually
        (Frame.eventually_mem_component_iff hD hA₀c (y := u₀) hmem)), self_mem_nhdsWithin]
        with y hy hyZ using hy (hback y (hZsub hyZ).1)
    by_cases hwB : w ∈ B
    · obtain ⟨q, hq, rfl⟩ := hwB
      simp only [show S.point b m q ∈ Q from .inl (mem_image_of_mem _ hq), iff_true]
      by_cases hqU : q ∈ U
      · have hmem : G.symm (S.point b m q) ∈ above := by
          rw [← (h.map_ray hm hq), G.symm_apply_apply]
          exact habove q hqU
        filter_upwards [hnear (connectedComponentIn_subset _ _ hmem)] with y hy
        exact .inr (hy.2 hmem)
      have hle : q.2 ≤ S.top b := not_lt.1 fun hlt => hqU ⟨hq.1, hlt, hq.2.2⟩
      have ht : q.1 < 2 := not_le.1 fun ht => by
        have hre := (S.re_slidRay_of_two_le hm ht q.2).2
        rw [← hre] at hle
        rcases hle.eq_or_lt with ha | ha
        · exact (hZsub hw).2 (h.topArc_mem_screenArc hm hq ha)
        · exact hZY.le_bot ⟨hw, (h.point_notMem_screen hret hm hq ha).2⟩
      filter_upwards [nhdsWithin_le_nhds (h.eventually_eq_point hm hq (by linarith)
        (by linarith [(S.top_mem_Ioo b).2]) univ_mem), self_mem_nhdsWithin] with y hy hyZ
      obtain ⟨q', hq', rfl⟩ := hy (F₂.subset_discSet hD₂ (hZsub hyZ).1)
      exact .inl (mem_image_of_mem _ hq'.1)
    · filter_upwards [hnear (hoff w hw hwB), nhdsWithin_le_nhds (hBc.isOpen_compl.mem_nhds hwB)]
        with y hy hyB
      exact or_congr (iff_of_false hyB hwB) hy
  have hZQ : ∀ w ∈ Z, w ∉ S.boxes → w ∈ above := fun w hw hwb => by
    have hQ : w ∈ Q := (hZ.induction₂' (fun u v => u ∈ Q ↔ v ∈ Q)
      (fun u hu => (hloc u hu).mono fun v hv => ⟨hv.symm, hv⟩) (fun u v w _ _ _ => Iff.trans)
      huZ hw).1 (.inl (mem_image_of_mem _ ⟨⟨by linarith, by norm_num⟩, by norm_num, by norm_num⟩))
    rcases hQ with hQ | hQ
    · exact absurd (hBbox hQ) hwb
    · rwa [hfix w hwb] at hQ
  exact hZQ w ((hcover hw).resolve_left hwY) hwb

/-- The sutures below the top arc lie on the far side, outside the boxes. -/
theorem belowTop_inter_sutures_subset (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b) {x : N}
    (hx : x ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes) :
    S.belowTop b m ∩ P.sutures ⊆ (S.farSide F₂ φ' b m ∩ P.sutures) \ S.boxes := by
  rintro w ⟨hwb', hws⟩
  have he := S.isSlideChart b
  simp only [belowTop, chart_two, Set.mem_sdiff, mem_union, not_or] at hwb'
  obtain ⟨hwD, -, hwabove⟩ := hwb'
  have hwd : w ∈ discSet P F.core F.disc := connectedComponentIn_subset _ _ hwD
  have hwb : w ∉ S.boxes := S.notMem_boxes_of_mem_sutures hwd hws
  have hst : ((2 : ℝ), S.top b) ∈ slidStrip (S.shape b) m :=
    ⟨⟨by linarith [(he.norm_ray_mem (m := m)).2.1], by norm_num⟩, (S.top_mem_Ioo b).1.le,
      by linarith [(S.top_mem_Ioo b).2]⟩
  have hwD₂ : w ∈
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) := by
    rw [← F₂.eq_of_mem_discs (h.disc_mem_discs hm) (h.point_mem_disc hm hst)]
    refine (isPreconnected_connectedComponentIn.image _
      G.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (he.ray_mem_discSet hm hst), h.map_ray hm hst⟩ ?_
      ⟨w, hwD, (h.eq_of_notMem_boxes hwb).1⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h.discSet_eq.ge ⟨y, connectedComponentIn_subset _ _ hy, rfl⟩
  have hwK : w ∉ S.screenArc F₂ φ' b m := fun hK => h.isTransversal.off_sutures w
    (connectedComponentIn_subset _ _ hK).1 hws (connectedComponentIn_subset _ _ hK).2
  refine ⟨⟨?_, hws⟩, hwb⟩
  by_contra hY
  exact hwabove (by
    simpa only [chart_two] using h.mem_above_of_notMem_farSide hret hφ hm hx ⟨hwD₂, hwK⟩ hwb hY)

/-- At a ray whose top arc reaches the edge the arc of the screen has an end outside the boxes;
beyond it lie at least the sutures to be crossed, and it faces the body only if the box does. -/
theorem base_ray (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b)
    (hreach : (S.topArc b m ∩ P.edge).Nonempty)
    (hcount : (S.cuts b).card ≤ (S.belowTop b m ∩ P.sutures).ncard)
    (hends : ∀ r₀ ∈ S.topArc b m ∩ P.edge, (∃ᶠ w in 𝓝 r₀,
      w ∈ connectedComponentIn (connectedComponentIn (discSet P F.core F.disc)
          (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, S.top b)) \ S.topArc b m)
        (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 3 / 4)) ∧ 0 < P.sign r₀ * (φ w).im) →
      S.FacesBody b) :
    ((S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes).Nonempty ∧
      (S.cuts b).card ≤ ((S.farSide F₂ φ' b m ∩ P.sutures) \ S.boxes).ncard ∧
      ∀ q ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes,
        (∃ᶠ z in 𝓝 q, z ∈ F₂.body (S.screen F₂ φ') ∧ 0 < P.sign q * (φ' z).im) →
          S.FacesBody b := by
  obtain ⟨e, heA, hee⟩ := hreach
  have he₀ : e ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes := by
    rcases h.topArc_subset_rays hret hm heA with ⟨heK, heb⟩ | he'
    · exact ⟨⟨heK, hee⟩, heb⟩
    obtain ⟨b', he'⟩ := mem_iUnion.1 he'
    obtain ⟨m', hm', he'⟩ := mem_iUnion₂.1 he'
    obtain ⟨-, t, ht, rfl⟩ := mem_iUnion.1 he'
    have hb' := S.isSlideChart b'
    have hst : (t, S.top b') ∈ slidStrip (S.shape b') m' :=
      ⟨ht, (S.top_mem_Ioo b').1.le, by linarith [(S.top_mem_Ioo b').2]⟩
    exact absurd ((hb'.isLevelChart.eq_zero_iff _
      (hb'.box_subset (hb'.ray_mem hm' hst).1)).1 hee) (S.top_mem_Ioo b').1.ne'
  refine ⟨⟨e, he₀⟩, hcount.trans (ncard_le_ncard (h.belowTop_inter_sutures_subset hret hφ hm he₀)
    (F₂.finite_discSet_inter_sutures.subset
      fun x hx => ⟨(connectedComponentIn_subset _ _ hx.1.1).1, hx.1.2⟩)), fun q hq hfr => ?_⟩
  obtain rfl : q = e := by
    obtain ⟨t, -, -, -, ht⟩ := h.exists_end hm
    rcases h.screenArc_inter_edge_eq hm ht he₀ ▸ hq.1 with hq' | hq'
    · exact absurd (hq' ▸ ht.2) hq.2
    · exact hq'
  obtain ⟨hqd, hq1⟩ := connectedComponentIn_subset _ _ hq.1.1
  refine hends q ⟨heA, hee⟩ ((hfr.and_eventually
    ((eventually_mem_set.2 ((isClosed_boxes (S := S)).1.isOpen_compl.mem_nhds hq.2)).and
      ((h.eventuallyEq q ⟨hqd.1.1, hq1⟩ (.inl hqd)).and (F₂.eventually_mem_of_mem_discs
        (h.disc_mem_discs hm) (h.screenArc_subset hm hq.1.1))))).mono ?_)
  rintro z ⟨⟨hzB, hzpos⟩, hzb, hzeq, hzD⟩
  rw [← hzeq]
  have hzK : z ∉ S.screenArc F₂ φ' b m := fun hK =>
    hzB.1.2 (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hK⟩⟩)
  exact ⟨h.mem_above_of_notMem_farSide hret hφ hm he₀ ⟨hzD hzB.1.1, hzK⟩ hzb fun hY =>
    (h.disjoint_body_farSide hret hm).le_bot ⟨hzB, hY⟩, hzpos⟩

end IsSlid

end Frame.Slides

end Canon.Sutured

end
