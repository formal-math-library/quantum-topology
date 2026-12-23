import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels

/-!
# The rays before the slides

In the box of a slide the discs before are the rays, on which the sheet beside the core is the
segments at the levels. The translations carry the rays to the strips and fix the rest of the
discs.

## Main results

* `Canon.Sutured.Frame.IsSlideChart.exists_eq_ray`
* `Canon.Sutured.Frame.IsSlideChart.eventually_mem_segment`
* `Canon.Sutured.Frame.Slides.IsSlid.map_ray`
* `Canon.Sutured.Frame.Slides.IsSlid.eventually_fixed`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

namespace Frame.IsSlideChart

variable {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ} {M Lv C : Finset ℝ}
  {top r : ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) N}
  (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f) {m : ℝ}
include he

/-- The rays off the open core lie in the box, left of the axis. -/
theorem ray_mem (hm : m ∈ M) {q : ℝ × ℝ} (hq : q ∈ slidStrip A m) :
    slidRay 0 m q ∈ slideBox Λ ∧ (slidRay 0 m q).1.re < 0 := by
  obtain ⟨ht, hx⟩ := hq
  obtain ⟨h0, -, -⟩ := he.norm_ray_mem (m := m)
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  have hre : (slidRay 0 m q).1.re = -m * q.1 := by simp [slidRay]
  rw [hre]
  have ht0 : 0 < q.1 := h0.trans_le ht.1
  refine ⟨⟨?_, abs_le.2 ⟨by show -3 ≤ q.1; linarith, ht.2⟩,
    abs_le.2 ⟨by show -1 ≤ q.2; linarith [hx.1], hx.2⟩⟩, by nlinarith⟩
  rw [hre, abs_le]
  constructor <;> nlinarith [ht.2]

/-- The rays off the open core lie in the discs. -/
theorem ray_mem_discSet (hm : m ∈ M) {q : ℝ × ℝ} (hq : q ∈ slidStrip A m) :
    f (slidRay 0 m q) ∈ discSet P F.core F.disc := by
  obtain ⟨hpos, -, -⟩ := he.norm_ray_mem (m := m)
  have h0 : 0 < q.1 := hpos.trans_le hq.1.1
  refine (he.disc_iff _ (he.ray_mem hm hq).1 hq.2.1).2 ⟨?_, h0, m, hm, by simp [slidRay]⟩
  rw [show (slidRay 0 m q).1 = q.1 • (⟨-m, 1⟩ : ℂ) from
    Complex.ext (by simp [slidRay]; ring) (by simp [slidRay]), map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos h0]
  exact (inv_le_iff_one_le_mul₀ (inv_pos.1 hpos)).1 hq.1.1

/-- In the box the discs are the rays. -/
theorem exists_eq_ray {p : ℂ × ℝ} (hp : p ∈ slideBox Λ) (h0 : 0 ≤ p.2)
    (hd : f p ∈ discSet P F.core F.disc) :
    ∃ m ∈ M, (p.1.im, p.2) ∈ slidStrip A m ∧ slidRay 0 m (p.1.im, p.2) = p := by
  obtain ⟨hn, ht, m, hm, hre⟩ := (he.disc_iff p hp h0).1 hd
  refine ⟨m, hm, ⟨⟨?_, (abs_le.1 hp.2.1).2⟩, h0, (abs_le.1 hp.2.2).2⟩,
    Prod.ext (Complex.ext (by simp [slidRay, hre]) rfl) rfl⟩
  obtain ⟨hpos, -, -⟩ := he.norm_ray_mem (m := m)
  rw [show p.1 = p.1.im • (⟨-m, 1⟩ : ℂ) from Complex.ext (by simp [hre]; ring) (by simp),
    map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
  exact (inv_le_iff_one_le_mul₀ (inv_pos.1 hpos)).2 hn

/-- The segment of a ray at a level lies in one component of the sheet on the discs. -/
theorem ray_mem_component (hm : m ∈ M) {x : ℝ} (hx : x ∈ Lv) {t t' : ℝ}
    (ht : t ∈ Icc ‖A ⟨-m, 1⟩‖⁻¹ 3) (ht' : t' ∈ Icc ‖A ⟨-m, 1⟩‖⁻¹ 3) :
    f (slidRay 0 m (t', x)) ∈
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (f (slidRay 0 m (t, x))) := by
  obtain ⟨hx0, hxt, htop⟩ := he.top_mem.2 x hx
  have hst : ∀ u ∈ Icc ‖A ⟨-m, 1⟩‖⁻¹ 3, (u, x) ∈ slidStrip A m := fun u hu =>
    ⟨hu, hx0.le, by linarith⟩
  refine ((isPreconnected_Icc.image (fun u => f (slidRay 0 m (u, x))) (f.continuousOn.comp
    ((continuous_slidRay continuous_zero m).comp (by fun_prop)).continuousOn fun u hu =>
      he.box_subset (he.ray_mem hm (hst u hu)).1)).subset_connectedComponentIn
        (mem_image_of_mem _ ht) ?_) (mem_image_of_mem _ ht')
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨hbox, hneg⟩ := he.ray_mem hm (hst u hu)
  exact ⟨he.ray_mem_discSet hm (hst u hu), (he.sheet_iff _ hbox hx0.le).2
    ((he.levels x (hst u hu).2 _ ⟨(abs_le.1 hbox.1).1, hneg.le.trans zero_le_one⟩).2 hx)⟩

/-- The box is a neighbourhood of the points of a ray before its ends. -/
theorem slideBox_mem_nhds_ray (hm : m ∈ M) {t x : ℝ} (hq : (t, x) ∈ slidStrip A m) (ht : t < 3)
    (hx : x < 1) : slideBox Λ ∈ 𝓝 (slidRay 0 m (t, x)) := by
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  have ht0 : 0 < t := (he.norm_ray_mem (m := m)).1.trans_le hq.1.1
  refine mem_of_superset (IsOpen.mem_nhds (s := {p : ℂ × ℝ | |p.1.re| < Λ} ∩
    ({p | |p.1.im| < 3} ∩ {p | |p.2| < 1}))
    ((isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))
    ⟨show |(slidRay 0 m (t, x)).1.re| < Λ from abs_lt.2 ⟨?_, ?_⟩,
      show |t| < 3 by rw [abs_of_pos ht0]; exact ht,
      show |x| < 1 by rw [abs_of_nonneg hq.2.1]; exact hx⟩)
    fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · simp [slidRay]; nlinarith
  · simp [slidRay]; nlinarith

/-- Near the top segment of a ray the sheet on the discs in the box is that segment. -/
theorem eventually_mem_segment (hm : m ∈ M) {t : ℝ} (hq : (t, top) ∈ slidStrip A m) :
    ∀ᶠ p in 𝓝 (slidRay 0 m (t, top)), p ∈ slideBox Λ → f p ∈ discSet P F.core F.disc →
      φ (f p) = 1 → p.1.im ∈ Icc ‖A ⟨-m, 1⟩‖⁻¹ 3 ∧ slidRay 0 m (p.1.im, top) = p := by
  have ht0 : 0 < t := (he.norm_ray_mem (m := m)).1.trans_le hq.1.1
  have hslope : ∀ᶠ p in 𝓝 (slidRay 0 m (t, top)), ∀ s ∈ M, s ≠ m → p.1.re ≠ -s * p.1.im := by
    refine (eventually_all_finset _).2 fun s _ => ?_
    by_cases hs : s = m
    · exact .of_forall fun _ h => absurd hs h
    have hc : Continuous fun p : ℂ × ℝ => p.1.re - -s * p.1.im := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (show _ - _ ≠ (0 : ℝ) by
      rw [show (slidRay 0 m (t, top)).1.re - -s * (slidRay 0 m (t, top)).1.im = (s - m) * t by
        simp [slidRay]; ring]
      exact mul_ne_zero (sub_ne_zero.2 hs) ht0.ne')] with p hp _ heq
    exact hp (sub_eq_zero.2 heq)
  have hlevel : ∀ᶠ p in 𝓝 (slidRay 0 m (t, top)), ∀ x ∈ Lv, x ≠ top → (p : ℂ × ℝ).2 ≠ x := by
    refine (eventually_all_finset _).2 fun x _ => ?_
    by_cases hx : x = top
    · exact .of_forall fun _ h => absurd hx h
    filter_upwards [continuous_snd.continuousAt.eventually_ne
      (show (slidRay 0 m (t, top)).2 ≠ x from Ne.symm hx)] with p hp _ using hp
  filter_upwards [hslope, hlevel] with p hps hpl hp hpd hp1
  have hp0 := (he.nonneg_iff hp).1 hpd.1.1
  obtain ⟨s, hs, hst, heq⟩ := he.exists_eq_ray hp hp0 hpd
  obtain rfl : s = m := by_contra fun hne => hps s hs hne (by
    conv_lhs => rw [← heq]
    simp [slidRay])
  have hneg := (he.ray_mem hm hst).2
  rw [heq] at hneg
  have hlev := (he.levels p.2 ⟨hp0, (abs_le.1 hp.2.2).2⟩ p.1.re
    ⟨(abs_le.1 hp.1).1, hneg.le.trans zero_le_one⟩).1 ((he.sheet_iff p hp hp0).1 hp1)
  have hx : p.2 = top := by_contra fun hne => hpl _ hlev hne rfl
  exact ⟨hst.1, by rw [← hx, heq]⟩

end Frame.IsSlideChart

namespace Frame.Slides

variable {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ} {q : ℝ × ℝ}

/-- The boxes of slides are closed. -/
theorem isClosed_boxes [T2Space N] :
    IsClosed S.boxes ∧ ∀ b, IsClosed (S.chart b '' slideBox (S.len b)) := by
  suffices ∀ b, IsClosed (S.chart b '' slideBox (S.len b)) from
    ⟨isClosed_iUnion_of_finite this, this⟩
  refine fun b => (IsCompact.image_of_continuousOn ?_
    ((S.chart b).continuousOn.mono (S.isSlideChart b).box_subset)).isClosed
  convert ((isCompact_Icc (a := -S.len b) (b := S.len b)).reProdIm
    (isCompact_Icc (a := (-3 : ℝ)) (b := 3))).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
  ext p
  simp only [slideBox, mem_ofPred_eq, mem_prod, Complex.mem_reProdIm, mem_Icc, abs_le, and_assoc]

/-- A point of a strip has one slope and one pair of parameters. -/
theorem eq_of_point_eq {b' : S.Index} {m' : ℝ} {q' : ℝ × ℝ} (hm : m ∈ S.slopes b)
    (hq : q ∈ slidStrip (S.shape b) m) (hm' : m' ∈ S.slopes b')
    (hq' : q' ∈ slidStrip (S.shape b') m') (he : S.point b m q = S.point b' m' q') :
    b = b' ∧ m = m' ∧ q = q' := by
  have hb : b = b' := by
    by_contra hne
    exact disjoint_left.1 (S.pairwise_disjoint hne)
      (mem_image_of_mem _ ((S.isSlideChart b).slidRay_mem hm hq).1)
      ((show S.chart b (slidRay (S.shift b) m q) = S.chart b' (slidRay (S.shift b') m' q') from he)
        ▸ mem_image_of_mem _ ((S.isSlideChart b').slidRay_mem hm' hq').1)
  subst hb
  have hch := S.isSlideChart b
  have h := (S.chart b).injOn (hch.box_subset (hch.slidRay_mem hm hq).1)
    (hch.box_subset (hch.slidRay_mem hm' hq').1) he
  obtain ⟨t, x⟩ := q
  obtain ⟨t', x'⟩ := q'
  obtain rfl : x = x' := congrArg Prod.snd h
  obtain rfl : t = t' := congrArg (fun p : ℂ × ℝ => p.1.im) h
  have ht : 0 < t := hch.norm_ray_mem.1.trans_le hq.1.1
  have hre := congrArg (fun p : ℂ × ℝ => p.1.re) h
  simp only [slidRay] at hre
  exact ⟨rfl, mul_right_cancel₀ ht.ne' (by linarith), rfl⟩

/-- Near a point of a box the other boxes are absent. -/
theorem eventually_notMem_box [T2Space N] {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) :
    ∀ᶠ y in 𝓝 (S.chart b p), ∀ b', b' ≠ b → y ∉ S.chart b' '' slideBox (S.len b') := by
  refine eventually_all.2 fun b' => ?_
  by_cases hb : b' = b
  · exact .of_forall fun _ hne => absurd hb hne
  filter_upwards [((isClosed_boxes (S := S)).2 b').isOpen_compl.mem_nhds fun hmem =>
    (S.pairwise_disjoint hb).le_bot ⟨hmem, mem_image_of_mem _ hp⟩] with y hy _ using hy

/-- The sutures on the discs before the slides are outside the boxes. -/
theorem notMem_boxes_of_mem_sutures (S : F.Slides φ) {w : N}
    (hwd : w ∈ discSet P F.core F.disc) (hws : w ∈ P.sutures) : w ∉ S.boxes := fun hb => by
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hb
  have he := S.isSlideChart b
  have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 hws.1
  obtain ⟨m, hm, hst, heq⟩ := he.exists_eq_ray hp hp0.ge hwd
  have hneg := (he.ray_mem hm hst).2
  rw [heq] at hneg
  linarith [(he.sutures_between _ ((he.suture_iff p hp hp0).1 hws.2)).1]

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- A fixed point lies in the discs as it did before. -/
theorem mem_discSet_iff_of_fixed {x : N} (hx : G x = x) :
    x ∈ discSet P F₂.core F₂.disc ↔ x ∈ discSet P F.core F.disc := by
  rw [h.discSet_eq]
  refine ⟨fun ⟨w, hw, hwx⟩ => ?_, fun hd => ⟨x, hd, hx⟩⟩
  rwa [← G.injective (hwx.trans hx.symm)]

/-- Outside the boxes the translations fix the points, so the discs are those from before. -/
theorem eq_of_notMem_boxes {x : N} (hx : x ∉ S.boxes) :
    G x = x ∧ (x ∈ discSet P F₂.core F₂.disc ↔ x ∈ discSet P F.core F.disc) :=
  have hGx := h.fix_outside x fun b hb => hx (mem_iUnion.2 ⟨b, hb⟩)
  ⟨hGx, h.mem_discSet_iff_of_fixed hGx⟩

/-- The translations carry the rays to the strips. -/
theorem map_ray (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    G (S.chart b (slidRay 0 m q)) = S.point b m q := by
  have he := S.isSlideChart b
  obtain ⟨t, x⟩ := q
  obtain ⟨hbox, hneg⟩ := he.ray_mem hm hq
  obtain ⟨-, hfar, hform⟩ := h.chart_map b _ hbox
  rcases le_total 2 t with ht | ht
  · rw [hfar (.inl (ht.trans (le_abs_self t))), point, slidRay_of_two_le ht, slidRay_of_two_le ht]
  · obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
    have h0 : 0 < t := he.norm_ray_mem.1.trans_le hq.1.1
    rw [hform hq.2.1
      (show -(S.len b / 2) ≤ (slidRay 0 m (t, x)).1.re by simp [slidRay]; nlinarith)
      (hneg.le.trans (by norm_num)) (show -1 ≤ t by linarith), point]
    exact congrArg (S.chart b)
      (Prod.ext (Complex.ext (by simp [slidRay]) (by simp [slidRay])) rfl)

/-- Near the far end of a ray the translations fix the points. -/
theorem eventually_fixed [T2Space N] (hm : m ∈ S.slopes b) {x : ℝ}
    (hq : ((3 : ℝ), x) ∈ slidStrip (S.shape b) m) :
    ∀ᶠ y in 𝓝 (S.point b m (3, x)), G y = y := by
  have he := S.isSlideChart b
  have hbox := (he.slidRay_mem hm hq).1
  have hsrc := he.box_subset hbox
  have hother := ((S.chart b).continuousAt hsrc).tendsto.eventually
    (eventually_notMem_box hbox)
  have him : ∀ᶠ p in 𝓝 (slidRay (S.shift b) m (3, x)), 2 < (p : ℂ × ℝ).1.im :=
    (Complex.continuous_im.comp continuous_fst).continuousAt.eventually_const_lt
      (show (2 : ℝ) < 3 by norm_num)
  rw [point, ← (S.chart b).map_nhds_eq hsrc, eventually_map]
  filter_upwards [hother, him, (S.chart b).open_source.mem_nhds hsrc] with p hpo hp2 hps
  by_cases hpb : S.chart b p ∈ S.boxes
  · obtain ⟨b', p', hp', hpp⟩ := mem_iUnion.1 hpb
    obtain rfl : b' = b := by_contra fun hne => hpo b' hne ⟨p', hp', hpp⟩
    obtain rfl := (S.chart b').injOn (he.box_subset hp') hps hpp
    exact (h.chart_map b' _ hp').2.1 (.inl (hp2.le.trans (le_abs_self _)))
  · exact (h.eq_of_notMem_boxes hpb).1

end IsSlid

end Frame.Slides

end Canon.Sutured

end
