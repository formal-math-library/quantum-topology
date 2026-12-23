import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.CleanEnds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs

/-!
# Straight sides of clean half discs after the slides

The straight side of a clean half disc of the slid frame that passes no level at `t = 5/2` lies in
one inner strip right of the fingers or misses the boxes. In either case the half disc avoids the
cores and discs of the frame from before, except in the second for its straight side: a point near
a finger would be joined in it to a segment at `t = 5/2`. So it is copied from the base or is one
of the frame from before.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.not_near_finger`
* `Canon.Sutured.Frame.Slides.IsSlid.disjoint_boxes_or_strip`
* `Canon.Sutured.Frame.Slides.IsSlid.halfDisc_copy_or_literal`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_level_mem_or_copy_of_halfDisc`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A connected set lies in a closed one that it meets and that is open in it. -/
theorem subset_of_eventually_mem {T Q K : Set N} (hT : IsPreconnected T) (hTQ : T ⊆ Q)
    (hK : IsClosed K) (hne : (T ∩ K).Nonempty)
    (hev : ∀ x ∈ T, x ∈ K → ∀ᶠ y in 𝓝 x, y ∈ Q → y ∈ K) : T ⊆ K := by
  intro t ht
  by_contra htK
  obtain ⟨z, hzT, hzu, hzv⟩ := hT (interior {y | y ∈ Q → y ∈ K}) Kᶜ isOpen_interior hK.isOpen_compl
    (fun y hy => (em (y ∈ K)).imp (fun h => mem_interior_iff_mem_nhds.2 (hev y hy h)) id)
    (hne.imp fun y hy => ⟨hy.1, mem_interior_iff_mem_nhds.2 (hev y hy.1 hy.2)⟩) ⟨t, ht, htK⟩
  exact hzv (interior_subset (s := {y | y ∈ Q → y ∈ K}) hzu (hTQ hzT))

/-- The upper half circle by angles. -/
theorem upper_semicircle_eq_image : {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} =
    (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Icc 0 Real.pi := by
  ext w
  refine ⟨fun ⟨hw, him⟩ => ⟨Complex.arg w, ⟨Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi w⟩, ?_⟩,
    ?_⟩
  · simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨Complex.norm_exp_ofReal_mul_I θ, by
      simpa [Complex.exp_ofReal_mul_I_im] using Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The image of the upper half circle by a disc map is connected. -/
theorem isPreconnected_image_upper {f : ℂ → N} (hf : IsDiscMap f) :
    IsPreconnected (f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) := by
  refine IsPreconnected.image ?_ _
    (hf.continuousOn.mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le)
  rw [upper_semicircle_eq_image]
  exact isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))

namespace Frame.Slides

variable {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

/-- On or above the edge a point of a box has `0 ≤ x`. -/
theorem snd_nonneg_of_height {b : S.Index} {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b))
    (h : 0 ≤ P.height (S.chart b p)) : 0 ≤ p.2 := by
  have he := S.isSlideChart b
  refine not_lt.1 fun hlt => ?_
  rcases h.eq_or_lt with h' | h'
  · exact hlt.ne ((he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 h'.symm)
  · exact hlt.not_gt ((he.isLevelChart.pos_iff _ (he.box_subset hp)).1 h')

/-- The cores and discs from before are, in a box, left of `re = 1`. -/
private theorem re_le_one {b : S.Index} {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) (h0 : 0 ≤ p.2)
    (hF : (∃ i, 0 ≤ F.core i (S.chart b p)) ∨ S.chart b p ∈ discSet P F.core F.disc) :
    p.1.re ≤ 1 := by
  have he := S.isSlideChart b
  rcases hF with ⟨i, hi⟩ | hd
  · by_cases hib : i = S.core b
    · subst hib
      have h1 := (abs_lt.1 (he.core_small _ ((he.core_iff p hp h0).1.1 hi)).1).2
      linarith
    · exact absurd hi (he.core_neg i hib p hp h0).not_ge
  · obtain ⟨-, ht, m, hm, hre⟩ := (he.disc_iff p hp h0).1 hd
    nlinarith [(he.slopes m hm).1]

/-- The point of the segment at `t = 5/2` in coordinates. -/
private theorem point_five_halves (b : S.Index) (n x : ℝ) :
    S.point b n (5 / 2, x) = S.chart b (⟨-n * (5 / 2), 5 / 2⟩, x) := by
  rw [point, slidRay_of_two_le (by norm_num)]

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ)
include h

/-- Outside the boxes the discs from before are the discs afterwards. -/
theorem mem_discSet_iff {x : N} (hx : x ∉ S.boxes) :
    x ∈ discSet P F.core F.disc ↔ x ∈ discSet P F₂.core F₂.disc := by
  have hfix : G x = x := h.fix_outside x fun b hb => hx (mem_iUnion.2 ⟨b, hb⟩)
  rw [h.discSet_eq]
  exact ⟨fun hd => ⟨x, hd, hfix⟩, fun ⟨y, hy, he⟩ => by rwa [← G.injective (he.trans hfix.symm)]⟩

/-- A closed set in `Q` that avoids the cores afterwards, that meets the discs afterwards in `U`
and is open in `Q` off `U` avoids the cores from before, and meets their discs only in `U`, if
the points of `U` in boxes before `t = 3` are right of `re = 1` and the slabs left of it stay in
`Q`. -/
theorem not_near_finger (hslopes : ∀ b, (S.slopes b).Nonempty) {K U Q : Set N}
    (hK : IsClosed K) (hside : ∀ x ∈ K, 0 ≤ P.height x)
    (hneg : ∀ x ∈ K, ∀ i, F₂.core i x < 0)
    (hKU : K ∩ discSet P F₂.core F₂.disc ⊆ U)
    (hfar : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → |p.1.im| < 3 → S.chart b p ∈ U →
      1 < p.1.re)
    (hev : ∀ x ∈ K, x ∉ U → x ∈ Q → ∀ᶠ y in 𝓝 x, y ∈ Q → y ∈ K)
    (hQ : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → p.1.re ≤ 1 → S.chart b p ∈ K →
      ∀ q ∈ slideBox (S.len b), q.2 = p.2 → q.1.re ≤ 1 → S.chart b q ∈ Q) :
    (∀ x ∈ K, ∀ i, F.core i x < 0) ∧ K ∩ discSet P F.core F.disc ⊆ U := by
  have hright : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → |p.1.im| < 3 → S.chart b p ∈ K →
      1 < p.1.re := by
    intro b p hp h0 him hpK
    by_contra! hre
    have he := S.isSlideChart b
    obtain ⟨n, hn⟩ := hslopes b
    have hstrip : ((5 / 2 : ℝ), p.2) ∈ slidStrip (S.shape b) n :=
      S.mem_slidStrip ⟨h0, (abs_le.1 hp.2.2).2⟩
    have hwp := (he.slidRay_mem hn hstrip).1
    rw [slidRay_of_two_le (by norm_num)] at hwp
    set w : ℂ := ⟨-n * (5 / 2), 5 / 2⟩
    have hw1 : w.re ≤ 1 := by
      show -n * (5 / 2) ≤ 1
      nlinarith [(he.slopes n hn).1]
    set T : Set N := (fun z => S.chart b (z, p.2)) '' segment ℝ p.1 w
    have hseg : ∀ z ∈ segment ℝ p.1 w,
        (z, p.2) ∈ slideBox (S.len b) ∧ z.re ≤ 1 ∧ |z.im| < 3 := by
      have hc : Convex ℝ (({z : ℂ | z.re ≤ 1} ∩ Complex.re ⁻¹' Icc (-S.len b) (S.len b)) ∩
          Complex.im ⁻¹' Ioo (-3) 3) :=
        ((convex_halfSpace_re_le 1).inter
          ((convex_Icc _ _).linear_preimage Complex.reLm)).inter
          ((convex_Ioo _ _).linear_preimage Complex.imLm)
      intro z hz
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hc.segment_subset ⟨⟨hre, abs_le.1 hp.1⟩, abs_lt.1 him⟩
        ⟨⟨hw1, abs_le.1 hwp.1⟩, show (5 / 2 : ℝ) ∈ Ioo (-3) 3 by norm_num⟩ hz
      exact ⟨⟨abs_le.2 hz2, (abs_lt.2 hz3).le, hp.2.2⟩, hz1, abs_lt.2 hz3⟩
    have hT : IsPreconnected T := (convex_segment _ _).isPreconnected.image _
      ((S.chart b).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => he.box_subset (hseg z hz).1)
    have hTQ : T ⊆ Q := by
      rintro _ ⟨z, hz, rfl⟩
      exact hQ b p hp h0 hre hpK _ (hseg z hz).1 rfl (hseg z hz).2.1
    have hTU : ∀ x ∈ T, x ∉ U := by
      rintro _ ⟨z, hz, rfl⟩ hxU
      exact (hseg z hz).2.1.not_gt (hfar b _ (hseg z hz).1 h0 (hseg z hz).2.2 hxU)
    have hstart : S.chart b p ∈ T := ⟨p.1, left_mem_segment ℝ p.1 w, rfl⟩
    have hend : S.chart b (w, p.2) ∈ T := ⟨w, right_mem_segment ℝ p.1 w, rfl⟩
    have hTK := subset_of_eventually_mem hT hTQ hK ⟨_, hstart, hpK⟩
      fun x hx hxK => hev x hxK (hTU x hx) (hTQ hx)
    refine hTU _ hend (hKU ⟨hTK hend, ?_⟩)
    rw [← point_five_halves]
    exact h.point_mem hn hstrip
  refine ⟨fun x hx i => ?_, fun x hx => ?_⟩
  · by_cases hxb : x ∈ S.boxes
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hxb
      have h0 := snd_nonneg_of_height hp (hside _ hx)
      refine not_le.1 fun hi => (re_le_one hp h0 (.inl ⟨i, hi⟩)).not_gt (hright b p hp h0 ?_ hx)
      have he := S.isSlideChart b
      obtain rfl : i = S.core b := by_contra fun hne => (he.core_neg i hne p hp h0).not_ge hi
      linarith [(he.core_small _ ((he.core_iff p hp h0).1.1 hi)).2]
    · obtain ⟨k, rfl⟩ := σ.surjective i
      have hfix : G x = x := h.fix_outside x fun b hb => hxb (mem_iUnion.2 ⟨b, hb⟩)
      have := hneg x hx k
      have hsymm : G.symm x = x := by conv_lhs => rw [← hfix, G.symm_apply_apply]
      rwa [h.core_eq, hsymm] at this
  · obtain ⟨hxK, hxd⟩ := hx
    by_cases hxb : x ∈ S.boxes
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hxb
      have h0 := snd_nonneg_of_height hp (hside _ hxK)
      rcases lt_or_ge |p.1.im| 3 with him | him
      · exact absurd (re_le_one hp h0 (.inr hxd)) (hright b p hp h0 him hxK).not_ge
      -- at the far end of a ray the slide fixes
      refine hKU ⟨hxK, h.discSet_eq.ge ⟨_, hxd, ?_⟩⟩
      exact (h.chart_map b p hp).2.1 (.inl (by linarith))
    · exact hKU ⟨hxK, (h.mem_discSet_iff hxb).1 hxd⟩

variable [T2Space N]

/-- A connected part of the discs afterwards below `x = 1` whose points in boxes are right of
`re = 1` misses the boxes or lies in one inner strip. -/
theorem disjoint_boxes_or_strip {U : Set N} (hU : IsPreconnected U)
    (hUd : U ⊆ discSet P F₂.core F₂.disc)
    (hfar : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → S.chart b p ∈ U → 1 < p.1.re)
    (hlow : ∀ b, ∀ m ∈ S.slopes b, ∀ q ∈ slidStrip (S.shape b) m, S.point b m q ∈ U → q.2 < 1) :
    Disjoint U S.boxes ∨ ∃ b, ∃ m ∈ S.slopes b, U ⊆ S.point b m ''
      {q ∈ slidStrip (S.shape b) m | 1 < (slidRay (S.shift b) m q).1.re} := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨z, hzU, hzb⟩ := not_disjoint_iff.1 hne
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hzb
  have h0 := snd_nonneg_of_height hp (hUd hzU).1.1
  obtain ⟨m, hm, hq, hpq⟩ := h.exists_eq_point hp h0 (hUd hzU)
  have hright : ∀ q ∈ slidStrip (S.shape b) m, S.point b m q ∈ U →
      1 < (slidRay (S.shift b) m q).1.re ∧ q.1 < 2 := fun q hq hqU => by
    obtain ⟨hbox, -⟩ := (S.isSlideChart b).slidRay_mem hm hq
    have h1 := hfar b _ hbox hq.2.1 hqU
    refine ⟨h1, not_le.1 fun h2 => ?_⟩
    have := (S.re_slidRay_of_two_le hm h2 q.2).1
    linarith
  set W := S.point b m '' {q ∈ slidStrip (S.shape b) m | q.1 ≤ 5 / 2}
  have hWc : IsClosed W :=
    (((isCompact_slidStrip _ _).inter_right (isClosed_le continuous_fst continuous_const)
      ).image_of_continuousOn ((S.continuousOn_point hm).mono inter_subset_left)).isClosed
  have hzW : S.chart b p ∈ W := by
    refine ⟨(p.1.im, p.2), ⟨hq, ?_⟩, congrArg (S.chart b) hpq⟩
    have := (hright _ hq (show S.chart b _ ∈ U by rwa [hpq])).2
    show p.1.im ≤ 5 / 2
    linarith
  have hUW : U ⊆ W := by
    refine subset_of_eventually_mem hU subset_rfl hWc ⟨_, hzU, hzW⟩ ?_
    rintro _ hxU ⟨q, ⟨hqs, -⟩, rfl⟩
    have ht := (hright q hqs hxU).2
    filter_upwards [h.eventually_eq_point hm hqs (by linarith) (hlow b m hm q hqs hxU)
      ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show q ∈ {v : ℝ × ℝ | v.1 < 2} from ht))] with y hy hyU
    obtain ⟨v, ⟨hv, (hv2 : v.1 < 2)⟩, rfl⟩ := hy (hUd hyU)
    exact ⟨v, ⟨hv, by linarith⟩, rfl⟩
  refine ⟨b, m, hm, fun x hx => ?_⟩
  obtain ⟨q, ⟨hqs, -⟩, rfl⟩ := hUW hx
  exact ⟨q, ⟨hqs, (hright q hqs hx).1⟩, rfl⟩

/-- **The straight side of a clean half disc of the slid frame** that passes no level at
`t = 5/2` is in one copy, and the half disc avoids the discs and cores from before; or the half disc
is one of the frame from before. -/
theorem halfDisc_copy_or_literal (hslopes : ∀ b, (S.slopes b).Nonempty) {D : Set N} {s : ℝ}
    {f : ℂ → N} (hf : F₂.IsHalfDisc φ D s f)
    (hno : ∀ b, ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      S.point b m (5 / 2, l) ∉ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    (∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
      ((∃ D', F.IsHalfDisc φ D' s f) ∨ Disjoint (f '' closedBall 0 1) (discSet P F.core F.disc) ∧
        ∃ b, ∃ m ∈ S.slopes b, f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.point b m ''
          {q ∈ slidStrip (S.shape b) m | 1 < (slidRay (S.shift b) m q).1.re ∧
            q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re}) := by
  set K := f '' closedBall 0 1
  set U := f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hKd := hf.inter_discSet
  have hUd : U ⊆ discSet P F₂.core F₂.disc := hKd.ge.trans inter_subset_right
  have hUK : U ⊆ K := hKd.ge.trans inter_subset_left
  have hU1 : ∀ z ∈ U, φ z = 1 := fun z hz => (hf.subset_sheet (hUK hz)).2
  have hKc : IsClosed K := hf.isDiscMap.isCompact_image.isClosed
  have hUc : IsClosed U := by
    show IsClosed (f '' _)
    rw [← hKd]
    exact hKc.inter F₂.isCompact_discSet.isClosed
  have hUp : IsPreconnected U := isPreconnected_image_upper hf.isDiscMap
  -- the straight side is a component
  have hopen : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, y ∈ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} → y ∈ U := by
    intro z hz
    filter_upwards [hf.eventually_mem_arc z hz] with y hy ⟨hyd, hy1⟩
    have hK' : y ∈ K := (hy ⟨hyd.1.1, hy1⟩).2 (by simp [show F₂.disc y = 1 from hyd.2])
    exact hKd.le ⟨hK', hyd⟩
  have hfar : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → S.chart b p ∈ U → 1 < p.1.re := by
    intro b p hp h0 hpU
    by_contra! hre
    obtain ⟨m, hm, hq, hpq⟩ := h.exists_eq_point hp h0 (hUd hpU)
    have hre' : (slidRay (S.shift b) m (p.1.im, p.2)).1.re ≤ 1 := by rw [hpq]; exact hre
    have hpU' : S.point b m (p.1.im, p.2) ∈ U := by rw [point, hpq]; exact hpU
    have hlev : p.2 ∈ S.levels b := (S.phi_point_iff_of_re_le hm hq hre').1 (hU1 _ hpU')
    set T := (fun t => S.point b m (t, p.2)) '' uIcc p.1.im (5 / 2)
    have hseg : ∀ t ∈ uIcc p.1.im (5 / 2), (t, p.2) ∈ slidStrip (S.shape b) m ∧
        (slidRay (S.shift b) m (t, p.2)).1.re ≤ 1 := by
      intro t ht
      have ht' : (t, p.2) ∈ slidStrip (S.shape b) m :=
        ⟨uIcc_subset_Icc hq.1 (S.mem_slidStrip ⟨h0, hq.2.2⟩).1 ht, hq.2⟩
      refine ⟨ht', ?_⟩
      rcases le_or_gt p.1.im t with hle | hlt
      · rcases hle.eq_or_lt with rfl | hlt
        · exact hre'
        · exact ((S.isSlideChart b).re_slidRay_lt hm hlt).le.trans hre'
      · have h52 : (5 / 2 : ℝ) ≤ t := by
          rcases mem_uIcc.1 ht with h' | h'
          · linarith [h'.1]
          · exact h'.1
        exact (S.re_slidRay_of_two_le hm (by linarith) _).1.le.trans zero_le_one
    have hTsub : T ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨h.point_mem hm (hseg t ht).1,
        (S.phi_point_iff_of_re_le hm (hseg t ht).1 (hseg t ht).2).2 hlev⟩
    have hTU : T ⊆ U := subset_of_eventually_mem
      (isPreconnected_uIcc.image _ ((S.continuousOn_point hm).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => (hseg t ht).1))
      hTsub hUc ⟨_, mem_image_of_mem _ left_mem_uIcc, hpU'⟩ fun x _ hx => hopen x hx
    exact hno b m hm p.2 hlev (hTU (mem_image_of_mem _ right_mem_uIcc))
  obtain ⟨hneg, hKF⟩ := h.not_near_finger hslopes hKc (fun x hx => (hf.subset_sheet hx).1)
    hf.core_neg hKd.le (fun b p hp h0 _ => hfar b p hp h0) (Q := P.sheet φ)
    (fun x hx hxU _ => hf.eventually_mem x hx hxU)
    (fun b p hp h0 hre hpK q hq hqp hqre => by
      have he := S.isSlideChart b
      have hl : p.2 ∈ S.levels b :=
        (he.levels p.2 ⟨h0, (abs_le.1 hp.2.2).2⟩ p.1.re ⟨(abs_le.1 hp.1).1, hre⟩).1
          ((he.sheet_iff p hp h0).1 (hf.subset_sheet hpK).2)
      have hq0 : 0 ≤ q.2 := hqp ▸ h0
      refine ⟨?_, (he.sheet_iff q hq hq0).2 ((he.levels q.2 ⟨hq0, (abs_le.1 hq.2.2).2⟩ q.1.re
        ⟨(abs_le.1 hq.1).1, hqre⟩).2 (hqp ▸ hl))⟩
      exact ((he.isLevelChart.pos_iff _ (he.box_subset hq)).2
        (hqp ▸ (he.top_mem.2 _ hl).1)).le)
  refine ⟨hneg, ?_⟩
  have hlow : ∀ b, ∀ m ∈ S.slopes b, ∀ q ∈ slidStrip (S.shape b) m, S.point b m q ∈ U →
      q.2 < 1 ∧ q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re := by
    intro b m hm q hq hqU
    have he := S.isSlideChart b
    have hle : q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re := not_lt.1 fun hlt =>
      hlt.ne' ((he.sheet_slidRay_iff hm hq hlt.le).1 (hU1 _ hqU))
    exact ⟨by linarith [he.top_arc_le (slidRay (S.shift b) m q).1.re, (S.top_mem_Ioo b).2], hle⟩
  rcases h.disjoint_boxes_or_strip hUp hUd hfar (fun b m hm q hq hqU => (hlow b m hm q hq hqU).1)
    with hdis | ⟨b, m, hm, hUW⟩
  · left
    refine hf.exists_of_eventuallyEq (fun x hx => ?_)
      (Subset.antisymm hKF fun x hx =>
        ⟨hUK hx, (h.mem_discSet_iff (disjoint_left.1 hdis hx)).2 (hUd hx)⟩) hneg
    filter_upwards [(isClosed_iUnion_of_finite fun b =>
      ((isCompact_slideBox _).image_of_continuousOn ((S.chart b).continuousOn.mono
        (S.isSlideChart b).box_subset)).isClosed).isOpen_compl.mem_nhds
      (show x ∈ S.boxesᶜ from disjoint_left.1 hdis hx)] with y hy
    have hfix : G y = y := h.fix_outside y fun b hb => hy (mem_iUnion.2 ⟨b, hb⟩)
    have hsymm : G.symm y = y := by conv_lhs => rw [← hfix, G.symm_apply_apply]
    rw [h.disc_eq, hsymm]
  · refine .inr ⟨disjoint_left.2 fun x hxK hxF => ?_, b, m, hm, fun x hx => ?_⟩
    · obtain ⟨q, ⟨hq, hqre⟩, rfl⟩ := hUW (hKF ⟨hxK, hxF⟩)
      exact hqre.not_ge
        (re_le_one ((S.isSlideChart b).slidRay_mem hm hq).1 hq.2.1 (.inr hxF))
    · obtain ⟨q, ⟨hq, hqre⟩, rfl⟩ := hUW hx
      exact ⟨q, ⟨hq, hqre, (hlow b m hm q hq hx).2⟩, rfl⟩

/-- At a least frame the straight side of a clean half disc of the slid frame passes a level at
`t = 5/2`, or is in one copy and then the half disc avoids the discs and cores from before. -/
theorem exists_level_mem_or_copy_of_halfDisc [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    [SimplyConnectedSpace N] (hleast : F.IsLeast φ) (hφ : P.IsSheet φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hslopes : ∀ b, (S.slopes b).Nonempty)
    {D : Set N} {s : ℝ} {f : ℂ → N} (hf : F₂.IsHalfDisc φ D s f) :
    (∃ b, ∃ m ∈ S.slopes b, ∃ l ∈ S.levels b,
      S.point b m (5 / 2, l) ∈ f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∨
      ∃ b, ∃ m ∈ S.slopes b, f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.point b m ''
          {q ∈ slidStrip (S.shape b) m | 1 < (slidRay (S.shift b) m q).1.re ∧
            q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re} ∧
        (∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
        Disjoint (f '' closedBall 0 1) (discSet P F.core F.disc) := by
  refine or_iff_not_imp_left.2 fun hno => ?_
  obtain ⟨hneg, ⟨D', hD'⟩ | ⟨hd, b, m, hm', hsub⟩⟩ := h.halfDisc_copy_or_literal hslopes hf
    fun b m hm' l hl hmem => hno ⟨b, m, hm', l, hl, hmem⟩
  · exact (hleast.false_of_halfDisc hφ hm hN hP hne hE hD').elim
  · exact ⟨b, m, hm', hsub, hneg, hd⟩

end IsSlid

end Frame.Slides

end Canon.Sutured

end
