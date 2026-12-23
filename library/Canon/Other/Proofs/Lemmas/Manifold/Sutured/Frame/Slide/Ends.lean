import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Sides

/-!
# The ends of the arcs of the screen

An arc of the screen has two ends, one of them the end of its copy of a top arc. The ends in the
boxes are ends of copies, and one of these faces the body only if the box does: near it the body is
the strip beyond the copy, which is connected off the sheet to the bottom of the box beyond the
reach, so the imaginary part of the sheet has one sign there.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.ncard_screenArc_inter_edge`
* `Canon.Sutured.Frame.Slides.IsSlid.screenArc_ends`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m t : ℝ}

namespace Frame.Slides

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A strip reaches the edge on a copy only at the reach of the top arc. -/
private theorem re_eq_reach (hm : m ∈ S.slopes b) (hq : (t, 0) ∈ slidStrip (S.shape b) m)
    (ha : S.arc b (slidRay (S.shift b) m (t, 0)).1.re = 0) :
    (slidRay (S.shift b) m (t, 0)).1.re = S.reach b := by
  have he := S.isSlideChart b
  obtain ⟨hbox, -, hlo, hhi⟩ := he.slidRay_mem hm hq
  set y := (slidRay (S.shift b) m (t, 0)).1.re
  obtain ⟨hL0, hL1⟩ := (he.profile_mem 0).1
  obtain ⟨-, har, -⟩ := he.top_edge
  refine (he.le_of_mem_topArc hq ha.symm).antisymm (not_lt.1 fun hlt => ?_)
  have hyΛ := abs_le.1 hbox.1
  set u := min ((y + S.reach b) / 2) (y + 1 / 4)
  have hyu : y < u := lt_min (by linarith) (by linarith)
  have hur : u < S.reach b := (min_le_left _ _).trans_lt (by linarith)
  have hu : u ≤ y + 1 / 4 := min_le_right _ _
  have hzero : ∀ v ∈ Ioo y (min (S.reach b) (y + 1 / 2)), S.sheet b (0, v) = 0 := fun v hv => by
    have hvr := hv.2.trans_le (min_le_left _ _)
    have hv4 := hv.2.trans_le (min_le_right _ _)
    have hav : S.arc b v = 0 :=
      ((he.antitone_top hv.1.le).trans ha.le).antisymm (har ▸ he.antitone_top hvr.le)
    exact (he.top_iff 0 ⟨le_rfl, zero_le_one⟩ v (by linarith [hv.1]) (by linarith) hav.le).2
      hav.symm
  have hmem : u ∈ Ioo y (min (S.reach b) (y + 1 / 2)) := ⟨hyu, lt_min hur (by linarith)⟩
  refine he.transverse u ⟨by linarith [hyΛ.1], by linarith⟩ (hzero u hmem) ?_
  have hev : (fun v => S.sheet b (0, v)) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with v hv using hzero v hv
  rw [hev.deriv_eq, deriv_const]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Near the end of a copy the imaginary part of the sheet has, beyond the copy, the sign that it
has at the bottom of the box beyond the reach. -/
private theorem exists_same_sign (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b)
    (hq : (t, 0) ∈ slidStrip (S.shape b) m)
    (hre : (slidRay (S.shift b) m (t, 0)).1.re = S.reach b)
    (h1 : φ (S.point b m (t, 0)) = 1) :
    ∃ V ∈ 𝓝 (t, (0 : ℝ)), ∀ q ∈ slidStrip (S.shape b) m ∩ V,
      S.arc b (slidRay (S.shift b) m q).1.re < q.2 →
      0 < P.sign (S.point b m (t, 0)) * (φ (S.point b m q)).im →
      S.FacesBody b := by
  have he := S.isSlideChart b
  obtain ⟨hbox, -, -, hhi⟩ := he.slidRay_mem hm hq
  set r := S.reach b
  have hr : 1 < r := he.top_edge.1
  have hrL : r ≤ S.shift b 0 := hre ▸ hhi
  have hrΛ : r ≤ S.len b - 1 := hrL.trans (he.profile_mem 0).1.2
  set σx := P.sign (S.point b m (t, 0))
  let c : (ℝ × ℝ) × ℝ → ℂ × ℝ := fun z => ((z.1.2 : ℂ) + z.2 * Complex.I, z.1.1)
  have hc : Continuous c := by fun_prop
  have hcre : ∀ z, (c z).1.re = z.1.2 := fun z => by simp [c]
  have hcim : ∀ z, (c z).1.im = z.2 := fun z => by simp [c]
  have hcbox : ∀ x u τ : ℝ, |x| ≤ 1 → |u| ≤ S.len b → τ ∈ Icc (0 : ℝ) 3 →
      c ((x, u), τ) ∈ slideBox (S.len b) := fun x u τ hx hu hτ =>
    ⟨by rw [hcre]; exact hu, by rw [hcim, abs_of_nonneg hτ.1]; exact hτ.2, hx⟩
  have hline : ∀ τ ∈ Icc (0 : ℝ) 3, c ((0, r), τ) ∈ slideBox (S.len b) := fun τ hτ =>
    hcbox 0 r τ (by simp) (by rw [abs_of_pos (by linarith)]; linarith) hτ
  have hct : c ((0, r), t) = slidRay (S.shift b) m (t, 0) :=
    Prod.ext (Complex.ext (by rw [hcre, hre]) (by rw [hcim]; rfl)) rfl
  have htI : t ∈ Icc (0 : ℝ) 3 := ⟨(he.norm_ray_mem (m := m)).1.le.trans hq.1.1, hq.1.2⟩
  -- the sheet and the sign along the line over the reach
  have hsheet : ∀ τ ∈ Icc (0 : ℝ) 3, φ (S.chart b (c ((0, r), τ))) = 1 := fun τ hτ => by
    refine (he.sheet_iff _ (hline τ hτ) le_rfl).2 ?_
    rw [hcre, ← hre]
    exact (he.sheet_iff _ hbox le_rfl).1 h1
  set g : (ℝ × ℝ) × ℝ → ℝ := fun z => σx * P.sign (S.chart b (c z))
  have hgc : ∀ τ ∈ Icc (0 : ℝ) 3, ContinuousAt g ((0, r), τ) := fun τ hτ =>
    continuousAt_const.mul (P.contMDiff_sign.continuous.continuousAt.comp
      (((S.chart b).continuousAt (he.box_subset (hline τ hτ))).comp hc.continuousAt))
  have hne : ∀ τ ∈ Icc (0 : ℝ) 3, P.sign (S.chart b (c ((0, r), τ))) ≠ 0 := fun τ hτ h0 =>
    (he.sutures_between _ ((he.suture_iff _ (hline τ hτ) rfl).1 h0)).2.ne (hcre _)
  have hσ : σx ≠ 0 := by
    have := hne t htI
    rwa [hct] at this
  have hpos : ∀ τ ∈ Icc (0 : ℝ) 3, 0 < g ((0, r), τ) := fun τ hτ => by
    by_contra hle
    have hcont : ContinuousOn (fun τ => g ((0, r), τ)) (Icc 0 3) := fun τ hτ =>
      (ContinuousAt.comp (hgc τ hτ) (by fun_prop)).continuousWithinAt
    obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value hτ htI hcont
      ⟨not_lt.1 hle, show 0 ≤ σx * P.sign (S.chart b (c ((0, r), t))) by
        rw [hct]; exact mul_self_nonneg σx⟩
    exact mul_ne_zero hσ (hne u hu) hu0
  have hev : ∀ᶠ w in 𝓝 ((0 : ℝ), r), (∀ τ ∈ Icc (0 : ℝ) 3,
      0 < (φ (S.chart b (c (w, τ)))).re ∧ 0 < g (w, τ)) ∧ r - 1 / 4 < S.shift b w.1 := by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_).and ?_
    · refine ((Complex.continuous_re.continuousAt.comp (hφ.contMDiff.continuous.continuousAt.comp
        (((S.chart b).continuousAt (he.box_subset (hline τ hτ))).comp
          hc.continuousAt))).eventually_const_lt ?_).and
            ((hgc τ hτ).eventually_const_lt (hpos τ hτ))
      simp [hsheet τ hτ]
    · exact (he.contDiff_profile.continuous.comp continuous_fst).continuousAt.eventually_const_lt
        (show r - 1 / 4 < S.shift b 0 by linarith)
  obtain ⟨ε, hε, hw⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hnear : ∀ {x u : ℝ}, |x| < δ → |u - r| < δ → (∀ τ ∈ Icc (0 : ℝ) 3,
      0 < (φ (S.chart b (c ((x, u), τ)))).re ∧ 0 < g ((x, u), τ)) ∧
        r - 1 / 4 < S.shift b x := fun {x u} hx hu => hw <| by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hx.trans_le (min_le_left _ _)) (hu.trans_le (min_le_left _ _))
  -- beyond the arc near the line the sheet is absent
  set f : (ℝ × ℝ) × ℝ → ℝ := fun z => σx * (φ (S.chart b (c z))).im
  have hoff : ∀ {x u τ : ℝ}, x ∈ Icc 0 1 → |x| < δ → |u - r| < δ → S.arc b u < x →
      τ ∈ Icc (0 : ℝ) 3 → f ((x, u), τ) ≠ 0 := fun {x u τ} hx hxδ hu ha hτ h0 => by
    obtain ⟨hgood, hL⟩ := hnear hxδ hu
    obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
    have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
    have hp := hcbox x u τ (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) hτ
    have hsrc := he.box_subset hp
    have hh : 0 ≤ P.height (S.chart b (c ((x, u), τ))) := by
      rcases hx.1.eq_or_lt with h' | h'
      · exact ((he.isLevelChart.eq_zero_iff _ hsrc).2 h'.symm).ge
      · exact ((he.isLevelChart.pos_iff _ hsrc).2 h').le
    have hone := hφ.eq_one_of_im_eq_zero hh ((mul_eq_zero.1 h0).resolve_left hσ) (hgood τ hτ).1.le
    have hg0 := (he.sheet_iff _ hp hx.1).1 hone
    rw [hcre] at hg0
    exact ha.ne' ((he.top_iff x hx u (by linarith) (by linarith) ha.le).1 hg0)
  refine ⟨(fun q : ℝ × ℝ => ((q.2, (slidRay (S.shift b) m q).1.re) : ℝ × ℝ)) ⁻¹'
      Metric.ball ((0 : ℝ), r) δ, ?_, fun q ⟨hqs, hqV⟩ hqa hpos' => ?_⟩
  · refine ((continuous_snd.prodMk (Complex.continuous_re.comp (continuous_fst.comp
      (continuous_slidRay he.contDiff_profile.continuous m)))).continuousAt).preimage_mem_nhds ?_
    show Metric.ball ((0 : ℝ), r) δ ∈ 𝓝 ((0 : ℝ), (slidRay (S.shift b) m (t, 0)).1.re)
    rw [hre]
    exact Metric.ball_mem_nhds _ hδ
  set y' := (slidRay (S.shift b) m q).1.re
  obtain ⟨hqx, hqy⟩ : |q.2| < δ ∧ |y' - r| < δ := by
    have hdist : dist (q.2, y') ((0 : ℝ), r) < δ := hqV
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  have hq3 : q.1 ∈ Icc (0 : ℝ) 3 :=
    ⟨(he.norm_ray_mem (m := m)).1.le.trans hqs.1.1, hqs.1.2⟩
  have hcq : c ((q.2, y'), q.1) = slidRay (S.shift b) m q :=
    Prod.ext (Complex.ext (hcre _) (by rw [hcim]; rfl)) rfl
  have hfq : 0 < f ((q.2, y'), q.1) := by
    show 0 < σx * _
    rwa [hcq]
  show ∀ᶠ y in 𝓝[>] r, _
  filter_upwards [Ioo_mem_nhdsGT (show r < r + δ by linarith)] with y hy
  have hyδ : |y - r| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set T : Set ((ℝ × ℝ) × ℝ) := (({q.2} ×ˢ uIcc y' y) ∪ (Icc 0 q.2 ×ˢ {y})) ×ˢ Icc (0 : ℝ) 3
  have hTmem : ∀ z ∈ T, z.1.1 ∈ Icc (0 : ℝ) 1 ∧ |z.1.1| < δ ∧ |z.1.2 - r| < δ ∧
      S.arc b z.1.2 < z.1.1 ∧ z.2 ∈ Icc (0 : ℝ) 3 := by
    rintro ⟨⟨x, u⟩, τ⟩ ⟨(⟨hx, hu⟩ | ⟨hx, hu⟩), hτ⟩
    · obtain rfl : x = q.2 := hx
      refine ⟨hqs.2, hqx, abs_lt.2 ⟨?_, ?_⟩, ?_, hτ⟩
      · show -δ < u - r
        rcases min_choice y' y with h' | h' <;>
          linarith [hu.1, (abs_lt.1 hqy).1, (abs_lt.1 hyδ).1]
      · show u - r < δ
        rcases max_choice y' y with h' | h' <;>
          linarith [hu.2, (abs_lt.1 hqy).2, (abs_lt.1 hyδ).2]
      · rcases le_total y' y with h' | h'
        · rw [uIcc_of_le h'] at hu
          exact (he.antitone_top hu.1).trans_lt hqa
        · rw [uIcc_of_ge h'] at hu
          exact (he.top_edge.2.2 _ (hy.1.trans_le hu.1)).trans_le hqs.2.1
    · obtain rfl : u = y := hu
      exact ⟨⟨hx.1, hx.2.trans hqs.2.2⟩,
        (abs_of_nonneg hx.1).le.trans_lt ((hx.2.trans (le_abs_self _)).trans_lt hqx), hyδ,
        (he.top_edge.2.2 _ hy.1).trans_le hx.1, hτ⟩
  have hT : IsPreconnected T := (IsPreconnected.union (q.2, y)
    (show (q.2, y) ∈ ({q.2} ×ˢ uIcc y' y : Set (ℝ × ℝ)) from ⟨rfl, right_mem_uIcc⟩)
    (show (q.2, y) ∈ (Icc 0 q.2 ×ˢ {y} : Set (ℝ × ℝ)) from ⟨right_mem_Icc.2 hqs.2.1, rfl⟩)
    (isPreconnected_singleton.prod isPreconnected_uIcc)
    (isPreconnected_Icc.prod isPreconnected_singleton)).prod isPreconnected_Icc
  have hfc : ContinuousOn f T := fun z hz => by
    obtain ⟨hx, -, hu, -, hτ⟩ := hTmem z hz
    obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
    have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
    exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (hφ.contMDiff.continuous.continuousAt.comp (((S.chart b).continuousAt
        (he.box_subset (hcbox _ _ _ (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) hτ))).comp hc.continuousAt)))).continuousWithinAt
  have hy0 : ((0, y), (0 : ℝ)) ∈ T :=
    ⟨.inr ⟨left_mem_Icc.2 hqs.2.1, rfl⟩, le_rfl, by norm_num⟩
  have hfy : 0 < f ((0, y), 0) := by
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hy0
      (show ((q.2, y'), q.1) ∈ T from ⟨.inl ⟨rfl, left_mem_uIcc⟩, hq3⟩) hfc
      ⟨not_lt.1 hle, hfq.le⟩
    obtain ⟨hx, hxδ, hu, ha, hτ⟩ := hTmem z hz
    exact hoff hx hxδ hu ha hτ hz0
  have hgy := ((hnear (x := 0) (u := y) (by simpa using hδ) hyδ).1 0 ⟨le_rfl, by norm_num⟩).2
  have hc0 : c ((0, y), 0) = ((y : ℂ), 0) := by simp [c]
  simp only [f, g, hc0] at hfy hgy
  nlinarith [mul_pos hfy hgy, mul_self_pos.2 hσ]

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- An arc of the screen has two points on the edge. -/
theorem ncard_screenArc_inter_edge (hm : m ∈ S.slopes b) :
    (S.screenArc F₂ φ' b m ∩ P.edge).ncard = 2 := by
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  have hD := h.disc_mem_discs hm
  have hDs := F₂.subset_discSet hD
  have htop := h.topArc_mem_screenArc hm hst ha
  obtain ⟨htd, ht1⟩ := connectedComponentIn_subset _ _ htop
  have hne : (S.screenArc F₂ φ' b m ∩ P.edge).Nonempty := h.isTransversal.arcs _ htd ht1
  rw [← h.connectedComponentIn_top_eq_screenArc hm] at hne ⊢
  rw [← ncard_arc_inter_rim F₂ h.isSheet hD h.isTransversal.off_cores
    (fun x hx => h.isTransversal.transverse x (hDs hx))
    (fun x hx => h.isTransversal.transverse_edge x (hDs hx))
    ⟨mem_connectedComponentIn htd, ht1⟩ hne]
  refine congrArg Set.ncard (ext fun z => ⟨fun hz => ⟨hz.1, ?_⟩, fun hz => ⟨hz.1, hz.2.2.1⟩⟩)
  obtain ⟨hzD, hz1⟩ := connectedComponentIn_subset _ _ hz.1
  exact ⟨hzD, hz.2, hz1⟩

variable (hret : S.NoReturn)
include hret

/-- An arc of the screen has at most one end outside the boxes, its ends in boxes are the ends
of copies, and one of these faces the body only if the box does. -/
theorem screenArc_ends (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b) :
    ((S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes).Subsingleton ∧
      ∀ x ∈ S.screen F₂ φ' ∩ P.edge ∩ S.boxes, ∃ (b' : S.Index) (m' t : ℝ), m' ∈ S.slopes b' ∧
        (t, 0) ∈ slidStrip (S.shape b') m' ∧
        (slidRay (S.shift b') m' (t, 0)).1.re = S.reach b' ∧ x = S.point b' m' (t, 0) ∧
        ((∃ᶠ z in 𝓝 x, z ∈ F₂.body (S.screen F₂ φ') ∧ 0 < P.sign x * (φ' z).im) →
          S.FacesBody b') := by
  refine ⟨?_, fun x ⟨⟨hxT, hxe⟩, hxb⟩ => ?_⟩
  · have he := S.isSlideChart b
    obtain ⟨hr, har, -⟩ := he.top_edge
    obtain ⟨q, hq, hy, ha⟩ := he.exists_mem_topArc hm (y := S.reach b)
      ⟨by linarith [(he.slopes m hm).1], le_rfl⟩
    have hend : S.point b m q ∈ S.screenArc F₂ φ' b m ∩ P.edge :=
      ⟨h.topArc_mem_screenArc hm hq (by rw [hy, ha]),
        (S.height_point_nonneg hm hq).2.2 (by rw [ha, har])⟩
    obtain ⟨u, v, -, huv⟩ := ncard_eq_two.1 (h.ncard_screenArc_inter_edge hm)
    have hqb : S.point b m q ∈ S.boxes :=
      mem_iUnion.2 ⟨b, mem_image_of_mem _ (he.slidRay_mem hm hq).1⟩
    rw [huv] at hend
    intro x hx y hy
    have hxy : ∀ z ∈ (S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes,
        (z = u ∨ z = v) ∧ z ≠ S.point b m q := fun z hz =>
      ⟨by simpa [huv] using hz.1, fun h' => hz.2 (h' ▸ hqb)⟩
    obtain ⟨hxuv, hxq⟩ := hxy x hx
    obtain ⟨hyuv, hyq⟩ := hxy y hy
    rcases hend with hq' | hq' <;> rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl <;>
      first | rfl | exact absurd hq'.symm hxq | exact absurd hq'.symm hyq
  obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hxb
  have he := S.isSlideChart b'
  obtain ⟨b₀, hxT'⟩ := mem_iUnion.1 hxT
  obtain ⟨m₀, hm₀, hxK⟩ := mem_iUnion₂.1 hxT'
  obtain ⟨hxd, hx1⟩ := connectedComponentIn_subset _ _ hxK
  have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 hxe
  obtain ⟨m', hm', hst, heq⟩ := h.exists_eq_point hp hp0.ge hxd
  set t := p.1.im
  rw [hp0] at hst heq
  have hpt : S.point b' m' (t, 0) = S.chart b' p := congrArg (S.chart b') heq
  rw [← hpt] at hxT hx1 hxd ⊢
  have ha : S.arc b' (slidRay (S.shift b') m' (t, 0)).1.re = 0 := by
    rcases lt_trichotomy (S.arc b' (slidRay (S.shift b') m' (t, 0)).1.re) 0 with ha | ha | ha
    · exact absurd hx1 (h.ne_one_of_lt hm' hst ha)
    · exact ha
    · exact absurd hxT (h.point_notMem_screen hret hm' hst ha).1
  have hre := re_eq_reach hm' hst ha
  refine ⟨b', m', t, hm', hst, hre, rfl, fun hfr => ?_⟩
  have hev := h.eventuallyEq _ ⟨hxd.1.1, hx1⟩ (.inl hxd)
  obtain ⟨V, hV, hface⟩ := exists_same_sign hφ hm' hst hre (hev.self_of_nhds.symm.trans hx1)
  have ht3 : t < 3 := not_le.1 fun h3 => by
    have := (S.re_slidRay_of_two_le hm' (show (2 : ℝ) ≤ t by linarith) 0).1
    linarith [he.top_edge.1]
  obtain ⟨z, ⟨hzB, hz0⟩, hz, hz'⟩ :=
    (hfr.and_eventually ((h.eventually_eq_point hm' hst ht3 one_pos hV).and hev)).exists
  obtain ⟨q, ⟨hq, hqV⟩, rfl⟩ := hz hzB.1.1
  refine hface q ⟨hq, hqV⟩ ?_ (hz' ▸ hz0)
  rcases lt_trichotomy (S.arc b' (slidRay (S.shift b') m' q).1.re) q.2 with ha' | ha' | ha'
  · exact ha'
  · exact absurd (h.topArc_mem_screen hm' hq ha'.symm).2 hzB.1.2
  · exact absurd (h.point_notMem_screen hret hm' hq ha').2
      (fun h' => (h.disjoint_body_farSide hret hm').le_bot ⟨hzB, h'⟩)

end IsSlid

end Frame.Slides

end Canon.Sutured

end
