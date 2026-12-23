import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Axis
import Canon.Other.Proofs.Lemmas.Topology.Plane.StarPush.Rays

/-!
# The star of the filled sutures pushed into the knot

A piece in a window has its filled sutures on lines of the tube, with the segments to the knot
outside it. Opening in each normal disc the star of these segments into the centre pulls the edge
off the filled sutures back to a surface in the complement of the knot, which near the knot lies
along the rays of slope `± m` about the lines, each on the side with one sign of the suture
function. The push moves only points near the segments, on axes of the window, where the height of
the piece rises along their directions.

## Main definitions

* `Canon.Sutured.IsWindowPush`

## Main results

* `Canon.Sutured.IsInWindow.exists_isWindowPush`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open SlitPush StarPush

/-- `Φ` opens the star of the points in the normal discs of the window; near the core the height of
the piece reads in the star function, and along its zero rays the points go into `U`, the sign of
the piece there being `e` times the side of the ray. What it moves is on axes of the window, along
which the height of the piece rises where it vanishes. -/
structure IsWindowPush {K : Knot} (W : Window K) (P : Piece SphereThree) (U : Set SphereThree)
    (points : Finset ℂ) (m ρ e : ℝ) (Φ : ℂ → ℂ) : Prop where
  nonempty : points.Nonempty
  pos_slope : 0 < m
  pos_radius : 0 < ρ
  radius_le : ρ ≤ 1
  norm_points : ∀ p ∈ points, p ≠ 0 ∧ ‖p‖ < 1
  filled_eq : P.filled = W.tube '' (univ ×ˢ (points : Set ℂ))
  contDiffAt : ∀ w ≠ 0, ContDiffAt ℝ ∞ Φ w
  bijective_fderiv : ∀ w ≠ 0, Bijective (fderiv ℝ Φ w)
  bijOn : BijOn Φ {0}ᶜ (StarPush.star points)ᶜ
  eq_self : ∀ w, 1 ≤ ‖w‖ → Φ w = w
  edge_diff : P.edge \ W.tube '' (univ ×ˢ StarPush.star points) = P.edge \ P.filled
  separated : ∀ w ≠ 0, ∀ p ∈ points, ∀ q ∈ points, q ≠ p → 0 ≤ rayFunction m (w / p) →
    rayFunction m (w / q) < 0
  tendsto_tip : ∀ p ∈ points,
    Tendsto Φ (𝓝[{w | w ≠ 0 ∧ rayFunction m (w / p) = 0}] 0) (𝓝 p)
  height_sign : ∀ θ, ∀ w ≠ 0, ‖w‖ < ρ →
    (0 < P.height (W.tube (θ, Φ w)) ↔ 0 < starFunction m points w) ∧
      (P.height (W.tube (θ, Φ w)) = 0 ↔ starFunction m points w = 0)
  crossing : ∀ θ, ∀ w ≠ 0, ‖w‖ < ρ → starFunction m points w = 0 →
    ∃ v, 0 < fderiv ℝ (starFunction m points) w v ∧
      0 < fderiv ℝ (fun z => P.height (W.tube (θ, Φ z))) w v
  side_ray : ∀ θ, ∀ p ∈ points, ∀ w ≠ 0, ‖w‖ < ρ → rayFunction m (w / p) = 0 →
    W.tube (θ, Φ w) ∈ U ∧ 0 < e * (w / p).im * P.sign (W.tube (θ, Φ w))
  exists_axis : ∃ δ > (0 : ℝ), ∀ w ≠ 0, Φ =ᶠ[𝓝 w] id ∨ ∃ p ∈ points, W.IsAxis δ p w ∧
    ∀ θ, P.height (W.tube (θ, Φ w)) = 0 → ∃ k : ℂ → ℝ, 0 < fderiv ℝ k w p ∧
      ∀ᶠ z in 𝓝 w, ∀ θ', P.height (W.tube (θ', Φ z)) = k z
  pos_segment : ∀ θ, ∀ p ∈ points, ∀ s ∈ Ioc (0 : ℝ) 1, 0 < P.height (W.tube (θ, Φ (s • p)))

/-- The normal points whose circle in the tube misses a closed set form an open set. -/
theorem isOpen_setOf_forall_tube_notMem {K : Knot} (W : Window K) {A : Set SphereThree}
    (hA : IsClosed A) : IsOpen {w : ℂ | ∀ θ, W.tube (θ, w) ∉ A} := by
  have h : {w : ℂ | ∀ θ, W.tube (θ, w) ∉ A} = (Prod.snd '' (W.tube ⁻¹' A))ᶜ := by
    ext w
    simp
  rw [h]
  exact (isClosedMap_snd_of_compactSpace _
    (hA.preimage W.seifert.1.isOpenEmbedding.continuous)).isOpen_compl

/-- **The star of a piece in a window pushed into the knot.** -/
theorem IsInWindow.exists_isWindowPush {K : Knot} {W : Window K} {P : Piece SphereThree}
    (h : IsInWindow W P) (hne : P.filled.Nonempty) {U : Set SphereThree} (hU : IsOpen U)
    (hfU : P.filled ⊆ U) :
    ∃ points m ρ e Φ, IsWindowPush W P U points m ρ e Φ := by
  obtain ⟨points, V, H, S, hV, hsub, hfilled, hHS, hrad, hseg, e, he⟩ := h
  have htip : ∀ p ∈ points, p ≠ 0 ∧ ‖p‖ < 1 := fun p hp => W.norm_tips p (hsub hp).2
  have hline : ∀ θ, ∀ p ∈ points, W.tube (θ, p) ∈ P.filled := fun θ p hp =>
    hfilled ▸ ⟨(θ, p), ⟨mem_univ _, hp⟩, rfl⟩
  have hedge : ∀ θ, ∀ p ∈ points, W.tube (θ, p) ∈ P.side := fun θ p hp =>
    (P.filled_subset (hline θ p hp)).1.ge
  have hsm : ContDiff ℝ ∞ fun w => P.height (W.tube (1, w)) :=
    contMDiff_iff_contDiff.1
      (P.isCompactSide.contMDiff.comp (W.contMDiff_tube.comp (contMDiff_const.prodMk contMDiff_id)))
  have hSm : ContDiff ℝ ∞ fun w => P.sign (W.tube (1, w)) :=
    contMDiff_iff_contDiff.1
      (P.contMDiff_sign.comp (W.contMDiff_tube.comp (contMDiff_const.prodMk contMDiff_id)))
  have hH : ContDiffOn ℝ ∞ H V := hsm.contDiffOn.congr fun w hw => ((hHS 1 w hw).1).symm
  have hS : ContDiffOn ℝ ∞ S V := hSm.contDiffOn.congr fun w hw => ((hHS 1 w hw).2).symm
  have hH0 : ∀ p ∈ points, H p = 0 := fun p hp =>
    (hHS 1 p (hsub hp).1).1 ▸ (P.filled_subset (hline 1 p hp)).1
  have hS0 : ∀ p ∈ points, S p = 0 := fun p hp =>
    (hHS 1 p (hsub hp).1).2 ▸ (P.filled_subset (hline 1 p hp)).2
  obtain ⟨p₀, hp₀⟩ : points.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hfilled] at hx
    obtain ⟨⟨θ, p⟩, ⟨-, hp⟩, -⟩ := hx
    exact ⟨p, hp⟩
  have hclosed : IsClosed P.side := P.isCompactSide.isCompact.isClosed
  have hdir : ∀ p ∈ points, ∀ q ∈ points, ∀ t : ℝ, 0 < t → q = (t : ℂ) * p → q = p := by
    intro p hp q hq t ht hqp
    rcases lt_trichotomy t 1 with h1 | rfl | h1
    · refine absurd (hedge 1 q hq) ?_
      rw [hqp, ← Complex.real_smul]
      exact hseg 1 p hp t ⟨ht.le, h1⟩
    · simp [hqp]
    · refine absurd (hedge 1 p hp) ?_
      have hp' : p = t⁻¹ • q := by
        rw [hqp, ← Complex.real_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [hp']
      exact hseg 1 q hq _ ⟨(inv_pos.2 ht).le, inv_lt_one_of_one_lt₀ h1⟩
  -- the axes of the window and balls about the points where the height rises along them
  obtain ⟨δ, hδax, hδ⟩ : ∃ δ : ℝ,
      (∀ p ∈ points, ∀ w ∈ segment ℝ (0 : ℂ) p, W.IsAxis δ p w) ∧ 0 < δ :=
    (((eventually_all_finset points).2 fun p hp => W.eventually_isAxis (hsub hp).2).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hball : ∀ p ∈ points, ∃ r > 0, ∀ z ∈ ball p r, z ∈ V ∧ 0 < fderiv ℝ H z p := fun p hp =>
    Metric.eventually_nhds_iff_ball.1 ((hV.eventually_mem (hsub hp).1).and
      ((((hH.fderiv_of_isOpen hV (m := ∞) le_rfl).clm_apply
        contDiffOn_const).continuousOn.continuousAt
        (hV.mem_nhds (hsub hp).1)).eventually (lt_mem_nhds (hrad p hp))) :
          ∀ᶠ z in 𝓝 p, z ∈ V ∧ 0 < fderiv ℝ H z p)
  choose! r hr hrV using hball
  set O : ℂ → Set ℂ := fun p => {w | W.IsAxis δ p w} ∩
    (({w | ∀ θ, W.tube (θ, w) ∉ P.side} ∩ {w | (w / p).re < 1}) ∪ ball p (r p))
  have hOopen : ∀ p ∈ points, IsOpen (O p) := fun p _ => (W.isOpen_setOf_isAxis δ p).inter
    (((isOpen_setOf_forall_tube_notMem W hclosed).inter (isOpen_lt
      (Complex.continuous_re.comp (continuous_id.div_const p)) continuous_const)).union isOpen_ball)
  have hpO : ∀ p ∈ points, segment ℝ 0 p ⊆ O p := by
    intro p hp z hz
    refine ⟨hδax p hp z hz, ?_⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s • p = z := by
      rw [segment_eq_image] at hz
      simpa using hz
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact .inr (by simpa using hr p hp)
    · refine .inl ⟨fun θ => hseg θ p hp s ⟨hs.1, hs1⟩, ?_⟩
      show (s • p / p).re < 1
      rwa [Complex.real_smul, mul_div_cancel_right₀ _ (htip p hp).1, Complex.ofReal_re]
  obtain ⟨m, hm, ρ₀, hρ₀, hρ₀1, Φ, hΦ⟩ := exists_isStarPush (H := H) (V := V)
    (Neg := {w | ∀ θ, W.tube (θ, w) ∉ P.side}) htip hdir hV (fun p hp => (hsub hp).1) hH hH0 hrad
    (isOpen_setOf_forall_tube_notMem W hclosed)
    (fun θ => by simpa using hseg θ p₀ hp₀ 0 ⟨le_rfl, one_pos⟩)
    (fun p hp s hs θ => by rw [← Complex.real_smul]; exact hseg θ p hp s hs) hOopen hpO
  have hUopen : IsOpen {z : ℂ | ∀ θ, W.tube (θ, z) ∈ U} := by
    simpa using isOpen_setOf_forall_tube_notMem W hU.isClosed_compl
  -- near the core the rays run close to their tips
  obtain ⟨ρ, ⟨hρ₀', hgood⟩, hρ⟩ : ∃ ρ : ℝ, (ρ ≤ ρ₀ ∧ ∀ p ∈ points, ∀ w ≠ 0, ‖w‖ < ρ →
      rayFunction m (w / p) = 0 → (∀ θ, W.tube (θ, Φ w) ∈ U) ∧ Φ w ∈ V ∧
        (H (Φ w) = 0 → Φ w ≠ p → 0 < e * (Φ w / p).im * S (Φ w))) ∧ 0 < ρ := by
    refine (((eventually_le_nhds hρ₀).filter_mono nhdsWithin_le_nhds |>.and
      ((eventually_all_finset points).2 fun p hp => ?_)).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hdet := eventually_mul_pos_of_det
      ((hH.contDiffAt (hV.mem_nhds (hsub hp).1)).differentiableAt (by simp))
      ((hS.contDiffAt (hV.mem_nhds (hsub hp).1)).differentiableAt (by simp))
      (htip p hp).1 (hH0 p hp) (hS0 p hp) (hrad p hp) (he p hp)
    have hev := (hΦ.tendsto_tip p hp).eventually
      ((hUopen.eventually_mem (show p ∈ _ from fun θ => hfU (hline θ p hp))).and
        ((hV.eventually_mem (hsub hp).1).and hdet))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    filter_upwards [(eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr w hw hwρ hray
    exact hball ⟨mem_ball_zero_iff.2 (hwρ.trans_le hρr), hw, hray⟩
  have hneg : ∀ {θ w}, w ≠ 0 → ‖w‖ < ρ → starFunction m points w < 0 →
      P.height (W.tube (θ, Φ w)) < 0 := fun {θ w} hw hwρ hlt => by
    rcases hΦ.neg w hw (hwρ.trans_le hρ₀') hlt with h' | ⟨h', h''⟩
    · exact not_le.1 (h' θ)
    · rwa [(hHS θ _ h').1]
  refine ⟨points, m, ρ, e, Φ, ⟨p₀, hp₀⟩, hm, hρ, hρ₀'.trans hρ₀1, htip, hfilled, hΦ.contDiffAt,
    hΦ.bijective_fderiv, hΦ.bijOn, hΦ.eq_self, ?_, hΦ.separated, hΦ.tendsto_tip, ?_, ?_, ?_,
    ⟨δ, hδ, ?_⟩, ?_⟩
  · refine subset_antisymm ?_ ?_ <;> rintro x ⟨hx1, hx2⟩ <;> refine ⟨hx1, ?_⟩
    · intro hxf
      refine hx2 ?_
      rw [hfilled] at hxf
      refine image_mono (prod_mono subset_rfl fun p hp => ?_) hxf
      exact mem_insert_of_mem _ (mem_iUnion₂.2 ⟨p, hp, right_mem_segment ℝ 0 p⟩)
    · rintro ⟨⟨θ, z⟩, ⟨-, hz⟩, rfl⟩
      have hside : W.tube (θ, z) ∈ P.side := (show P.height _ = 0 from hx1).ge
      rcases hz with rfl | hz
      · exact hseg θ p₀ hp₀ 0 ⟨le_rfl, one_pos⟩ (by simpa using hside)
      obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
      rw [segment_eq_image] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      simp only [smul_zero, zero_add] at hside
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact hx2 (by simpa using hline θ p hp)
      · exact hseg θ p hp s ⟨hs.1, hs1⟩ hside
  · intro θ w hw hwρ
    rcases lt_trichotomy (starFunction m points w) 0 with h' | h' | h'
    · have := hneg (θ := θ) hw hwρ h'
      exact ⟨iff_of_false this.not_gt h'.not_gt, iff_of_false this.ne h'.ne⟩
    · obtain ⟨h1, h2, -⟩ := hΦ.zero w hw (hwρ.trans_le hρ₀') h'
      have := (hHS θ _ h1).1.trans h2
      exact ⟨iff_of_false this.not_gt h'.not_gt, iff_of_true this h'⟩
    · obtain ⟨h1, h2⟩ := hΦ.pos w hw (hwρ.trans_le hρ₀') h'
      have := (hHS θ _ h1).1.symm ▸ h2
      exact ⟨iff_of_true this h', iff_of_false this.ne' h'.ne'⟩
  · intro θ w hw hwρ h0
    obtain ⟨h1, -, v, hv, hv'⟩ := hΦ.zero w hw (hwρ.trans_le hρ₀') h0
    refine ⟨v, hv, ?_⟩
    have hc : ContinuousAt Φ w := (hΦ.contDiffAt w hw).continuousAt
    have hev : (fun z => P.height (W.tube (θ, Φ z))) =ᶠ[𝓝 w] H ∘ Φ := by
      filter_upwards [hc.eventually_mem (hV.mem_nhds h1)] with z hz
      exact (hHS θ _ hz).1
    rw [hev.fderiv_eq, fderiv_comp w ((hH.contDiffAt (hV.mem_nhds h1)).differentiableAt (by simp))
      ((hΦ.contDiffAt w hw).differentiableAt (by simp))]
    exact hv'
  · intro θ p hp w hw hwρ hray
    obtain ⟨hwU, hwV, hsign⟩ := hgood p hp w hw hwρ hray
    refine ⟨hwU θ, ?_⟩
    rw [(hHS θ _ hwV).2, ← hΦ.im_eq w hw p hp hray.ge]
    refine hsign (hΦ.zero w hw (hwρ.trans_le hρ₀') (starFunction_eq_zero_iff.2 ⟨p, hp, hray⟩)).2.1
      fun h' => hΦ.bijOn.mapsTo hw (h' ▸ ?_)
    exact mem_insert_of_mem _ (mem_iUnion₂.2 ⟨p, hp, right_mem_segment ℝ 0 p⟩)
  · intro w hw
    refine (hΦ.axis w hw).imp id fun ⟨p, hp, hwO, hΦO, t, ht, hte⟩ => ⟨p, hp, hwO.1, fun θ h0 => ?_⟩
    have hΦb : Φ w ∈ ball p (r p) :=
      hΦO.2.resolve_left fun h' => h'.1 θ (show (0 : ℝ) ≤ P.height _ from h0.ge)
    obtain ⟨hwV, hpos⟩ := hrV p hp _ hΦb
    have hc : ContinuousAt Φ w := (hΦ.contDiffAt w hw).continuousAt
    refine ⟨H ∘ Φ, ?_, ?_⟩
    · rw [fderiv_comp w ((hH.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp))
        ((hΦ.contDiffAt w hw).differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hte,
        map_smul, smul_eq_mul]
      exact mul_pos ht hpos
    · filter_upwards [hc.eventually_mem (hV.mem_nhds hwV)] with z hz θ' using (hHS θ' _ hz).1
  · intro θ p hp s hs
    obtain ⟨t, ht, hte, hsub'⟩ := hΦ.segment_push p hp s hs
    have hin : ∀ a ∈ Icc (1 : ℝ) t, a • p ∈ ball p (r p) := fun a ha => by
      refine (hsub' ?_).2.resolve_left fun h' => ha.1.not_gt ?_
      · rw [← segment_eq_Icc ht.le] at ha
        obtain ⟨c, d, hc, hd, hcd, rfl⟩ := ha
        exact ⟨c, d, hc, hd, hcd, by simp [add_smul, mul_smul]⟩
      · have := h'.2
        rwa [mem_ofPred_eq, Complex.real_smul, mul_div_cancel_right₀ _ (htip p hp).1,
          Complex.ofReal_re] at this
    have hd : ∀ a ∈ Icc (1 : ℝ) t, HasDerivAt (fun a : ℝ => H (a • p))
        (fderiv ℝ H (a • p) p) a := fun a ha => by
      have h1 : HasDerivAt (fun a : ℝ => a • p) p a := by
        simpa using (hasDerivAt_id a).smul_const p
      exact ((hH.contDiffAt (hV.mem_nhds (hrV p hp _ (hin a ha)).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt a h1
    have hmono : StrictMonoOn (fun a : ℝ => H (a • p)) (Icc 1 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 1 t)
        (fun a ha => (hd a ha).continuousAt.continuousWithinAt) fun a ha => ?_
      rw [(hd a (interior_subset ha)).deriv]
      exact (hrV p hp _ (hin a (interior_subset ha))).2
    rw [hte, (hHS θ _ (hrV p hp _ (hin t (right_mem_Icc.2 ht.le))).1).1]
    simpa [hH0 p hp] using hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht

end Canon.Sutured

end
