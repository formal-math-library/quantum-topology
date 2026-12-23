import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.NearEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetPart

/-!
# Simply connected components of a thin cut in its plus part

Let a simply connected component of the edge of a thin cut lie where the cut suture function is
positive, and let every component of the sheet meet the edge. The component crosses half the small
height over a circle of the rim. That circle lies where the suture function is positive, and it is
pushed into the component along the window and the collar; so it bounds a disc in the piece. The
same holds for any part of the cut, closed off below the height, in which these pushed circles are
null.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_disc_of_positive`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_disc_of_positive_component`
-/

noncomputable section

open Set Metric Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.CutCollar.Bounds.IsThin

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- A part of a thin cut where the cut suture function is positive, closed off in the cut below
the height and reaching half of it, gives a circle of the rim, where the suture function is
positive, that bounds a disc in the piece, if the circles of the part below the height are null in
the piece. -/
theorem exists_disc_of_positive [IsManifold (𝓡 3) ∞ N] [T2Space N] (hB : B.IsThin c ε)
    (hφ : P.IsSheet φ) {K : Set N} (hKZ : K ⊆ {z | P.cutHeight φ ε z = 0})
    (hpos : ∀ z ∈ K, 0 < P.cutSign φ z)
    (habs : ∀ {S}, IsPreconnected S → S ⊆ {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c} →
      (S ∩ K).Nonempty → S ⊆ K)
    {z : N} (hzK : z ∈ K) (hz : P.height z = c / 2)
    (hnull : ∀ γ : C(Circle, P.side), (∀ w, (γ w : N) ∈ K ∧ P.height (γ w) ≤ c) →
      γ.Nullhomotopic) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 ⊆ P.rim φ ∩ {x | 0 < P.sign x} := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hmar := C.margin_pos
  obtain ⟨e, he⟩ := hB.exists_project hφ
  have hinv : ∀ w : {x : P.edge // ε / c ≤ cutGauge φ x.1},
      ∃ t, IsOnCut C c ε w.1 t ∧ C.collar (w.1, t) = (e.symm w).1 := fun w => by
    have h := he (e.symm w)
    rwa [e.apply_symm_apply] at h
  -- over a point of the rim the component descends along the window
  have hzA : 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0 :=
    ⟨by linarith, by linarith, hKZ hzK⟩
  obtain ⟨t, ht, htz⟩ := he ⟨z, hzA⟩
  set x := (e ⟨z, hzA⟩).1
  have hdt : C.depth * t = c / 2 := by rw [← C.height_collar x t, htz, hz]
  have hxw : x ∈ range C.window := by
    by_contra hx
    have := ht.depth_mul_le hx
    rw [hdt, le_div_iff₀ (pow_pos hw 2)] at this
    nlinarith [hB.width_height]
  obtain ⟨⟨y, s⟩, hys⟩ := hxw
  have hfe : φ z = φ x.1 :=
    (congrArg φ htz).symm.trans (C.apply_collar_of_mem ⟨(y, s), hys⟩ ht.pos.le)
  have hs0 : s.1 < 0 := by
    have h := (hB.cutSign_nonneg_iff_im hφ (hKZ hzK) hz.ge).1 (hpos z hzK).le
    rw [hfe, ← hys, C.im_window] at h
    exact neg_of_mul_neg_right h hw.le
  have hs2 : -(1 / 2) ≤ s.1 := by
    have hg : cutGauge φ x.1 * (c / 2) = ε := by
      rw [← ht.gauge_eq ⟨(y, s), hys⟩, ← hdt]
      exact ht.eq
    have him : (φ x.1).im ^ 2 ≤ cutGauge φ x.1 := sq_im_le_normSq_sub_one _
    rw [← hys, C.im_window] at him
    rw [← hys] at hg
    by_contra hlt
    have h1 : C.width ^ 2 / 4 ≤ (C.width * s.1) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_nonneg (pow_nonneg hw.le 2)
        (show 0 ≤ s.1 ^ 2 - 1 / 4 by nlinarith [not_le.1 hlt])]
    nlinarith [hB.width_height, mul_le_mul_of_nonneg_right (h1.trans him) hc.le]
  have hmemu : ∀ u : Icc (-(1 / 2)) s.1, u.1 ∈ Ioo (-1 : ℝ) 1 := fun u =>
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  have hfoot : ∀ u : Icc (-(1 / 2)) s.1,
      ε / c ≤ cutGauge φ (C.window (y, ⟨u, hmemu u⟩)).1 := fun u => by
    refine ((hB.gauge_of_isOnCut (hys ▸ ht)).1).trans (cutGauge_window_le hφ ?_)
    show |s.1| ≤ |u.1|
    rw [abs_of_neg hs0, abs_of_neg (u.2.2.trans_lt hs0)]
    linarith [u.2.2]
  let D := range fun u : Icc (-(1 / 2)) s.1 => (e.symm ⟨_, hfoot u⟩).1
  have hDK : D ⊆ K := by
    have : PreconnectedSpace (Icc (-(1 / 2)) s.1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine habs (isPreconnected_range (continuous_subtype_val.comp (e.symm.continuous.comp
      ((C.isOpenEmbedding_window.continuous.comp (continuous_const.prodMk
        (continuous_subtype_val.subtype_mk _))).subtype_mk _))))
      (range_subset_iff.2 fun u => ⟨(e.symm _).2.2.2, (e.symm _).2.2.1⟩)
      ⟨z, ⟨⟨s.1, hs2, le_rfl⟩, ?_⟩, hzK⟩
    show (e.symm _).1 = z
    rw [show (⟨C.window (y, ⟨s.1, _⟩), hfoot ⟨s.1, hs2, le_rfl⟩⟩ :
      {x : P.edge // ε / c ≤ cutGauge φ x.1}) = e ⟨z, hzA⟩ from Subtype.ext hys,
      e.symm_apply_apply]
  -- the circle of the rim and its push
  let sh : Ioo (-1 : ℝ) 1 := ⟨-(1 / 2), by norm_num⟩
  have him : ∀ l : P.rim φ, C.width / 4 ≤ |(φ (C.window (l, sh)).1).im| := fun l => by
    rw [C.im_window, abs_mul, abs_of_pos hw]
    simp only [sh, abs_neg]
    norm_num
    linarith
  have hfl : ∀ l : P.rim φ, ε / c ≤ cutGauge φ (C.window (l, sh)).1 := fun l => by
    refine le_trans ?_ (sq_im_le_normSq_sub_one _)
    rw [← sq_abs, div_le_iff₀ hc]
    nlinarith [hB.width_height, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (him l) 2) hc.le]
  let G : P.rim φ → N := fun l => (e.symm ⟨_, hfl l⟩).1
  have hG : Continuous G := continuous_subtype_val.comp (e.symm.continuous.comp
    ((C.isOpenEmbedding_window.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _))
  set L := connectedComponent y
  have hGK : ∀ l ∈ L, G l ∈ K := fun l hl => by
    refine habs (isPreconnected_connectedComponent.image G hG.continuousOn)
      (image_subset_iff.2 fun _ _ => ⟨(e.symm _).2.2.2, (e.symm _).2.2.1⟩)
      ⟨G y, ⟨y, mem_connectedComponent, rfl⟩,
        hDK ⟨⟨-(1 / 2), le_rfl, hs2⟩, rfl⟩⟩ ⟨l, hl, rfl⟩
  choose T hT hTG using fun l => hinv ⟨_, hfl l⟩
  have hlow : ∀ l ∈ L, -(C.margin / 4) ≤ P.sign (C.window (l, sh)).1 := fun l hl => by
    have hx := fun _ : C.window (l, sh) ∈ range C.window => him l
    have h := (hB.cutSign_nonneg_iff_outer hφ (hT l) hx).1
      ((hTG l).symm ▸ (hpos _ (hGK l hl)).le)
    linarith [(abs_le.1 (hB.abs_crossLevel_le hφ (hT l) hx)).1]
  have hsign : ∀ l ∈ L, 0 < P.sign l.1 := fun l hl => by
    have h := hlow l hl
    by_contra! hle
    rcases le_or_gt (P.sign l.1) (-C.margin) with hlt | hlt
    · linarith [C.sign_window_le l sh hlt]
    obtain ⟨⟨a, s₀⟩, ha⟩ := C.mem_range_band ⟨l.1, l.2.1⟩
      (abs_lt.2 ⟨hlt, lt_of_le_of_lt hle hmar⟩)
    have hwin : C.band (a, s₀) ∈ range C.window :=
      ⟨(l, ⟨0, by norm_num⟩), (Subtype.ext (C.window_zero l)).trans ha.symm⟩
    have haone : φ a.1 = 1 := by
      rw [← C.apply_band a s₀ (.inr hwin), ha]
      exact l.2.2
    have hnear : |(φ a.1).im| < C.width ∧ 0 < (φ a.1).re := by
      rw [haone]
      simp [hw]
    let line : Ioo (-1 : ℝ) 1 → P.rim φ := fun u => ⟨(C.band (a, u)).1, (C.band (a, u)).2,
      (C.apply_band a u (.inl hnear)).trans haone⟩
    have hline : Continuous line := (continuous_subtype_val.comp
      (C.isOpenEmbedding_band.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
    have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have hl' : line sh ∈ L := by
      rw [show L = connectedComponent l from connectedComponent_eq hl]
      exact (isPreconnected_range hline).subset_connectedComponent
        ⟨s₀, Subtype.ext (congrArg Subtype.val ha :)⟩ ⟨sh, rfl⟩
    have h' := hlow _ hl'
    have hs := C.sign_band a sh
    rw [C.sign_window_eq _ sh (by
      show |P.sign (C.band (a, sh)).1| < C.margin
      rw [hs, abs_lt, show sh.1 = -(1 / 2) from rfl]
      constructor <;> linarith)] at h'
    rw [show P.sign (line sh).1 = C.margin * sh from hs, show sh.1 = -(1 / 2) from rfl] at h'
    linarith
  -- the homotopy into the component
  let p : P.rim φ → P.edge × Ioo (-1 : ℝ) 1 := fun l => (C.window (l, sh), T l)
  have hp : Continuous p := C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
    (hG.congr fun l => (hTG l).symm)
  have hTc : Continuous fun l => (T l).1 := continuous_subtype_val.comp hp.snd
  have hmem : ∀ (r : I) (l : P.rim φ), r.1 * -(1 / 2) ∈ Ioo (-1 : ℝ) 1 ∧
      r.1 * (T l).1 ∈ Ioo (-1 : ℝ) 1 := fun r l => by
    have h1 := (hT l).pos
    have h2 := (T l).2.2
    have h3 := r.2.1
    have h4 := r.2.2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  let H : I × L → N := fun q => C.collar (C.window (q.2.1, ⟨_, (hmem q.1 q.2.1).1⟩),
    ⟨_, (hmem q.1 q.2.1).2⟩)
  have hH : Continuous H := by
    refine C.isOpenEmbedding_collar.continuous.comp (.prodMk
      (C.isOpenEmbedding_window.continuous.comp (.prodMk (by fun_prop) ?_)) ?_)
    · exact (Continuous.subtype_mk (by fun_prop) _)
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (hTc.comp (continuous_subtype_val.comp continuous_snd))) _
  have hHs : ∀ q, H q ∈ P.side := fun q => C.height_nonneg _
    (mul_nonneg q.1.2.1 (hT q.2.1).pos.le)
  have hH0 : ∀ l : L, H (0, l) = l.1.1 := fun l => by
    show C.collar _ = _
    rw [show (⟨_, (hmem 0 l.1).2⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from
        Subtype.ext (zero_mul _), C.collar_zero,
      show (⟨_, (hmem 0 l.1).1⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from
        Subtype.ext (zero_mul _), C.window_zero]
  have hH1 : ∀ l : L, H (1, l) = G l.1 := fun l => by
    refine Eq.trans ?_ (hTG l.1)
    show C.collar _ = _
    rw [show (⟨_, (hmem 1 l.1).2⟩ : Ioo (-1 : ℝ) 1) = T l.1 from Subtype.ext (one_mul _),
      show (⟨_, (hmem 1 l.1).1⟩ : Ioo (-1 : ℝ) 1) = sh from Subtype.ext (one_mul _)]
  have : CompactSpace (P.rim φ) := compactSpace_rim hφ
  obtain ⟨h⟩ := (hφ.hasArcs_rim.connectedComponent_circle y).2
  let ι : C(Circle, P.side) := ⟨fun w => ⟨(h.symm w).1.1, ((h.symm w).1.2.1).ge⟩, by fun_prop⟩
  let γ : C(Circle, P.side) := ⟨fun w => ⟨G (h.symm w).1, (e.symm _).2.1⟩,
    (hG.comp (continuous_subtype_val.comp h.symm.continuous)).subtype_mk _⟩
  let F : C(I × Circle, P.side) := ⟨fun q => ⟨H (q.1, h.symm q.2), hHs _⟩,
    (hH.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))).subtype_mk _⟩
  have hι : ι.Homotopic γ := ⟨⟨F, fun w => Subtype.ext (hH0 (h.symm w)),
    fun w => Subtype.ext (hH1 (h.symm w))⟩⟩
  obtain ⟨w, hwh⟩ := hnull γ fun w => ⟨hGK _ (h.symm w).2, (e.symm _).2.2.1⟩
  obtain ⟨f, hf, hfS, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic ι ⟨w, hι.trans hwh⟩
  refine ⟨f, hf, hfS, fun v hv v' hv' hvv => ?_, ?_⟩
  · have h1 := hfe ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩
    have h2 := hfe ⟨v', mem_sphere_zero_iff_norm.2 (by simpa using hv')⟩
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext (Subtype.ext
      (h1.symm.trans (hvv.trans h2)))))
  · rintro _ ⟨v, hv, rfl⟩
    set w : Circle := ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩
    rw [show f v = (h.symm w).1.1 from hfe w]
    exact ⟨(h.symm w).1.2, hsign _ (h.symm w).2⟩


/-- A simply connected component of a thin cut on which the cut suture function is positive gives a
circle of the rim, where the suture function is positive, that bounds a disc in the piece. -/
theorem exists_disc_of_positive_component [IsManifold (𝓡 3) ∞ N] [T2Space N]
    (hB : B.IsThin c ε) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hne : P.sutures.Nonempty)
    (hE : IsPreconnected P.edge) {K U : Set N} (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) (hKc : IsCompact K) (hK : IsConnected K)
    [SimplyConnectedSpace K] (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 ⊆ P.rim φ ∩ {x | 0 < P.sign x} := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hmar := C.margin_pos
  set Z := {z | P.cutHeight φ ε z = 0}
  have hKsub : ∀ {z}, z ∈ K → z ∈ Z ∧ z ∈ U := fun hz => hKU.le hz
  have habs : ∀ {D : Set N}, IsPreconnected D → D ⊆ Z → (D ∩ K).Nonempty → D ⊆ K := by
    intro D hD hDZ ⟨d, hd, hdK⟩ x hx
    by_contra hxK
    obtain ⟨y, hy, hyU, hyK⟩ := hD U Kᶜ hU hKc.isClosed.isOpen_compl
      (fun y _ => (em (y ∈ K)).imp (fun h => (hKsub h).2) id) ⟨d, hd, (hKsub hdK).2⟩ ⟨x, hx, hxK⟩
    exact hyK (hKU.ge ⟨hDZ hy, hyU⟩)
  have hh0 : ∀ {z}, z ∈ K → 0 ≤ P.height z := fun {z} hz => by
    have h0 : cutGauge φ z * P.height z = ε := sub_eq_zero.1 (hKsub hz).1
    by_contra hlt
    have := mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (φ z - 1)) (le_of_not_ge hlt)
    rw [show Complex.normSq (φ z - 1) = cutGauge φ z from rfl, h0] at this
    linarith
  obtain ⟨e, he⟩ := hB.exists_project hφ
  have hinv : ∀ w : {x : P.edge // ε / c ≤ cutGauge φ x.1},
      ∃ t, IsOnCut C c ε w.1 t ∧ C.collar (w.1, t) = (e.symm w).1 := fun w => by
    have h := he (e.symm w)
    rwa [e.apply_symm_apply] at h
  -- the component crosses half the small height
  obtain ⟨z, hzK, hz⟩ : ∃ z ∈ K, P.height z = c / 2 := by
    by_contra! hno
    have hside : (∀ z ∈ K, c / 2 < P.height z) ∨ ∀ z ∈ K, P.height z < c / 2 := by
      by_contra! h
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
      obtain ⟨z, hz, hzc⟩ := hK.2.intermediate_value ha hb P.continuous_height.continuousOn
        ⟨ha', hb'⟩
      exact hno z hz hzc
    rcases hside with hhigh | hlow
    · -- then its copy in the sheet is open and closed there
      obtain ⟨e', he'⟩ := hB.exists_sheetProject hφ
      set A := {z // P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧ 0 ≤ P.cutSign φ z}
      set K' : Set N := Subtype.val '' (e' '' (Subtype.val ⁻¹' K))
      have hA : ∀ {z}, z ∈ K → P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧
          0 ≤ P.cutSign φ z := fun hz => ⟨(hKsub hz).1, (hhigh _ hz).le, (hpos _ hz).le⟩
      have hcpt : IsCompact K' := by
        refine (IsCompact.image ?_ e'.continuous).image continuous_subtype_val
        exact Subtype.isCompact_iff.2 (by
          rwa [image_preimage_eq_of_subset (fun z hz => ⟨⟨z, hA hz⟩, rfl⟩)])
      obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 (e'.isOpenMap (Subtype.val ⁻¹' K) (by
        rw [show (Subtype.val ⁻¹' K : Set A) = Subtype.val ⁻¹' U from Set.ext fun w =>
          ⟨fun h => (hKsub h).2, fun h => hKU.ge ⟨w.2.1, h⟩⟩]
        exact hU.preimage continuous_subtype_val))
      have hK' : ∀ y, y ∈ K' ↔ y ∈ P.sheet φ ∧ c / 2 < P.height y ∧ y ∈ V := by
        refine fun y => ⟨?_, fun ⟨hy, hyc, hyV⟩ => ⟨⟨y, hy, hyc.le⟩, hVK.le hyV, rfl⟩⟩
        rintro ⟨w, hw, rfl⟩
        refine ⟨w.2.1, ?_, hVK.ge hw⟩
        obtain ⟨v, hv, rfl⟩ := hw
        exact (he' v (Ioi (c / 2)) (.inr (.inl rfl))).2 (hhigh _ hv)
      obtain ⟨z, hz⟩ := hK.nonempty
      have hy₀ : (e' ⟨z, hA hz⟩).1 ∈ K' := ⟨_, ⟨_, hz, rfl⟩, rfl⟩
      obtain ⟨u, hu, hu0⟩ := hm _ ((hK' _).1 hy₀).1
      obtain ⟨w, hw, hwV, hwK⟩ := isPreconnected_connectedComponentIn ({y | c / 2 < P.height y} ∩ V)
        K'ᶜ ((isOpen_lt continuous_const P.continuous_height).inter hV)
        hcpt.isClosed.isOpen_compl (fun y _ => (em (y ∈ K')).imp (fun h => ((hK' y).1 h).2) id)
        ⟨_, mem_connectedComponentIn ((hK' _).1 hy₀).1, ((hK' _).1 hy₀).2⟩ ⟨u, hu, fun h => by
          linarith [((hK' u).1 h).2.1, show P.height u = 0 from hu0]⟩
      exact hwK ((hK' w).2 ⟨connectedComponentIn_subset _ _ hw, hwV⟩)
    · -- then its feet are the whole edge, so there is no rim
      set K' : Set P.edge := Subtype.val '' {w | (e.symm w).1 ∈ K}
      have hA : ∀ {z}, z ∈ K → 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0 :=
        fun hz => ⟨hh0 hz, by linarith [hlow _ hz], (hKsub hz).1⟩
      have hgt : ∀ w, (e.symm w).1 ∈ K → ε / c < cutGauge φ w.1.1 := fun w hw => by
        obtain ⟨t, ht, htz⟩ := hinv w
        refine (hB.gauge_of_isOnCut ht).2.1 ?_
        rw [← C.height_collar w.1 t, htz]
        linarith [hlow _ hw]
      have hcpt : IsCompact K' := by
        have h1 : IsCompact (Subtype.val ⁻¹' K :
            Set {z // 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0}) :=
          Subtype.isCompact_iff.2 (by
            rwa [image_preimage_eq_of_subset (fun z hz => ⟨⟨z, hA hz⟩, rfl⟩)])
        have h2 := (h1.image e.continuous).image continuous_subtype_val
        rwa [show e '' (Subtype.val ⁻¹' K) = {w | (e.symm w).1 ∈ K} from
          e.image_eq_preimage_symm _] at h2
      have hop : IsOpen K' := by
        obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 (hU.preimage
          (continuous_subtype_val.comp e.symm.continuous))
        have hgc : Continuous fun x : P.edge => cutGauge φ x.1 :=
          (contMDiff_cutGauge hφ.contMDiff).continuous.comp continuous_subtype_val
        rw [show K' = {x | ε / c < cutGauge φ x.1} ∩ V from Set.ext fun x => ⟨?_, ?_⟩]
        · exact (isOpen_lt continuous_const hgc).inter hV
        · rintro ⟨w, hw, rfl⟩
          exact ⟨hgt w hw, hVK.ge (hKsub hw).2⟩
        · intro ⟨hx, hxV⟩
          exact ⟨⟨x, hx.le⟩, hKU.ge ⟨(e.symm _).2.2.2, hVK.le hxV⟩, rfl⟩
      have : PreconnectedSpace P.edge := isPreconnected_iff_preconnectedSpace.1 hE
      have huniv : K' = univ := (isClopen_iff.1 ⟨hcpt.isClosed, hop⟩).resolve_left fun h => by
        obtain ⟨z, hz⟩ := hK.nonempty
        exact notMem_empty (e ⟨z, hA hz⟩).1 (h.le ⟨e ⟨z, hA hz⟩, by simpa using hz, rfl⟩)
      obtain ⟨a, ha⟩ := hne
      set x := C.band (⟨a, ha⟩, ⟨-(1 / 2), by norm_num⟩)
      obtain ⟨w, hw, hwx⟩ := huniv.ge (mem_univ x)
      have hxw : w.1 ∉ range C.window := fun ⟨⟨l, s⟩, _⟩ => by
        obtain ⟨v, hv, hvl⟩ := huniv.ge (mem_univ (⟨l.1, l.2.1⟩ : P.edge))
        have h := hgt v hv
        rw [hvl] at h
        simp only [cutGauge, l.2.2, sub_self, map_zero] at h
        exact (div_pos hε hc).not_gt h
      obtain ⟨t, ht, htz⟩ := hinv w
      have h := (hB.cutSign_nonneg_iff_outer hφ ht fun h => absurd h hxw).1
        (htz ▸ (hpos _ hw).le)
      have h' := abs_le.1 (hB.abs_crossLevel_le hφ ht fun h => absurd h hxw)
      rw [hwx] at h h'
      rw [C.sign_band] at h
      linarith [show C.margin * -(1 / 2) = -C.margin / 2 by ring]
  refine hB.exists_disc_of_positive hφ (fun w hw => (hKsub hw).1) hpos
    (fun hS hSZ hne' => habs hS (fun w hw => (hSZ hw).1) hne') hzK hz fun γ hγ => ?_
  let γ' : C(Circle, K) := ⟨fun w => ⟨γ w, (hγ w).1⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let inc : C(K, P.side) := ⟨inclusion fun w hw => hh0 hw, continuous_inclusion _⟩
  rw [show γ = inc.comp γ' from ContinuousMap.ext fun w => rfl]
  exact (nullhomotopic_of_simplyConnectedSpace γ').comp_right inc

end Canon.Sutured.CutCollar.Bounds.IsThin

end
