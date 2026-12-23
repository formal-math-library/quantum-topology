import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutLeaf

/-!
# Leaves on one side of a sheet that misses the sutures

When the rim misses the sutures, a leaf in `R₊` that is not incoherent lies on one side of the
rim, along all of its positive part if that is connected, and below the height of a fine cut it has
one component over it, a surface of the same Euler characteristic whose boundary is one circle.

## Main results

* `Canon.Sutured.CutCollar.margin_le_abs_sign_rim`
* `Canon.Sutured.CutCollar.exists_window_mem_leaf_iff`
* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_component_over_leaf`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The suture function on a rim that misses the sutures has size at least the margin. -/
theorem margin_le_abs_sign_rim (hd : Disjoint (P.rim φ) P.sutures) (l : P.rim φ) :
    C.margin ≤ |P.sign l.1| := by
  by_contra hlt
  obtain ⟨⟨a, r⟩, hx⟩ := C.mem_range_band ⟨l.1, l.2.1⟩ (not_le.1 hlt)
  have hw : C.band (a, r) ∈ range C.window :=
    ⟨(l, ⟨0, by norm_num⟩), (Subtype.ext (C.window_zero l)).trans hx.symm⟩
  have h0 := C.apply_band_eq (s' := ⟨0, by norm_num⟩) hw
  rw [C.band_zero, hx] at h0
  exact disjoint_left.1 hd (show a.1 ∈ P.rim φ from ⟨a.2.1, h0.trans l.2.2⟩) a.2

variable {L : Set N} {x₀ : N}

/-- In a leaf of `R₊` the suture function is at least the margin when the rim misses the
sutures. -/
theorem margin_le_sign_leaf (hd : Disjoint (P.rim φ) P.sutures)
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀)
    (hLd : Disjoint (closure L) P.sutures) {x : P.edge} (hx : x.1 ∈ L) :
    C.margin ≤ P.sign x.1 := by
  have hxR := connectedComponentIn_subset _ _ (hL ▸ hx)
  by_contra hlt
  rw [not_le] at hlt
  have hm := C.margin_pos
  have h0 : 0 ≤ P.sign x.1 := hxR.1.2
  obtain ⟨⟨a, r⟩, hax⟩ := C.mem_range_band x (abs_lt.2 ⟨by linarith, hlt⟩)
  subst hax
  rw [C.sign_band] at h0
  have hr : 0 ≤ r.1 := nonneg_of_mul_nonneg_right h0 hm
  set S : Set N := (fun s => (C.band (a, s)).1) '' Icc ⟨0, by norm_num⟩ r
  have hS : S ⊆ P.rPlus \ P.rim φ := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) ≤ s.1 := hs.1
    refine ⟨⟨(C.band (a, s)).2, ?_⟩, fun h => ?_⟩
    · rw [C.sign_band]
      positivity
    · have h2 := C.margin_le_abs_sign_rim hd ⟨_, h⟩
      rw [C.sign_band, abs_of_nonneg (mul_nonneg hm.le hs0)] at h2
      nlinarith [s.2.2]
  have hSp : IsPreconnected S := IsPreconnected.image
    (IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [image_subtype_val_Icc]; exact isPreconnected_Icc))
    _ (continuous_subtype_val.comp (C.isOpenEmbedding_band.continuous.comp
      (Continuous.prodMk_right a))).continuousOn
  have haL : a.1 ∈ L := by
    rw [hL, connectedComponentIn_eq (hL ▸ hx)]
    exact hSp.subset_connectedComponentIn ⟨r, right_mem_Icc.2 hr, rfl⟩ hS
      ⟨⟨0, by norm_num⟩, left_mem_Icc.2 hr, C.band_zero a⟩
  exact disjoint_left.1 hLd (subset_closure haL) a.2

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit C in
/-- A leaf of `R₊` is open in the edge and closed in it off the rim. -/
theorem isOpen_preimage_leaf (hφ : P.IsSheet φ)
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures) :
    IsOpen (Subtype.val ⁻¹' L : Set P.edge) ∧ closure L ⊆ P.rPlus ∧
      ∀ y ∈ closure L, y ∉ P.rim φ → y ∈ L := by
  have hLR : L ⊆ P.rPlus \ P.rim φ := hL ▸ connectedComponentIn_subset _ _
  have hcl : closure L ⊆ P.rPlus :=
    closure_minimal (hLR.trans sdiff_subset) P.isCompact_rPlus.isClosed
  refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_, hcl, fun y hy hyr => ?_⟩
  · have := P.hasPlaneCharts_edge.locallyPathConnectedSpace
    set O : Set P.edge := {y | 0 < P.sign y.1 ∧ φ y.1 ≠ 1}
    have hO : IsOpen O := (isOpen_lt continuous_const
      (P.continuous_sign.comp continuous_subtype_val)).inter
        (isOpen_ne.preimage (hφ.contMDiff.continuous.comp continuous_subtype_val))
    have hxO : x ∈ O := ⟨(hLR hx).1.2.lt_of_ne fun h0 =>
      disjoint_left.1 hLd (subset_closure hx) ⟨x.2, h0.symm⟩, fun h1 => (hLR hx).2 ⟨x.2, h1⟩⟩
    refine mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxO))
      fun y hy => ?_
    show y.1 ∈ L
    rw [hL, connectedComponentIn_eq (hL ▸ (show x.1 ∈ L from hx))]
    refine (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxO, rfl⟩ ?_
      ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset O x hz
    exact ⟨⟨z.2, h1.le⟩, fun h => h2 h.2⟩
  · rw [hL] at hy ⊢
    exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
      (insert_subset hy subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem y (mem_connectedComponentIn hx₀))
        (insert_subset (show y ∈ P.rPlus \ P.rim φ from ⟨hcl (by rw [hL]; exact hy), hyr⟩)
          (connectedComponentIn_subset _ _)) (mem_insert y _)

/-- A leaf of `R₊` that is not incoherent holds the half lines of the window on one side of the
positive part of the rim, all of them when that part is connected. -/
theorem exists_window_mem_leaf_iff (hφ : P.IsSheet φ)
    (hd : Disjoint (P.rim φ) P.sutures)
    (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures) (hne : (closure L ∩ P.rim φ).Nonempty)
    (hcoh : ¬ P.IsIncoherent φ L) :
    (∃ l : P.rim φ, 0 < P.sign l.1) ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ l s, (C.window (l, s)).1 ∈ L ↔ 0 < P.sign l.1 ∧ 0 < e * s.1 := by
  obtain ⟨hLo, hcl, hout⟩ := isOpen_preimage_leaf hφ hL hx₀ hLd
  have hLR : L ⊆ P.rPlus \ P.rim φ := hL ▸ connectedComponentIn_subset _ _
  have hw := C.width_pos
  have hwc := C.isOpenEmbedding_window.continuous
  have hpos : ∀ {l : P.rim φ} {s}, (C.window (l, s)).1 ∈ L → 0 < P.sign l.1 := fun {l s} h =>
    (C.sign_window_pos_iff l s).1 (lt_of_lt_of_le C.margin_pos (C.margin_le_sign_leaf hd hL hLd h))
  have hs0 : ∀ {l : P.rim φ} {s}, (C.window (l, s)).1 ∈ L → s.1 ≠ 0 := fun {l s} h h0 => by
    refine (hLR h).2 ?_
    rw [show s = ⟨0, by norm_num⟩ from Subtype.ext h0, C.window_zero]
    exact l.2
  -- along half lines
  have hline : ∀ {l : P.rim φ} {s s' : Ioo (-1 : ℝ) 1}, (C.window (l, s)).1 ∈ L →
      0 < s.1 * s'.1 → (C.window (l, s')).1 ∈ L := fun {l s s'} h hss => by
    have hsub : (fun r => (C.window (l, r)).1) '' (Subtype.val ⁻¹' uIcc s.1 s'.1) ⊆
        P.rPlus \ P.rim φ := by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨⟨(C.window (l, r)).2, ((C.sign_window_pos_iff l r).2 (hpos h)).le⟩, fun h1 => ?_⟩
      have h2 := C.im_window l r
      rw [h1.2, Complex.one_im] at h2
      have hr0 : r.1 = 0 := by simpa [hw.ne'] using h2.symm
      rw [mem_preimage, hr0] at hr
      rcases mul_pos_iff.1 hss with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (lt_min h3 h4).not_ge hr.1
      · exact (max_lt h3 h4).not_ge hr.2
    rw [hL, connectedComponentIn_eq (hL ▸ h)]
    have hseg : IsPreconnected (Subtype.val ⁻¹' uIcc s.1 s'.1 : Set (Ioo (-1 : ℝ) 1)) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (ordConnected_Ioo.uIcc_subset s.2 s'.2)]
        exact isPreconnected_uIcc)
    exact (hseg.image _ (continuous_subtype_val.comp
      (hwc.comp (Continuous.prodMk_right l))).continuousOn).subset_connectedComponentIn
      ⟨s, left_mem_uIcc, rfl⟩ hsub ⟨s', right_mem_uIcc, rfl⟩
  -- along the rim
  have hall : ∀ {l l' : P.rim φ} {s : Ioo (-1 : ℝ) 1}, (C.window (l, s)).1 ∈ L →
      0 < P.sign l'.1 → (C.window (l', s)).1 ∈ L := fun {l l' s} h h' => by
    have hs := hs0 h
    set T : Set (P.rim φ) := {m | (C.window (m, s)).1 ∈ L}
    have hTo : IsOpen T := hLo.preimage (hwc.comp (Continuous.prodMk_left s))
    have hTc : IsClosed T := by
      have : T = {m | (C.window (m, s)).1 ∈ closure L} := Set.ext fun m =>
        ⟨fun hm => subset_closure hm, fun hm => hout _ hm fun h1 => by
          have h2 := C.im_window m s
          rw [h1.2, Complex.one_im] at h2
          exact hs (by simpa [hw.ne'] using h2.symm)⟩
      rw [this]
      exact isClosed_closure.preimage
        (continuous_subtype_val.comp (hwc.comp (Continuous.prodMk_left s)))
    exact hR.subset_left_of_subset_union hTo hTc.isOpen_compl disjoint_compl_right
      (by simp) ⟨l, hpos h, h⟩ h'
  -- the side is seen at the rim
  have hfreq : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, (C.window (l, s)).1 ∈ L →
      l.1 ∈ closure L ∧ ∃ᶠ y in 𝓝[L] l.1, 0 < s.1 * (φ y).im := fun {l s} h => by
    let q : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨min (max t 0) 1 * s.1, by
      have h1 : 0 ≤ min (max t 0) 1 := le_min (le_max_right _ _) zero_le_one
      have h2 : min (max t 0) 1 ≤ 1 := min_le_right _ _
      constructor <;> nlinarith [s.2.1, s.2.2]⟩
    have hq : Continuous fun t => (C.window (l, q t)).1 := continuous_subtype_val.comp
      (hwc.comp (continuous_const.prodMk
        (((continuous_id.max continuous_const).min continuous_const).mul
          continuous_const |>.subtype_mk _)))
    have hq0 : (C.window (l, q 0)).1 = l.1 := by
      rw [show q 0 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [q]), C.window_zero]
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (C.window (l, q t)).1 ∈ L ∩ {y | 0 < s.1 * (φ y).im} := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hm : 0 < min (max t 0) 1 := lt_min (lt_max_of_lt_left ht) one_pos
      have hss : 0 < s.1 * (q t).1 := by
        show 0 < s.1 * (min (max t 0) 1 * s.1)
        rw [mul_left_comm]
        exact mul_pos hm (mul_self_pos.2 (hs0 h))
      refine ⟨hline h hss, show 0 < s.1 * (φ (C.window (l, q t)).1).im from ?_⟩
      rw [C.im_window, mul_left_comm]
      exact mul_pos hw hss
    have hmem := mem_closure_of_tendsto ((hq0 ▸ hq.tendsto 0).mono_left nhdsWithin_le_nhds) hev
    exact ⟨closure_mono inter_subset_left hmem, frequently_nhdsWithin_iff.2
      ((mem_closure_iff_frequently.1 hmem).mono fun y hy => ⟨hy.2, hy.1⟩)⟩
  obtain ⟨l₀, s₀, h₀⟩ : ∃ l s, (C.window (l, s)).1 ∈ L := by
    obtain ⟨p, hpL, hp⟩ := hne
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 C.isOpenEmbedding_window.isOpen_range
    have hpV : p ∈ V := hVe.ge (show (⟨p, hp.1⟩ : P.edge) ∈ range C.window from
      ⟨(⟨p, hp⟩, ⟨0, by norm_num⟩), Subtype.ext (C.window_zero _)⟩)
    obtain ⟨y, hyV, hyL⟩ := _root_.mem_closure_iff.1 hpL V hV hpV
    obtain ⟨⟨l, s⟩, hls⟩ := hVe.le (show (⟨y, (hLR hyL).1.1⟩ : P.edge) ∈ Subtype.val ⁻¹' V from hyV)
    exact ⟨l, s, by rw [hls]; exact hyL⟩
  obtain ⟨e, he, hes⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * s₀.1 := by
    rcases lt_or_gt_of_ne (hs0 h₀) with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  refine ⟨⟨l₀, hpos h₀⟩, e, he, fun l s => ⟨fun h => ⟨hpos h, ?_⟩, fun ⟨hl, hs⟩ => ?_⟩⟩
  · refine lt_of_not_ge fun hle => hcoh ?_
    obtain ⟨h1, h2⟩ := hfreq h
    obtain ⟨h3, h4⟩ := hfreq h₀
    rcases he with rfl | rfl
    · have hs : s.1 < 0 := lt_of_le_of_ne (by linarith) (hs0 h)
      have hs₀ : 0 < s₀.1 := by linarith
      exact ⟨⟨l₀.1, ⟨l₀.2, h3⟩, h4.mono fun y hy => pos_of_mul_pos_right hy hs₀.le⟩,
        ⟨l.1, ⟨l.2, h1⟩, h2.mono fun y hy => neg_of_mul_pos_right hy hs.le⟩⟩
    · have hs : 0 < s.1 := lt_of_le_of_ne (by linarith) (Ne.symm (hs0 h))
      have hs₀ : s₀.1 < 0 := by linarith
      exact ⟨⟨l.1, ⟨l.2, h1⟩, h2.mono fun y hy => pos_of_mul_pos_right hy hs.le⟩,
        ⟨l₀.1, ⟨l₀.2, h3⟩, h4.mono fun y hy => neg_of_mul_pos_right hy hs₀.le⟩⟩
  · refine hline (hall h₀ hl) ?_
    rcases he with rfl | rfl <;> nlinarith

namespace Bounds.IsFine

variable {C} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε) [SigmaCompactSpace N]
include hB

/-- The component below the height over a leaf on one side of the connected positive part of the
rim has its feet in the leaf and all window points beyond the rim level among them; it has the
Euler characteristic of the closure of the leaf, and this is not zero. -/
theorem exists_component_over_leaf (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1}) (hd : Disjoint (P.rim φ) P.sutures)
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hwin : ∀ l s, (C.window (l, s)).1 ∈ L ↔ 0 < P.sign l.1 ∧ 0 < e * s.1) {l₀ : P.rim φ}
    (hl₀ : 0 < P.sign l₀.1) :
    ∃ z₀ ∈ P.cutBelow φ c ε, ∃ χ : ℤ, χ ≠ 0 ∧
      HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) z₀) χ ∧
      HasEulerChar (closure L) χ ∧
      (∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀), x.1 ∈ L) ∧
      (∀ (l : P.rim φ) (s : Ioo (-1 : ℝ) 1), 0 < P.sign l.1 → C.rimLevel c ε ≤ e * s.1 →
        C.window (l, s) ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀)) := by
  have hBt := hB.toIsThin
  have hr := hBt.rimLevel_pos_lt
  set r₀ := C.rimLevel c ε
  obtain ⟨hLo, hcl, hout⟩ := isOpen_preimage_leaf hφ hL hx₀ hLd
  have hes : ∀ {r : ℝ}, 0 ≤ r → r < 1 → e * r ∈ Ioo (-1 : ℝ) 1 := fun {r} h1 h2 => by
    rcases he with rfl | rfl <;> constructor <;> linarith
  set a₀ : Ioo (-1 : ℝ) 1 := ⟨e * r₀, hes hr.1.le (by linarith [hr.2])⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have habs : |a₀.1| = r₀ := by
    show |e * r₀| = r₀
    rw [abs_mul, abs_of_pos hr.1]
    rcases he with rfl | rfl <;> simp
  have hea : e * a₀.1 = r₀ := by
    show e * (e * r₀) = r₀
    rw [← mul_assoc, hee, one_mul]
  have hga : ∀ l, ε / c ≤ Piece.cutGauge φ (C.window (l, a₀)).1 := fun l =>
    hBt.le_cutGauge_window hφ habs.ge
  obtain ⟨z₀, hz₀⟩ := hBt.exists_point_of_foot hφ (hga l₀)
  have hz₀G := hz₀.mem_cutBelow
  set F := connectedComponentIn (P.cutBelow φ c ε) z₀ with hFdef
  have hFG : F ⊆ P.cutBelow φ c ε := connectedComponentIn_subset _ _
  set F' := C.feet c ε F
  -- the circle at the height is in the component
  set S : Set P.edge := (fun l => C.window (l, a₀)) '' {l | 0 < P.sign l.1}
  have hS : IsPreconnected S := hR.image _
    (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_left a₀)).continuousOn
  have hSF : S ⊆ F' := hB.subset_feet_component hφ (mem_connectedComponentIn hz₀G) hz₀ hS
    ⟨l₀, hl₀, rfl⟩ (by rintro _ ⟨l, -, rfl⟩; exact hga l)
  have hwinF : ∀ (l : P.rim φ) (s : Ioo (-1 : ℝ) 1), 0 < P.sign l.1 → r₀ ≤ e * s.1 →
      C.window (l, s) ∈ F' := fun l s hl hs => by
    refine hB.window_mem_feet_component hφ (hSF ⟨l, hl, rfl⟩) ?_ ?_
    · show 0 < e * r₀ * s.1
      nlinarith [hr.1]
    · refine hs.trans ((le_abs_self _).trans (le_of_eq ?_))
      rcases he with rfl | rfl <;> simp
  -- the feet are in the leaf
  have hFL : ∀ x ∈ F', x.1 ∈ L := by
    obtain ⟨f, hf⟩ := hBt.exists_homeomorph_feet hφ hFG
    have : PreconnectedSpace F := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have := f.surjective.denseRange.preconnectedSpace f.continuous
    have hF' : IsPreconnected F' := isPreconnected_iff_preconnectedSpace.2 this
    refine hF'.subset_left_of_subset_union hLo
      (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) (fun y hy => ?_)
      ⟨_, hSF ⟨l₀, hl₀, rfl⟩, (hwin l₀ a₀).2 ⟨hl₀, hea.symm ▸ hr.1⟩⟩
    obtain ⟨w, -, hw⟩ := hy
    by_cases hc : y.1 ∈ closure L
    · refine .inl (hout _ hc fun h => ?_)
      have := hBt.le_cutGauge_of_foot hw
      rw [Piece.cutGauge, h.2, sub_self, map_zero] at this
      exact this.not_gt (div_pos hB.width_pos hB.height_pos)
    · exact .inr hc
  have hside : ∀ z ∈ F, P.height z = c → ∃ l, 0 < P.sign l.1 ∧
      C.IsFootOf c ε (C.window (l, a₀)) z := by
    intro z hz hh
    obtain ⟨l, s, t, -, -, -, hfoot, hs, -⟩ := hBt.exists_window_of_height_eq hφ (hFG hz).1 hh
    obtain ⟨hl, hes'⟩ := (hwin l s).1 (hFL _ ⟨z, hz, hfoot⟩)
    have : s = a₀ := Subtype.ext (by
      show s.1 = e * C.rimLevel c ε
      rw [← hs]
      rcases he with rfl | rfl
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring)
    exact ⟨l, hl, this ▸ hfoot⟩
  have hheight : ∀ {l z}, C.IsFootOf c ε (C.window (l, a₀)) z → P.height z = c := by
    intro l z hz
    obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hz.mem_cutBelow
    exact hge.2 (hx.foot_unique hz ▸ (hBt.cutGauge_window_le_iff hφ l a₀).2.2 habs)
  have hσ : ∀ x ∈ F', 0 < P.sign x.1 := fun x hx =>
    lt_of_lt_of_le C.margin_pos (C.margin_le_sign_leaf hd hL hLd (hFL x hx))
  obtain ⟨L', χ, ⟨x', hL', -, -⟩, -, hFL', hχ, hcl'⟩ := hB.exists_leaf_component hN hφ hσ he
    (fun z hz hh => by
      obtain ⟨l, -, hfoot⟩ := hside z hz hh
      obtain ⟨t, ht, rfl⟩ := hfoot
      rw [C.apply_collar_window l a₀ ht.pos.le, C.im_window, mul_left_comm, hea]
      exact mul_pos C.width_pos hr.1)
    ⟨z₀, mem_connectedComponentIn hz₀G, hheight hz₀⟩
  have hx₁ : C.window (l₀, a₀) ∈ F' := hSF ⟨l₀, hl₀, rfl⟩
  have hLL : L' = L := by
    have h1 := hFL' _ hx₁
    rcases hL' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have h2 : (C.window (l₀, a₀)).1 ∈ connectedComponentIn (P.rPlus \ P.rim φ) x₀ :=
        hL ▸ hFL _ hx₁
      rw [connectedComponentIn_eq h1, hL, connectedComponentIn_eq h2]
    · exact absurd (connectedComponentIn_subset _ _ h1).1.2 (hσ _ hx₁).not_ge
  refine ⟨z₀, hz₀G, χ, ?_, hχ, hLL ▸ hcl', hFL, hwinF⟩
  -- one boundary circle
  obtain ⟨hcs, hcon, hor, hbd⟩ := (hB.isLevelPart_below hφ).surface_component hN (x := z₀) hz₀G
  have hbd' : Subtype.val '' manifoldBoundary 2 F =
      {z | ∃ x ∈ S, C.IsFootOf c ε x z} := by
    erw [hbd]
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hh : P.height v.1 = c := by
        rcases mul_eq_zero.1
          (show (c - P.height v.1) * (P.height v.1 - ε / 8) = 0 from hv) with h | h
        · linarith
        · linarith [hB.width_div_le_height hφ (hFG v.2).1, hB.width_pos]
      obtain ⟨l, hl, hfoot⟩ := hside v.1 v.2 hh
      exact ⟨_, ⟨l, hl, rfl⟩, hfoot⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, hz⟩
      obtain ⟨w, hw, hwf⟩ := hSF ⟨l, hl, rfl⟩
      obtain rfl := hBt.point_unique hz hwf
      exact ⟨⟨z, hw⟩, show (c - P.height z) * (P.height z - ε / 8) = 0 by
        rw [hheight hz, sub_self, zero_mul], rfl⟩
  have : CompactSpace F := hcs
  have : ConnectedSpace F := hcon
  obtain ⟨k, b, hT, -, -⟩ := hor.exists_isSurfaceOfType
    (⟨z₀, mem_connectedComponentIn hz₀G⟩ : F)
  have hb : b = 1 := by
    refine hT.eq_one_of_isPreconnected ?_ (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
    · obtain ⟨v, hv, -⟩ := hbd'.ge ⟨_, ⟨l₀, hl₀, rfl⟩, hz₀⟩
      exact ⟨v, hv⟩
    · erw [hbd']
      exact hBt.isPreconnected_points hφ hS (by rintro _ ⟨l, -, rfl⟩; exact hga l)
  subst hb
  have := (hT.hasEulerChar one_pos).unique hχ
  simp only [surfaceEulerChar] at this
  omega

end Bounds.IsFine

end Canon.Sutured.CutCollar

end
