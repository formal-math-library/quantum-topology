import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.PlusPart

/-!
# The plus part of a thin cut near the edge

The plus part of a thin cut below the small height is, over the edge, the set of points of large
gauge at which the cut suture function is non-negative. Its part in the window on the negative
side of the rim shrinks to the rim, the rest to the plus part of the edge off a slab, and they
meet in the plus part of the rim times an interval. So it has the Euler characteristic of `R₊`.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.hasEulerChar_nearEdge`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- The feet of the plus part of the cut below the height. -/
def plusFeet (C : CutCollar P φ) (c ε : ℝ) : Set P.edge :=
  {x | ε / c < cutGauge φ x.1 ∧ ∃ t, IsOnCut C c ε x t ∧ 0 ≤ P.cutSign φ (C.collar (x, t))}

/-- Along a line of the window the gauge grows away from the rim. -/
theorem cutGauge_window_le (hφ : P.IsSheet φ) {l : P.rim φ} {s s' : Ioo (-1 : ℝ) 1}
    (h : |s.1| ≤ |s'.1|) :
    cutGauge φ (C.window (l, s)).1 ≤ cutGauge φ (C.window (l, s')).1 := by
  have hv : |(φ (C.window (l, s)).1).im| ≤ |(φ (C.window (l, s')).1).im| := by
    rw [C.im_window, C.im_window, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have := sq_im_sub_le_normSq_sub (CutCollar.norm_eq_one hφ _) (CutCollar.norm_eq_one hφ _)
    (C.re_window_pos l s) (C.re_window_pos l s') hv
  unfold cutGauge
  linarith [sq_le_sq.2 hv]

namespace IsThin

variable (hB : B.IsThin c ε)
include hB

/-- A point far from the rim is a foot when the suture function is above the level. -/
theorem mem_plusFeet_of_outer (hφ : P.IsSheet φ) {x : P.edge}
    (hx : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) (hs : C.margin / 4 ≤ P.sign x.1) :
    x ∈ plusFeet C c ε := by
  have hlt : ε / c < cutGauge φ x.1 := by
    by_cases hxw : x ∈ range C.window
    · refine lt_of_lt_of_le ?_ (sq_im_le_normSq_sub_one _)
      rw [div_lt_iff₀ hB.height_pos, ← sq_abs]
      nlinarith [hB.width_height, hB.width_pos,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [C.width_pos]) (hx hxw) 2)
          hB.height_pos.le]
    · exact hB.div_lt_cutGauge hxw
  obtain ⟨t, ht⟩ := hB.exists_isOnCut hφ hlt.le
  exact ⟨hlt, t, ht, (hB.cutSign_nonneg_iff_outer hφ ht hx).2
    (((le_abs_self _).trans (hB.abs_crossLevel_le hφ ht hx)).trans hs)⟩

omit hB in
/-- Off the middle slab points are far from the rim. -/
theorem width_le_of_notMem {J : Set ℝ} (hJ : Ioo (-(1 / 4) : ℝ) (1 / 4) ⊆ J) {x : P.edge}
    (hx : x ∉ C.slab J) : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im| := fun hm => by
  by_contra hlt
  obtain ⟨hw, hre⟩ := (C.mem_range_window_iff x).1 hm
  have h := abs_lt.1 (not_le.1 hlt)
  have hW := C.width_pos
  exact hx ⟨hre, hJ ⟨by rw [lt_div_iff₀ hW]; linarith, by rw [div_lt_iff₀ hW]; linarith⟩⟩

/-- In a region kept by the band and far from the rim the feet have the Euler characteristic of
the points with suture function at least a quarter of the margin. -/
theorem hasEulerChar_plusFeet_inter_iff [T2Space N] (hφ : P.IsSheet φ) {Z : Set P.edge}
    (hZ : ∀ a s s', C.band (a, s) ∈ Z → C.band (a, s') ∈ Z)
    (hfar : ∀ x ∈ Z, x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) {χ : ℤ} :
    HasEulerChar ↥(Z ∩ plusFeet C c ε) χ ↔
      HasEulerChar ↥(Z ∩ {x | C.margin / 4 ≤ P.sign x.1}) χ := by
  refine C.hasEulerChar_iff_of_band inter_subset_left (fun x hx => ?_)
    (fun x hx hs => ⟨hx, hB.mem_plusFeet_of_outer hφ (hfar x hx) hs⟩) fun a s s' hs hss => ?_
  · obtain ⟨hxZ, -, t, ht, hc⟩ := hx
    have := (hB.cutSign_nonneg_iff_outer hφ ht (hfar x hxZ)).1 hc
    linarith [(abs_le.1 (hB.abs_crossLevel_le hφ ht (hfar x hxZ))).1]
  · obtain ⟨hsZ, hlt, t, ht, hc⟩ := hs
    have hs'Z := hZ a s s' hsZ
    by_cases hw : C.band (a, s) ∈ range C.window
    · have he := C.apply_band_eq (s' := s') hw
      have hw' : C.band (a, s') ∈ range C.window := by
        rw [C.mem_range_window_iff] at hw ⊢
        rwa [he]
      have hlt' : ε / c < cutGauge φ (C.band (a, s')).1 := by
        unfold cutGauge at hlt ⊢
        rwa [he]
      obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ hlt'.le
      refine ⟨hs'Z, hlt', t', ht', (hB.cutSign_nonneg_iff_outer hφ ht' (hfar _ hs'Z)).2 ?_⟩
      have h1 := (hB.cutSign_nonneg_iff_outer hφ ht (hfar _ hsZ)).1 hc
      rw [crossLevel_eq_of_mem hw ht.pos.le] at h1
      rw [crossLevel_eq_of_mem hw' ht'.pos.le, show cutGauge φ (C.band (a, s')).1 =
        cutGauge φ (C.band (a, s)).1 by simp only [cutGauge, he], he]
      refine h1.trans ?_
      rw [C.sign_band, C.sign_band]
      exact mul_le_mul_of_nonneg_left hss C.margin_pos.le
    · have hw' : C.band (a, s') ∉ range C.window := fun hw' => hw <| by
        have he := C.apply_band_eq (s' := s) hw'
        rw [C.mem_range_window_iff] at hw' ⊢
        rwa [he]
      obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ (hB.div_lt_cutGauge hw').le
      exact ⟨hs'Z, hB.div_lt_cutGauge hw', t', ht',
        hB.cutSign_nonneg_band hφ ht ht' hw hw' hss hc⟩

/-- The feet in the window on the negative side of the rim shrink to the rim. -/
theorem hasEulerChar_plusFeet_negative (hφ : P.IsSheet φ) {χ : ℤ}
    (hrim : HasEulerChar (P.rim φ) χ) :
    HasEulerChar ↥(C.slab (Ioo (-(1 / 2)) 0) ∩ plusFeet C c ε) χ := by
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hw := C.width_pos
  set r := Real.sqrt (2 * ε / c) / C.width with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r < 1 / 2 := by
    rw [hr, div_lt_iff₀ hw, Real.sqrt_lt' (by positivity), div_lt_iff₀ hc]
    nlinarith [hB.width_height, mul_pos hc (pow_pos hw 2)]
  set a : Ioo (-1 : ℝ) 1 := ⟨-r, by linarith, by linarith⟩
  have hu : ∀ l, |(φ (C.window (l, a)).1).im| = Real.sqrt (2 * ε / c) := fun l => by
    rw [C.im_window, abs_mul, abs_of_pos hw, show |a.1| = r by
      show |-r| = r
      rw [abs_neg, abs_of_pos hr0], hr, mul_div_cancel₀ _ hw.ne']
  have hsq : ∀ l, (φ (C.window (l, a)).1).im ^ 2 = 2 * ε / c := fun l => by
    rw [← sq_abs, hu, Real.sq_sqrt (by positivity)]
  have hnear : ∀ l (s : Ioo (-1 : ℝ) 1), s.1 < 0 → -r ≤ s.1 →
      ε / c < cutGauge φ (C.window (l, s)).1 → C.window (l, s) ∈ plusFeet C c ε := by
    intro l s hs hsr hlt
    obtain ⟨t, ht⟩ := hB.exists_isOnCut hφ hlt.le
    refine ⟨hlt, t, ht, hB.cutSign_nonneg_near hφ ht hs ?_⟩
    rw [← sq_abs, C.im_window, abs_mul, abs_of_pos hw, abs_of_neg hs]
    calc (C.width * -s.1) ^ 2 ≤ (C.width * r) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hw.le (by linarith))
            (mul_le_mul_of_nonneg_left (by linarith) hw.le) 2
      _ = 2 * ε / c := by rw [hr, mul_div_cancel₀ _ hw.ne', Real.sq_sqrt (by positivity)]
      _ ≤ _ := by
          rw [div_le_div_iff_of_pos_right hc]
          linarith
  have hgauge : ∀ l, ε / c < cutGauge φ (C.window (l, a)).1 := fun l => by
    refine lt_of_lt_of_le ?_ (sq_im_le_normSq_sub_one _)
    rw [hsq, div_lt_div_iff_of_pos_right hc]
    linarith
  set F : Set (P.rim φ × Ioo (-1 : ℝ) 1) :=
    {p | p.2.1 ∈ Ioo (-(1 / 2)) 0 ∧ C.window p ∈ plusFeet C c ε}
  have h := hasEulerChar_of_star C.isOpenEmbedding_window.isEmbedding (F := F) a
    (fun l => ⟨⟨show -(1 / 2) < -r by linarith, show -r < 0 by linarith⟩,
      hnear l a (show -r < 0 by linarith) le_rfl (hgauge l)⟩)
    (fun l s s' hs hs' => by
      have hmem : s'.1 ∈ uIcc s.1 (-r) := by
        rcases le_total s a with hsa | hsa
        · rw [uIcc_of_le hsa] at hs'
          exact Icc_subset_uIcc ⟨hs'.1, hs'.2⟩
        · rw [uIcc_of_ge hsa] at hs'
          exact Icc_subset_uIcc' ⟨hs'.1, hs'.2⟩
      have hs'J : s'.1 ∈ Ioo (-(1 / 2)) (0 : ℝ) :=
        ordConnected_Ioo.uIcc_subset hs.1 ⟨by linarith, by linarith⟩ hmem
      refine ⟨hs'J, ?_⟩
      obtain ⟨hlt, t, ht, hct⟩ := hs.2
      have hlt' : ε / c < cutGauge φ (C.window (l, s')).1 := by
        have hr' : |a.1| = r := by
          show |-r| = r
          rw [abs_neg, abs_of_pos hr0]
        rcases le_or_gt s'.1 (-r) with h1 | h1
        · refine lt_of_lt_of_le (hgauge l) (cutGauge_window_le hφ ?_)
          rw [hr', abs_of_neg hs'J.2]
          linarith
        · refine lt_of_lt_of_le hlt (cutGauge_window_le hφ ?_)
          rw [abs_of_neg hs.1.2, abs_of_neg hs'J.2]
          rcases le_total s.1 (-r) with h2 | h2
          · rw [uIcc_of_le h2] at hmem
            linarith [hmem.2]
          · rw [uIcc_of_ge h2] at hmem
            linarith [hmem.2]
      by_cases hnr : -r ≤ s'.1
      · exact hnear l s' hs'J.2 hnr hlt'
      · obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ hlt'.le
        refine ⟨hlt', t', ht', hB.cutSign_nonneg_left hφ ht' ht ?_ hs'J.2 hct⟩
        rcases le_total s.1 (-r) with h2 | h2
        · rw [uIcc_of_le h2] at hmem; exact hmem.1
        · rw [uIcc_of_ge h2] at hmem; linarith [hmem.1, not_le.1 hnr])
    hrim
  rwa [show C.window '' F = C.slab (Ioo (-(1 / 2)) 0) ∩ plusFeet C c ε from Set.ext fun x =>
    ⟨by rintro ⟨⟨l, s⟩, ⟨hs, hx⟩, rfl⟩; exact ⟨C.window_mem_slab_iff.2 hs, hx⟩, fun hx => by
      obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab
        (Ioo_subset_Ioo (by norm_num) (by norm_num)) hx.1
      exact ⟨(l, s), ⟨hs, hx.2⟩, rfl⟩⟩] at h

/-- The plus part of the cut below the height has the Euler characteristic of `R₊`. -/
theorem hasEulerChar_nearEdge [T2Space N] (hφ : P.IsSheet φ) {ℓ b : ℤ}
    (hrim : HasEulerChar (P.rim φ) 0)
    (hℓ : HasEulerChar ↥{l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ℓ)
    (hb : HasEulerChar
      ↥((C.slab (Ico (-(1 / 4)) (3 / 8)))ᶜ ∩ {x | C.margin / 4 ≤ P.sign x.1}) b) :
    HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ P.height z < c ∧ 0 ≤ P.cutSign φ z} (b - ℓ) := by
  have := compactSpace_rim hφ
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hw := C.width_pos
  set X := plusFeet C c ε
  set G : Set P.edge := C.slab (Icc (-(1 / 4)) 0)
  set W : Set P.edge := C.slab (Ioo (-(1 / 2)) 0)
  set F : Set P.edge := C.slab (Ico (-(1 / 4)) (3 / 8))
  have hFsub : Ico (-(1 / 4) : ℝ) (3 / 8) ⊆ Ioo (-1) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmidsub : Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ⊆ Ioo (-1) 1 :=
    Ioo_subset_Ioo (by norm_num) (by norm_num)
  -- no foot on the rim
  have hne : ∀ x ∈ X, ∀ l s, C.window (l, s) = x → s.1 ≠ 0 := by
    rintro x hx l s rfl h0
    have hd : cutGauge φ (C.window (l, s)).1 ≤ 0 := by
      refine (normSq_sub_one_le_two_mul (CutCollar.norm_eq_one hφ _)
        (C.re_window_pos l s).le).trans_eq ?_
      rw [C.im_window, h0, mul_zero]
      ring
    linarith [hx.1, div_pos hε hc]
  -- far from the rim
  have hOut : HasEulerChar ↥(Fᶜ ∩ X) b :=
    (hB.hasEulerChar_plusFeet_inter_iff hφ (fun a s s' h => C.band_notMem_slab hFsub s' h)
      (fun x hx => width_le_of_notMem (J := Ico (-(1 / 4)) (3 / 8))
        (fun r hr => ⟨hr.1.le, lt_trans hr.2 (by norm_num)⟩) hx)).2 hb
  set half : P.rim φ × Ioo (-1 : ℝ) 1 → P.edge := fun p =>
    C.window (p.1, ⟨(p.2.1 + 1) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hhalf : IsOpenEmbedding half := by
    let g : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun s =>
      ⟨(s.1 + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
    show IsOpenEmbedding (C.window ∘ Prod.map id g)
    refine C.isOpenEmbedding_window.comp (IsOpenEmbedding.id.prodMap ?_)
    refine IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact (((Homeomorph.addRight (1 : ℝ)).trans
      (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num))).isOpenEmbedding).comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal
  set v := Real.sqrt (ε / (2 * c)) / C.width with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 2 * v - 1 < -(1 / 4) := by
    have : v < 3 / 8 := by
      rw [hv, div_lt_iff₀ hw, Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith [hB.width_height, mul_pos hc (pow_pos hw 2)]
    linarith
  have hRight : HasEulerChar ↥(Gᶜ ∩ X) b := by
    refine (hasEulerChar_push_iff hhalf (X := Gᶜ ∩ X) ⟨-(1 / 4), by norm_num⟩
      ⟨2 * v - 1, by linarith, by linarith⟩ (fun p hp _ => ?_) fun l s s' hs _ hss _ => ?_).1 ?_
    · show 2 * v - 1 ≤ p.2.1
      have h1 := hp.2.1
      have h2 : cutGauge φ (half p).1 ≤ 2 * (φ (half p).1).im ^ 2 :=
        normSq_sub_one_le_two_mul (CutCollar.norm_eq_one hφ _) (C.re_window_pos _ _).le
      have h3 : (φ (half p).1).im = C.width * ((p.2.1 + 1) / 2) := C.im_window _ _
      rw [h3] at h2
      have h4 : ε / (2 * c) ≤ (C.width * ((p.2.1 + 1) / 2)) ^ 2 := by
        rw [show ε / (2 * c) = ε / c / 2 by field_simp]
        linarith
      have h5 : Real.sqrt (ε / (2 * c)) ≤ C.width * ((p.2.1 + 1) / 2) :=
        Real.sqrt_le_iff.2 ⟨mul_nonneg hw.le (by linarith [p.2.2.1]), h4⟩
      have h6 : v ≤ (p.2.1 + 1) / 2 := by
        rw [hv, div_le_iff₀ hw]; linarith
      linarith
    · obtain ⟨hlt, t, ht, hct⟩ := hs.2
      have hss' : s.1 ≤ s'.1 := hss
      have habs : |(s.1 + 1) / 2| ≤ |(s'.1 + 1) / 2| := by
        rw [abs_of_nonneg (by linarith [s.2.1]), abs_of_nonneg (by linarith [s'.2.1])]
        linarith
      have hlt' : ε / c < cutGauge φ (half (l, s')).1 :=
        lt_of_lt_of_le hlt (cutGauge_window_le hφ habs)
      obtain ⟨t', ht'⟩ := hB.exists_isOnCut hφ hlt'.le
      exact ⟨fun h => by
          have := (C.window_mem_slab_iff.1 h).2
          simp only at this
          linarith [s'.2.1],
        hlt', t', ht', hB.cutSign_nonneg_right hφ ht ht' (by simp only; linarith)
          (by simp only; linarith [s.2.1]) hct⟩
    · rw [show (Gᶜ ∩ X) \ half '' {p | p.2 < (⟨-(1 / 4), by norm_num⟩ : Ioo (-1 : ℝ) 1)} =
        Fᶜ ∩ X from Set.ext fun x => ⟨fun hx => ⟨?_, hx.1.2⟩, fun hx =>
          ⟨⟨fun h => hx.1 ⟨h.1, h.2.1, lt_of_le_of_lt h.2.2 (by norm_num)⟩, hx.2⟩, ?_⟩⟩]
      · exact hOut
      · intro hF
        obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab hFsub hF
        rcases le_or_gt s.1 0 with h | h
        · exact hx.1.1 (C.window_mem_slab_iff.2 ⟨hs.1, h⟩)
        · refine hx.2 ⟨(l, ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩), ?_, ?_⟩
          · show 2 * s.1 - 1 < -(1 / 4)
            linarith [hs.2]
          · simp only [half]
            congr 2
            exact Subtype.ext (by ring)
      · rintro ⟨⟨l, s⟩, hs, rfl⟩
        have h1 : s.1 < -(1 / 4) := hs
        exact hx.1 (C.window_mem_slab_iff.2
          ⟨by simp only; linarith [s.2.1], by simp only; linarith⟩)
  -- the cover
  have hmid : HasEulerChar ↥((X ∩ Gᶜ) ∩ (X ∩ W)) ℓ := by
    rw [show (X ∩ Gᶜ) ∩ (X ∩ W) = C.slab (Ioo (-(1 / 2)) (-(1 / 4))) ∩ X from Set.ext fun x =>
      ⟨fun hx => ⟨⟨hx.2.2.1, hx.2.2.2.1, not_le.1 fun h => hx.1.2 ⟨hx.2.2.1, h, hx.2.2.2.2.le⟩⟩,
          hx.1.1⟩,
        fun hx => ⟨⟨hx.2, fun h => absurd h.2.1 (not_le.2 hx.1.2.2)⟩, hx.2, hx.1.1, hx.1.2.1,
          by linarith [hx.1.2.2]⟩⟩]
    refine (hB.hasEulerChar_plusFeet_inter_iff hφ (fun a s s' h => C.band_mem_slab hmidsub s' h)
      fun x hx _ => ?_).2 (C.hasEulerChar_slab_inter hmidsub ordConnected_Ioo
        ⟨-(3 / 8), by norm_num⟩ hℓ)
    have h1 := hx.2.2
    rw [div_lt_iff₀ hw] at h1
    rw [abs_of_neg (by linarith)]
    linarith
  have hX : HasEulerChar X (b + 0 - ℓ) :=
    (HasEulerChar.of_cover_subset (A := X) (U := X ∩ Gᶜ) (V := X ∩ W)
      (C.isClosed_slab hφ (by norm_num) (by norm_num)).isOpen_compl (C.isOpen_slab hφ isOpen_Ioo)
      (inter_comm _ _) (inter_comm _ _)
      (fun x hx => by
        by_cases h : x ∈ G
        · refine Or.inr ⟨hx, h.1, lt_of_lt_of_le (by norm_num) h.2.1, ?_⟩
          obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab
            (Icc_subset_Ioo (by norm_num) (by norm_num)) h
          rw [C.im_window, mul_div_cancel_left₀ _ hw.ne']
          exact lt_of_le_of_ne hs.2 (hne _ hx l s rfl)
        · exact Or.inl ⟨hx, h⟩)
      hmid).1 (by rwa [inter_comm]) (by
        rw [inter_comm]; exact hB.hasEulerChar_plusFeet_negative hφ hrim)
  rw [show b - ℓ = b + 0 - ℓ by ring]
  -- over the edge
  obtain ⟨e, he⟩ := hB.exists_project hφ
  let i : {z | P.cutHeight φ ε z = 0 ∧ P.height z < c ∧ 0 ≤ P.cutSign φ z} →
      {z // 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0} := fun z =>
    ⟨z.1, (P.cutHeight_nonneg_subset hε (show 0 ≤ P.cutHeight φ ε z.1 by rw [z.2.1])).1.le,
      z.2.2.1.le, z.2.1⟩
  have hto : ∀ z, (e (i z)).1 ∈ X := fun z => by
    obtain ⟨t, ht, htz⟩ := he (i z)
    refine ⟨(hB.gauge_of_isOnCut ht).2.1 ?_, t, ht, htz ▸ z.2.2.2⟩
    have h1 : P.height (C.collar ((e (i z)).1, t)) < c := by rw [htz]; exact z.2.2.1
    rwa [C.height_collar] at h1
  have hinv : ∀ x : X, (e.symm ⟨x.1, x.2.1.le⟩).1 ∈
      {z | P.cutHeight φ ε z = 0 ∧ P.height z < c ∧ 0 ≤ P.cutSign φ z} := fun x => by
    set w := e.symm ⟨x.1, x.2.1.le⟩
    obtain ⟨hlt, t, ht, hct⟩ := x.2
    obtain ⟨t', ht', htw⟩ := he w
    rw [show (e w).1 = x.1 by simp [w]] at ht' htw
    have hteq := hB.isOnCut_unique ht' ht
    subst hteq
    refine ⟨w.2.2.2, ?_, htw ▸ hct⟩
    show P.height w.1 < c
    rw [← htw, C.height_collar]
    exact (hB.gauge_of_isOnCut ht').2.2 hlt
  refine hX.of_homeomorph (Homeomorph.symm
    { toFun := fun z => ⟨(e (i z)).1, hto z⟩
      invFun := fun x => ⟨(e.symm ⟨x.1, x.2.1.le⟩).1, hinv x⟩
      left_inv := fun z => Subtype.ext (by simp [i])
      right_inv := fun x => Subtype.ext (by simp [i])
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp (continuous_subtype_val.subtype_mk fun z => (i z).2))).subtype_mk hto
      continuous_invFun := (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.1.le))).subtype_mk
          hinv })

end IsThin

end Canon.Sutured.CutCollar.Bounds

end
