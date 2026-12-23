import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapRim
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerLines

/-!
# A thin gap across the rim

Below the height and away from the sutures the zeros of the suture function of a thin gap are a
graph over a part of `rim × [0, 1)` that is star shaped about the point with imaginary part the
square root of the width. So this part has the Euler characteristic of the rim away from the
sutures, and the zeros over that point form a copy of it.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGapThin.hasEulerChar_gap_rim`
* `Canon.Sutured.CutCollar.Bounds.IsGapThin.exists_section`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsGapThin

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {L c δ : ℝ}
  (hB : B.IsGapThin L c δ)
include hB

/-- There is a point of the window whose imaginary part is the square root of the width. -/
theorem exists_sqrt_width : ∃ a : Ioo (-1 : ℝ) 1, 0 < a.1 ∧ C.width * a = Real.sqrt δ := by
  have hw := C.width_pos
  have h : Real.sqrt δ < C.width := by
    rw [Real.sqrt_lt' hw]
    have h1 := mul_le_of_le_one_left (pow_pos hw 4).le C.margin_le_one
    have h2 : C.width ^ 4 ≤ C.width ^ 2 :=
      pow_le_pow_of_le_one hw.le C.width_lt_one.le (by norm_num)
    linarith [hB.width_window, hB.width_pos]
  have h0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hB.width_pos
  exact ⟨⟨Real.sqrt δ / C.width, lt_of_lt_of_le (by norm_num) (div_pos h0 hw).le,
    (div_lt_one hw).2 h⟩, div_pos h0 hw, mul_div_cancel₀ _ hw.ne'⟩

/-- A zero below the height away from the sutures lies on a line over the window, on the side
given by the sign of the suture function. -/
theorem exists_rim_form (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.gapSurface φ δ)
    (hh : P.height z ≤ c) (hs : C.margin / 4 ≤ |P.sign z|) :
    ∃ (l : P.rim φ) (r t : Ioo (-1 : ℝ) 1),
      0 < r.1 ∧ C.rimPoint l r t = z ∧ C.margin / 4 ≤ |P.sign l.1| := by
  have hm := C.margin_pos
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hz.1
    (by linarith [hB.height_lt_depth, hB.height_pos])
  rw [C.height_collar] at hh
  obtain ⟨⟨l, s⟩, rfl⟩ := hB.mem_range_window hφ hz hh hs
  have ht : 0 ≤ t.1 := nonneg_of_mul_nonneg_right (C.height_collar _ t ▸ hz.1) C.depth_pos
  have hl : C.margin / 4 ≤ |P.sign l.1| := (C.le_abs_sign_line_iff (by linarith) l s t).1 hs
  set σ := P.sign (C.collar (C.window (l, s), t))
  have hA := gapWeight_pos hB.width_pos hz.2.1
  have e := hz.2.2
  simp only [gapSign] at e
  rw [show (φ (C.collar (C.window (l, s), t))).im = C.width * s by
    rw [C.apply_collar_of_mem ⟨_, rfl⟩ ht, C.im_window]] at e
  set A := cutGauge φ (C.collar (C.window (l, s), t)) + δ -
    cutGauge φ (C.collar (C.window (l, s), t)) * P.height (C.collar (C.window (l, s), t))
  set h := P.height (C.collar (C.window (l, s), t))
  have hpos := C.pos_sign_line_iff l s t
  rcases lt_trichotomy s.1 0 with hs0 | hs0 | hs0
  · have hσ : σ ≤ 0 := by
      by_contra hσ
      nlinarith [mul_pos (not_le.1 hσ) hA,
        mul_nonpos_of_nonneg_of_nonpos hz.1 (mul_neg_of_pos_of_neg C.width_pos hs0).le]
    refine ⟨l, ⟨-s.1, by linarith [s.2.2], by linarith [s.2.1]⟩, t, neg_pos.2 hs0, ?_, hl⟩
    rw [rimPoint, rimSide, if_neg (fun hl => hσ.not_gt (hpos.2 hl))]
    simp
  · rw [hs0, mul_zero, mul_zero, sub_zero] at e
    have h0 : σ = 0 := (mul_eq_zero.1 e).resolve_right hA.ne'
    rw [h0, abs_zero] at hs
    linarith
  · have hσ : 0 < σ := by
      by_contra hσ
      have h1 : 0 ≤ h * (C.width * s) := mul_nonneg hz.1 (mul_pos C.width_pos hs0).le
      have h2 : σ * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hσ) hA.le
      have h3 : σ = 0 := (mul_eq_zero.1 (by linarith : σ * A = 0)).resolve_right hA.ne'
      rw [h3, abs_zero] at hs
      linarith
    refine ⟨l, s, t, hs0, ?_, hl⟩
    rw [rimPoint, rimSide, if_pos (hpos.1 hσ)]

/-- Over the point with imaginary part the square root of the width there is a zero. -/
theorem exists_rimPoint_section (hφ : P.IsSheet φ) {l : P.rim φ}
    (hl : C.margin / 4 ≤ |P.sign l.1|) {a : Ioo (-1 : ℝ) 1} (ha : C.width * a = Real.sqrt δ) :
    ∃ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ C.depth * t < c ∧
      C.rimPoint l a t ∈ P.gapSurface φ δ := by
  have hc := hB.height_pos
  have hD := C.depth_pos
  let T : Ioo (-1 : ℝ) 1 := ⟨c / C.depth, lt_of_lt_of_le (by norm_num) (div_pos hc hD).le,
    (div_lt_one hD).2 (by linarith [hB.height_lt_depth])⟩
  have hT : C.depth * T = c := mul_div_cancel₀ _ hD.ne'
  obtain ⟨hd, hv⟩ := hB.rimValue_section_neg (l := l) hφ hT ha
  exact hB.exists_rimPoint_of_value_le hl (div_pos hc hD).le hT.le
    (by rw [hT]; exact (le_div_iff₀ hc).1 hd) hv.le fun h => absurd h hv.ne

/-- The zeros below the height away from the sutures embed in the product of the rim and the
lines. -/
theorem exists_gapRimCoord [T2Space N] (hφ : P.IsSheet φ) :
    ∃ q : ↥(P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|}) →
        P.rim φ × Ioo (-1 : ℝ) 1, IsClosedEmbedding q ∧
      (∀ z, ∃ t, C.rimPoint (q z).1 (q z).2 t = z.1 ∧ 0 < (q z).2.1 ∧
        C.margin / 4 ≤ |P.sign (q z).1.1|) ∧
      ∀ z l r t, 0 ≤ r.1 → C.margin / 4 ≤ |P.sign l.1| → C.rimPoint l r t = z.1 →
        q z = (l, r) := by
  set K : Set N := P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|}
  have : CompactSpace K := isCompact_iff_compactSpace.1 <|
    (isCompact_gapSurface hφ.contMDiff δ).inter_right
      ((isClosed_le P.continuous_height continuous_const).inter
        (isClosed_le continuous_const P.continuous_sign.abs))
  choose l r t hr hp hl using fun z : K => hB.exists_rim_form hφ z.2.1 z.2.2.1 z.2.2.2
  have hc1 : Continuous fun z => (C.window (l z, rimSide (l z) (r z)), t z) :=
    C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
      (continuous_subtype_val.congr fun z => (hp z).symm)
  have hc2 : Continuous fun z => (l z, rimSide (l z) (r z)) :=
    C.isOpenEmbedding_window.isEmbedding.continuous_iff.2 hc1.fst
  have hrc : Continuous r := by
    refine IsEmbedding.subtypeVal.continuous_iff.2 ((continuous_subtype_val.comp hc2.snd).abs.congr
      fun z => ?_)
    show |(rimSide (l z) (r z) : ℝ)| = r z
    rw [abs_rimSide, abs_of_pos (hr z)]
  have hinj : ∀ z l' r' t', 0 ≤ r'.1 → C.rimPoint l' r' t' = (z : K).1 →
      (l z, r z) = (l', r') := fun z l' r' t' hr' h => by
    have h1 := C.isOpenEmbedding_collar.injective ((hp z).trans h.symm)
    have h2 := C.isOpenEmbedding_window.injective (congrArg Prod.fst h1 :)
    have h3 : |(rimSide (l z) (r z) : ℝ)| = |(rimSide l' r' : ℝ)| :=
      congrArg (fun p => |(p.2 : ℝ)|) h2
    rw [abs_rimSide, abs_rimSide, abs_of_pos (hr z), abs_of_nonneg hr'] at h3
    exact Prod.ext (congrArg Prod.fst h2 :) (Subtype.ext h3)
  have hqi : Injective fun z => (l z, r z) := fun z z' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : l z = l z' := h1
    have h2' : r z = r z' := h2
    have ht : t z = t z' := hB.rimPoint_unique (hl z) (hr z).le (by rw [hp z]; exact z.2.1)
      (by rw [h1', h2', hp z']; exact z'.2.1)
      (by
        have := z.2.2.1
        rwa [← hp z, rimPoint, C.height_collar] at this)
      (by
        have := z'.2.2.1
        rwa [← hp z', rimPoint, C.height_collar] at this)
    exact Subtype.ext (by rw [← hp z, ← hp z', h1', h2', ht])
  exact ⟨fun z => (l z, r z), (hc2.fst.prodMk hrc).isClosedEmbedding hqi,
    fun z => ⟨t z, hp z, hr z, hl z⟩, fun z l' r' t' hr' _ h => hinj z l' r' t' hr' h⟩

omit hB in
/-- A point of the product is reached when it has a zero below the height. -/
theorem mem_rimPart_of_rimPoint {l : P.rim φ}
    (hl : C.margin / 4 ≤ |P.sign l.1|) {r t : Ioo (-1 : ℝ) 1}
    (hz : C.rimPoint l r t ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c) :
    C.rimPoint l r t ∈ P.gapSurface φ δ ∩
      {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|} :=
  ⟨hz, show P.height (C.collar _) ≤ c from (C.height_collar _ _).trans_le ht,
    (C.le_abs_sign_line_iff (by linarith [C.margin_pos]) _ _ _).2 hl⟩

/-- The part away from the sutures, and that part of it near them, have the Euler characteristics
of the same parts of the rim. -/
theorem hasEulerChar_gap_rim [T2Space N] (hφ : P.IsSheet φ) {J : Set ℝ}
    (hJ : J = Ioi (C.margin / 4) ∨ J = Ioo (C.margin / 4) (3 * C.margin / 8)) {χ : ℤ}
    (hL : HasEulerChar ↥{l : P.rim φ | |P.sign l.1| ∈ J} χ) :
    HasEulerChar ↥(P.gapSurface φ δ ∩ {z | P.height z < c ∧ |P.sign z| ∈ J}) χ := by
  have hm := C.margin_pos
  have hJ' : ∀ v ∈ J, C.margin / 4 ≤ v := by
    rcases hJ with rfl | rfl
    · exact fun v hv => le_of_lt hv
    · exact fun v hv => hv.1.le
  have hline : ∀ (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1),
      |P.sign (C.collar (C.window (l, s), t))| ∈ J ↔ |P.sign l.1| ∈ J := by
    rcases hJ with rfl | rfl <;> intro l s t
    · exact C.lt_abs_sign_line_iff (by linarith) l s t
    · refine and_congr (C.lt_abs_sign_line_iff (by linarith) l s t) ?_
      rw [← not_le, ← not_le, C.le_abs_sign_line_iff (by linarith) l s t]
  obtain ⟨q, hq, hqt, hqu⟩ := hB.exists_gapRimCoord hφ
  obtain ⟨a, ha0, ha⟩ := hB.exists_sqrt_width
  set W : Set N := P.gapSurface φ δ ∩ {z | P.height z < c ∧ |P.sign z| ∈ J}
  have hWK : W ⊆ P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|} :=
    fun z hz => ⟨hz.1, le_of_lt hz.2.1, hJ' _ hz.2.2⟩
  set e : {l : P.rim φ | |P.sign l.1| ∈ J} × Ioo (-1 : ℝ) 1 → P.rim φ × Ioo (-1 : ℝ) 1 :=
    Prod.map Subtype.val id
  set F : Set ({l : P.rim φ | |P.sign l.1| ∈ J} × Ioo (-1 : ℝ) 1) :=
    {p | 0 ≤ p.2.1 ∧ ∃ t : Ioo (-1 : ℝ) 1, C.depth * t < c ∧
      C.rimPoint p.1.1 p.2 t ∈ P.gapSurface φ δ}
  have himage : q '' (Subtype.val ⁻¹' W) = e '' F := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, hr, -⟩ := hqt z
      have h2 := hz.2.2
      rw [← ht, rimPoint, hline] at h2
      refine ⟨(⟨(q z).1, h2⟩, (q z).2), ⟨hr.le, t, ?_, by rw [ht]; exact z.2.1⟩, rfl⟩
      have h1 := hz.2.1
      rwa [← ht, rimPoint, C.height_collar] at h1
    · rintro ⟨⟨l, r⟩, ⟨hr, t, ht, hz⟩, rfl⟩
      refine ⟨⟨_, mem_rimPart_of_rimPoint (hJ' _ l.2) hz ht.le⟩,
        ⟨hz, show P.height (C.collar _) < c by rwa [C.height_collar], (hline _ _ _).2 l.2⟩,
        hqu _ _ _ t hr (hJ' _ l.2) rfl⟩
  have h := hasEulerChar_of_star (IsEmbedding.subtypeVal.prodMap IsEmbedding.id : IsEmbedding e)
    (F := F) a
    (fun l => ⟨ha0.le, (hB.exists_rimPoint_section hφ (hJ' _ l.2) ha).imp fun t ht => ht.2⟩)
    (fun l s s' hs hss => by
      have hmem : s'.1 ∈ uIcc s.1 a.1 := by
        rcases le_total s a with h | h
        · rw [uIcc_of_le h] at hss
          exact Icc_subset_uIcc ⟨hss.1, hss.2⟩
        · rw [uIcc_of_ge h] at hss
          exact Icc_subset_uIcc' ⟨hss.1, hss.2⟩
      obtain ⟨hs0, t, ht, hz⟩ := hs
      exact ⟨(le_inf hs0 ha0.le).trans hmem.1,
        (hB.exists_rimPoint_between hφ (hJ' _ l.2) ha hs0 hz ht hmem).imp fun t ht => ht.2⟩)
    hL
  exact h.of_homeomorph (((subsetHomeomorph hWK).trans (hq.isEmbedding.homeomorphImage _)).trans
    (Homeomorph.setCongr himage)).symm

/-- The zeros over the point with imaginary part the square root of the width depend continuously
on the point of the rim, and every zero below the height away from the sutures is joined to the
one over its point of the rim. -/
theorem exists_section [T2Space N] (hφ : P.IsSheet φ) :
    ∃ S T : {l : P.rim φ // C.margin / 4 ≤ |P.sign l.1|} → Ioo (-1 : ℝ) 1,
      Continuous (fun l => C.collar (C.window (l.1, S l), T l)) ∧
      (∀ l, 0 ≤ (T l).1 ∧ C.depth * (T l).1 < c ∧
        C.collar (C.window (l.1, S l), T l) ∈ P.gapSurface φ δ) ∧
      ∀ z ∈ P.gapSurface φ δ, P.height z < c → C.margin / 4 ≤ |P.sign z| → ∃ l,
        C.collar (C.window (l.1, S l), T l) ∈ connectedComponentIn (P.gapSurface φ δ) z := by
  obtain ⟨q, hq, hqt, hqu⟩ := hB.exists_gapRimCoord hφ
  obtain ⟨a, ha0, ha⟩ := hB.exists_sqrt_width
  choose T hT0 hTc hTz using fun l : {l : P.rim φ // C.margin / 4 ≤ |P.sign l.1|} =>
    hB.exists_rimPoint_section hφ l.2 ha
  have hTq : ∀ l, ∀ h, q ⟨C.rimPoint l.1 a (T l), h⟩ = (l.1, a) := fun l h =>
    hqu _ _ _ (T l) ha0.le l.2 rfl
  refine ⟨fun l => rimSide l.1 a, T, ?_, fun l => ⟨hT0 l, hTc l, hTz l⟩, fun z hz hzc hzs => ?_⟩
  · have h : Continuous fun l => (⟨C.rimPoint l.1 a (T l),
        mem_rimPart_of_rimPoint l.2 (hTz l) (hTc l).le⟩ :
        ↥(P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|})) :=
      hq.isEmbedding.continuous_iff.2
        ((continuous_subtype_val.prodMk continuous_const).congr fun l => (hTq l _).symm)
    exact continuous_subtype_val.comp h
  · obtain ⟨t, ht, hr, hl⟩ := hqt ⟨z, hz, hzc.le, hzs⟩
    set l := (q ⟨z, hz, hzc.le, hzs⟩).1
    set r := (q ⟨z, hz, hzc.le, hzs⟩).2
    refine ⟨⟨l, hl⟩, ?_⟩
    -- the line between
    set J : Set (Ioo (-1 : ℝ) 1) := {s | s.1 ∈ uIcc r.1 a.1}
    have htc : C.depth * t < c := by
      rw [← C.height_collar (C.window (l, rimSide l r)) t]
      exact (congrArg P.height ht).trans_lt hzc
    have hz' : C.rimPoint l r t ∈ P.gapSurface φ δ := by rwa [ht]
    choose τ hτ0 hτc hτz using fun s : J =>
      hB.exists_rimPoint_between hφ hl ha hr.le hz' htc s.2
    have hτq : ∀ s : J, ∀ h, q ⟨C.rimPoint l s.1 (τ s), h⟩ = (l, s.1) := fun s h =>
      hqu _ _ _ (τ s) ((le_inf hr.le ha0.le).trans s.2.1) hl rfl
    have hγ' : Continuous fun s : J => (⟨C.rimPoint l s.1 (τ s),
          mem_rimPart_of_rimPoint hl (hτz s) (hτc s).le⟩ :
          ↥(P.gapSurface φ δ ∩ {z | P.height z ≤ c ∧ C.margin / 4 ≤ |P.sign z|})) :=
      hq.isEmbedding.continuous_iff.2
        ((continuous_const.prodMk continuous_subtype_val).congr fun s => (hτq s _).symm)
    have hγ : Continuous fun s : J => C.rimPoint l s.1 (τ s) :=
      continuous_subtype_val.comp hγ'
    have : PreconnectedSpace J := by
      refine Subtype.preconnectedSpace ?_
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [show Subtype.val '' J = uIcc r.1 a.1 from ?_]
      · exact isPreconnected_uIcc
      · rw [show J = Subtype.val ⁻¹' uIcc r.1 a.1 from rfl, Subtype.image_preimage_coe,
          inter_eq_right]
        exact ordConnected_Ioo.uIcc_subset r.2 a.2
    refine (isPreconnected_range hγ).subset_connectedComponentIn ⟨⟨r, left_mem_uIcc⟩, ?_⟩
      (range_subset_iff.2 hτz) ⟨⟨a, right_mem_uIcc⟩, ?_⟩
    · refine Eq.trans ?_ ht
      exact congrArg (C.rimPoint l r) (hB.rimPoint_unique hl hr.le (hτz ⟨r, left_mem_uIcc⟩) hz'
        (hτc ⟨r, left_mem_uIcc⟩).le htc.le)
    · exact congrArg (C.rimPoint l a) (hB.rimPoint_unique hl ha0.le (hτz ⟨a, right_mem_uIcc⟩)
        (hTz ⟨l, hl⟩) (hτc ⟨a, right_mem_uIcc⟩).le (hTc ⟨l, hl⟩).le)

end Canon.Sutured.CutCollar.Bounds.IsGapThin

end
