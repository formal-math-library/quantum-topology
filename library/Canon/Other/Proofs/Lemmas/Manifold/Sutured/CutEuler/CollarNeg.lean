import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small

/-!
# The collar of the exchanged piece

A collar adapted to a cut, with the window, the band and the band of the sheet reversed, is one of
the exchanged piece and the conjugate sheet map, with the same bounds and the same thin widths. So
each property of the plus part of a thin cut holds for its minus part.

## Main definitions

* `Canon.Sutured.CutCollar.neg`, `Canon.Sutured.CutCollar.Bounds.neg`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The interval reversed. -/
def reverse : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun s := ⟨-s.1, by linarith [s.2.2], by linarith [s.2.1]⟩
  invFun s := ⟨-s.1, by linarith [s.2.2], by linarith [s.2.1]⟩
  left_inv s := Subtype.ext (neg_neg _)
  right_inv s := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

theorem abs_reverse_sub (s s' : Ioo (-1 : ℝ) 1) :
    |(reverse s : ℝ) - reverse s'| = |(s : ℝ) - s'| := by
  rw [show (reverse s : ℝ) = -s.1 from rfl, show (reverse s' : ℝ) = -s'.1 from rfl, ← abs_neg]
  ring_nf

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The conjugate map takes the value one where the map does. -/
theorem conj_eq_one_iff (x : N) : (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := by
  rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]

/-- The rim of the exchanged piece and the conjugate map. -/
def negRim : P.neg.rim (starRingEnd ℂ ∘ φ) ≃ₜ P.rim φ :=
  Homeomorph.setCongr (Set.ext fun x => and_congr Iff.rfl (conj_eq_one_iff x))

/-- The sutures of the exchanged piece. -/
def negSutures : P.neg.sutures ≃ₜ P.sutures :=
  Homeomorph.setCongr (Set.ext fun _ => and_congr Iff.rfl neg_eq_zero)

/-- The open sheet of the exchanged piece and the conjugate map. -/
def negSheet : {l // l ∈ P.neg.sheet (starRingEnd ℂ ∘ φ) ∧ 0 < P.neg.height l} ≃ₜ
    {l // l ∈ P.sheet φ ∧ 0 < P.height l} :=
  (Homeomorph.refl N).subtype fun x =>
    and_congr (and_congr Iff.rfl (conj_eq_one_iff x)) Iff.rfl

variable (C : CutCollar P φ)

/-- The collar of the exchanged piece and the conjugate map. -/
def neg : CutCollar P.neg (starRingEnd ℂ ∘ φ) where
  depth := C.depth
  depth_pos := C.depth_pos
  width := C.width
  width_pos := C.width_pos
  width_lt_one := C.width_lt_one
  margin := C.margin
  margin_pos := C.margin_pos
  margin_le_one := C.margin_le_one
  collar := C.collar
  isOpenEmbedding_collar := C.isOpenEmbedding_collar
  collar_zero := C.collar_zero
  height_collar := C.height_collar
  mem_range_collar := C.mem_range_collar
  window := fun p => C.window (negRim p.1, reverse p.2)
  isOpenEmbedding_window :=
    C.isOpenEmbedding_window.comp (negRim.prodCongr reverse).isOpenEmbedding
  window_zero l := by
    rw [show reverse (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from
      Subtype.ext neg_zero]
    exact C.window_zero _
  im_window l s := by
    simp only [comp_apply, Complex.conj_im, C.im_window, show (reverse s : ℝ) = -s.1 from rfl]
    ring
  re_window_pos l s := by simpa using C.re_window_pos (negRim l) (reverse s)
  mem_range_window x hi hre := by
    simp only [comp_apply, Complex.conj_im, Complex.conj_re, abs_neg] at hi hre
    obtain ⟨⟨l, s⟩, rfl⟩ := C.mem_range_window x hi hre
    exact ⟨(negRim.symm l, reverse.symm s),
      show C.window (negRim (negRim.symm l), reverse (reverse.symm s)) = _ by
        simp only [Homeomorph.apply_symm_apply]⟩
  apply_collar l s t ht := congrArg (starRingEnd ℂ) (C.apply_collar _ _ t ht)
  gauge_collar x t hx ht := by
    rw [Piece.cutGauge_conj]
    exact C.gauge_collar x t (fun ⟨⟨l, s⟩, e⟩ => hx ⟨(negRim.symm l, reverse.symm s),
      by simp only [Homeomorph.apply_symm_apply]; exact e⟩) ht
  band := fun p => C.band (negSutures p.1, reverse p.2)
  isOpenEmbedding_band :=
    C.isOpenEmbedding_band.comp (negSutures.prodCongr reverse).isOpenEmbedding
  band_zero a := by
    rw [show reverse (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from
      Subtype.ext neg_zero]
    exact C.band_zero _
  sign_band a s := by
    show -P.sign _ = _
    rw [C.sign_band, show (reverse s : ℝ) = -s.1 from rfl]
    ring
  mem_range_band x hx := by
    obtain ⟨⟨a, s⟩, rfl⟩ := C.mem_range_band x (by simpa [Piece.neg] using hx)
    exact ⟨(negSutures.symm a, reverse.symm s),
      show C.band (negSutures (negSutures.symm a), reverse (reverse.symm s)) = _ by
        simp only [Homeomorph.apply_symm_apply]⟩
  apply_band a s h := by
    refine congrArg (starRingEnd ℂ) (C.apply_band _ _ (h.imp ?_ ?_))
    · simp only [comp_apply, Complex.conj_im, Complex.conj_re, abs_neg]
      exact id
    · rintro ⟨⟨l, r⟩, e⟩
      exact ⟨(negRim l, reverse r), e⟩
  sign_collar_eq x t h := by
    show -P.sign _ = -P.sign _
    exact congrArg Neg.neg
      (C.sign_collar_eq x t (show |P.sign x.1| < C.margin by simpa [Piece.neg] using h))
  margin_le_sign_collar x t h := by
    show C.margin / 2 ≤ -P.sign _
    have h' : C.margin ≤ -P.sign x.1 := h
    have := C.sign_collar_le x t (show P.sign x.1 ≤ -C.margin by linarith)
    exact le_neg.2 this
  sign_collar_le x t h := by
    show -P.sign _ ≤ -(C.margin / 2)
    have h' : -P.sign x.1 ≤ -C.margin := h
    exact neg_le_neg (C.margin_le_sign_collar x t (neg_le_neg_iff.1 h'))
  sign_window_eq l s h := by
    show -P.sign _ = -P.sign _
    exact congrArg Neg.neg (C.sign_window_eq (negRim l) (reverse s)
      (show |P.sign l.1| < C.margin by simpa [Piece.neg] using h))
  margin_le_sign_window l s h := by
    show C.margin / 2 ≤ -P.sign _
    linarith [C.sign_window_le (negRim l) (reverse s)
      (show P.sign l.1 ≤ -C.margin by linarith [show C.margin ≤ -P.sign l.1 from h])]
  sign_window_le l s h := by
    show -P.sign _ ≤ -(C.margin / 2)
    linarith [C.margin_le_sign_window (negRim l) (reverse s)
      (show C.margin ≤ P.sign l.1 by linarith [show -P.sign l.1 ≤ -C.margin from h])]
  sheetBand := fun p => C.sheetBand (negSheet p.1, reverse p.2)
  isOpenEmbedding_sheetBand :=
    C.isOpenEmbedding_sheetBand.comp (negSheet.prodCongr reverse).isOpenEmbedding
  sheetBand_zero l := by
    rw [show reverse (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from
      Subtype.ext neg_zero]
    exact C.sheetBand_zero _
  im_sheetBand l s := by
    simp only [comp_apply, Complex.conj_im, C.im_sheetBand, show (reverse s : ℝ) = -s.1 from rfl]
    ring
  re_sheetBand_pos l s := by simpa using C.re_sheetBand_pos (negSheet l) (reverse s)
  mem_range_sheetBand z hz hi hre := by
    simp only [comp_apply, Complex.conj_im, Complex.conj_re, abs_neg] at hi hre
    obtain ⟨⟨l, s⟩, rfl⟩ := C.mem_range_sheetBand z hz hi hre
    exact ⟨(negSheet.symm l, reverse.symm s),
      by simp only [Homeomorph.apply_symm_apply]⟩
  height_sheetBand_eq l s h := C.height_sheetBand_eq (negSheet l) (reverse s) h
  depth_le_height_sheetBand l s h := C.depth_le_height_sheetBand (negSheet l) (reverse s) h
  exists_speed f hf := by
    obtain ⟨K, h1, h2, h3, h4⟩ := C.exists_speed f hf
    exact ⟨K, h1, fun l s s' t => abs_reverse_sub s s' ▸ h2 _ _ _ t,
      fun a s s' t => abs_reverse_sub s s' ▸ h3 _ _ _ t,
      fun l s s' => abs_reverse_sub s s' ▸ h4 _ _ _⟩

variable {C}

/-- The bounds for the exchanged piece. -/
def Bounds.neg (B : C.Bounds) : C.neg.Bounds where
  speed := B.speed
  one_le_speed := B.one_le_speed
  bound := B.bound
  one_le_bound := B.one_le_bound
  abs_sign_le z hz := (abs_neg (P.sign z)).trans_le (B.abs_sign_le z hz)
  gauge_collar x t t' := by
    simp only [Piece.cutGauge_conj]
    exact B.gauge_collar x t t'
  im_collar x t t' := by
    have := B.im_collar x t t'
    simp only [comp_apply, Complex.conj_im]
    rwa [show -(φ (C.neg.collar (x, t))).im - -(φ (C.neg.collar (x, t'))).im =
      -((φ (C.collar (x, t))).im - (φ (C.collar (x, t'))).im) by
        show -(φ (C.collar (x, t))).im - -(φ (C.collar (x, t'))).im = _; ring, abs_neg]
  sign_collar x t t' := by
    show |-P.sign _ - -P.sign _| ≤ _
    rw [show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, abs_neg]
    exact B.sign_collar x t t'
  sign_window l s s' t := by
    show |-P.sign _ - -P.sign _| ≤ _
    rw [show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, abs_neg,
      ← abs_reverse_sub s s']
    exact B.sign_window (negRim l) (reverse s) (reverse s') t
  gauge_band a s s' t := by
    simp only [Piece.cutGauge_conj]
    rw [← abs_reverse_sub s s']
    exact B.gauge_band (negSutures a) (reverse s) (reverse s') t
  im_band a s s' t := by
    simp only [comp_apply, Complex.conj_im]
    rw [show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, abs_neg,
      ← abs_reverse_sub s s']
    exact B.im_band (negSutures a) (reverse s) (reverse s') t
  height_sheetBand l s s' := by
    rw [← abs_reverse_sub s s']
    exact B.height_sheetBand (negSheet l) (reverse s) (reverse s')

/-- The same widths are thin. -/
theorem Bounds.IsThin.neg {B : C.Bounds} {c ε : ℝ} (h : B.IsThin c ε) : B.neg.IsThin c ε :=
  ⟨h.width_pos, h.height_pos, h.height_lt_depth, h.height_speed, h.width_height, h.width_margin,
    h.width_margin_four, h.width_margin_six, h.width_cube, h.width_deep, h.width_sheet⟩

end Canon.Sutured.CutCollar

end
