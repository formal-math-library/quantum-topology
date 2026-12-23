import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapThin
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler

/-!
# A thin gap along the sheet

Above half the small height the zeros of the suture function of a thin gap are a copy of the sheet
over the same heights. So this part has the Euler characteristic of the sheet, and each component
of the zeros goes below the height if each component of the sheet meets the edge.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGapThin.hasEulerChar_gap_above`
* `Canon.Sutured.CutCollar.Bounds.IsGapThin.exists_height_lt`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsGapThin

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {L c δ : ℝ}
  (hB : B.IsGapThin L c δ)
include hB

/-- High in the gap a zero is very near the sheet. -/
theorem near_sheet (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.gapSurface φ δ)
    (hh : c / 2 ≤ P.height z) :
    cutGauge φ z ≤ 2 * δ / c ∧ |(φ z).im| ≤ 6 * B.bound * δ / c ^ 2 ∧ |(φ z).im| < C.width ∧
      0 < (φ z).re := by
  have hc := hB.height_pos
  have hδ := hB.width_pos
  have hw := C.width_pos
  have hd0 : 0 ≤ cutGauge φ z := Complex.normSq_nonneg _
  have hd : cutGauge φ z ≤ 2 * δ / c := by
    rw [le_div_iff₀ hc]
    nlinarith [hz.2.1, mul_le_mul_of_nonneg_left hh hd0]
  have hsmall : 2 * δ / c < C.width ^ 2 := by
    rw [div_lt_iff₀ hc]
    nlinarith [hB.width_height, mul_pos hc (pow_pos hw 2)]
  have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (pow_pos hc 2)]
    have hA : cutGauge φ z + δ - cutGauge φ z * P.height z ≤ cutGauge φ z + δ := by
      linarith [mul_nonneg hd0 hz.1]
    have h1 : P.height z * |(φ z).im| ≤ B.bound * (cutGauge φ z + δ) :=
      (hB.abs_sign_mul_weight_eq hz).symm.trans_le
        (mul_le_mul (B.abs_sign_le z hz.1) hA (gapWeight_pos hδ hz.2.1).le
          (zero_le_one.trans B.one_le_bound))
    have h2 := mul_le_mul_of_nonneg_right hh (abs_nonneg (φ z).im)
    rw [le_div_iff₀ hc] at hd
    have hM : 0 ≤ B.bound := zero_le_one.trans B.one_le_bound
    have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) hc.le
    have h4 : B.bound * δ * c ≤ B.bound * δ :=
      mul_le_of_le_one_right (mul_nonneg hM hδ.le) (by linarith [hB.height_le_half])
    linarith [mul_le_mul_of_nonneg_left hd hM]
  · refine lt_of_pow_lt_pow_left₀ 2 hw.le ?_
    rw [sq_abs]
    exact lt_of_le_of_lt ((sq_im_le_normSq_sub_one _).trans hd) hsmall
  · by_contra hre
    have h2 := normSq_sub_one_eq (hφ.norm_eq_one z hz.1)
    rw [cutGauge] at hd
    linarith

/-- Over a point of the sheet of height at least half the small height lies one zero. -/
theorem exists_sheetBand_mem (hφ : P.IsSheet φ)
    {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1) :
    ∃ s : Ioo (-1 : ℝ) 1, C.sheetBand (l, s) ∈ P.gapSurface φ δ := by
  have hc := hB.height_pos
  have hδ := hB.width_pos
  have hw := C.width_pos
  have hM : 1 ≤ B.bound := B.one_le_bound
  have hK : 1 ≤ B.speed := B.one_le_speed
  have hc2 := hB.height_le_half
  have hh : ∀ s, c / 2 ≤ P.height (C.sheetBand (l, s)) := fun s =>
    (hB.height_sheetBand_iff (Or.inl rfl) l s).2 hl
  have hn : ∀ s, ‖φ (C.sheetBand (l, s))‖ = 1 := fun s =>
    hφ.norm_eq_one _ (le_trans (half_pos hc).le (hh s))
  -- existence
  set R := 12 * B.bound * δ / c ^ 2 with hR
  set r := R / C.width with hr
  have hR0 : 0 < R := by positivity
  have hR8 : 8 * B.bound * R ≤ 1 := by
    rw [hR, mul_div_assoc', div_le_one (pow_pos hc 2)]
    nlinarith [hB.width_band, pow_le_pow_of_le_one hc.le (by linarith : c ≤ 1)
      (show 2 ≤ 4 by norm_num)]
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hw, hR, div_lt_iff₀ (pow_pos hc 2)]
    nlinarith [hB.width_slope, pow_le_pow_of_le_one hc.le (by linarith : c ≤ 1)
      (show 2 ≤ 3 by norm_num), hB.one_le, mul_le_mul_of_nonneg_left hM hδ.le]
  have hr0 : 0 < r := by positivity
  have hd2 : ∀ {v : ℝ}, |v| ≤ R → 2 * v ^ 2 ≤ δ := fun {v} hv => by
    have h1 : 2 * R ^ 2 ≤ δ := by
      rw [hR, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hB.width_band]
    linarith [sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg v) hv 2]
  let lev : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨max (-r) (min r s),
    lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hr1)⟩
  have hlev : ∀ s ∈ Icc (-r) r, (lev s).1 = s := fun s hs => by
    simp [lev, min_eq_right hs.2, hs.1]
  have hbd : ∀ s, |(φ (C.sheetBand (l, lev s))).im| ≤ R := fun s => by
    rw [C.im_sheetBand, abs_mul, abs_of_pos hw]
    have hwr : C.width * r = R := by rw [hr, mul_div_cancel₀ _ hw.ne']
    rw [← hwr]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩) hw.le
  have hgauge : ∀ s, cutGauge φ (C.sheetBand (l, lev s)) ≤
      2 * (φ (C.sheetBand (l, lev s))).im ^ 2 := fun s =>
    normSq_sub_one_le_two_mul (hn _) (C.re_sheetBand_pos _ _).le
  have hterm : ∀ s, |P.sign (C.sheetBand (l, lev s)) *
      (cutGauge φ (C.sheetBand (l, lev s)) + δ -
        cutGauge φ (C.sheetBand (l, lev s)) * P.height (C.sheetBand (l, lev s)))| ≤
      2 * B.bound * δ + P.height (C.sheetBand (l, lev s)) *
        (2 * B.bound * (φ (C.sheetBand (l, lev s))).im ^ 2) := fun s => by
    have hpos := le_trans (half_pos hc).le (hh (lev s))
    rw [abs_mul]
    set z := C.sheetBand (l, lev s)
    have hd0 : 0 ≤ cutGauge φ z := Complex.normSq_nonneg _
    have hA : |cutGauge φ z + δ - cutGauge φ z * P.height z| ≤
        2 * δ + P.height z * (2 * (φ z).im ^ 2) := by
      have := hd2 (hbd s)
      have := hgauge s
      have := mul_le_mul_of_nonneg_right (hgauge s) hpos
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hd0 hpos]
    calc |P.sign z| * |cutGauge φ z + δ - cutGauge φ z * P.height z|
        ≤ B.bound * (2 * δ + P.height z * (2 * (φ z).im ^ 2)) :=
          mul_le_mul (B.abs_sign_le z hpos) hA (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have hf : Continuous fun s => P.gapSign φ δ (C.sheetBand (l, lev s)) :=
    (contMDiff_gapSign hφ.contMDiff δ).continuous.comp
      (C.isOpenEmbedding_sheetBand.continuous.comp
        (continuous_const.prodMk (by fun_prop : Continuous lev)))
  have hend : ∀ s, |(φ (C.sheetBand (l, lev s))).im| = R →
      |P.sign (C.sheetBand (l, lev s)) * (cutGauge φ (C.sheetBand (l, lev s)) + δ -
        cutGauge φ (C.sheetBand (l, lev s)) * P.height (C.sheetBand (l, lev s)))| <
      P.height (C.sheetBand (l, lev s)) * R := fun s hs => by
    refine lt_of_le_of_lt (hterm s) ?_
    rw [← sq_abs, hs]
    have h1 := mul_le_mul_of_nonneg_right (hh (lev s)) hR0.le
    have h2 : c / 2 * R = 6 * B.bound * δ / c := by
      rw [hR]
      field_simp
      ring
    have h3 : 6 * B.bound * δ ≤ 6 * B.bound * δ / c := by
      rw [le_div_iff₀ hc]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have h4 : P.height (C.sheetBand (l, lev s)) * (2 * B.bound * R ^ 2) ≤
        P.height (C.sheetBand (l, lev s)) * R / 4 := by
      have : 2 * B.bound * R ^ 2 ≤ R / 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (le_trans (half_pos hc).le (hh (lev s)))]
    nlinarith [mul_pos (lt_of_lt_of_le zero_lt_one hM) hδ]
  have h1 : P.gapSign φ δ (C.sheetBand (l, lev r)) ≤ 0 := by
    have hv : (φ (C.sheetBand (l, lev r))).im = R := by
      rw [C.im_sheetBand, hlev _ ⟨by linarith, le_rfl⟩, hr, mul_div_cancel₀ _ hw.ne']
    have := (abs_lt.1 (hend r (by rw [hv, abs_of_pos hR0]))).2
    simp only [gapSign, hv]
    linarith
  have h0 : 0 ≤ P.gapSign φ δ (C.sheetBand (l, lev (-r))) := by
    have hv : (φ (C.sheetBand (l, lev (-r)))).im = -R := by
      rw [C.im_sheetBand, hlev _ ⟨le_rfl, by linarith⟩, hr, mul_neg, mul_div_cancel₀ _ hw.ne']
    have := (abs_lt.1 (hend (-r) (by rw [hv, abs_neg, abs_of_pos hR0]))).1
    simp only [gapSign, hv, mul_neg, sub_neg_eq_add]
    linarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' (by linarith : -r ≤ r) hf.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h1, h0⟩)
  have hmem : C.sheetBand (l, lev s) ∈ P.gapSurface φ δ := by
    set z := C.sheetBand (l, lev s)
    have hpos := le_trans (half_pos hc).le (hh (lev s))
    refine ⟨hpos, ?_, hse⟩
    have h5 : P.height z * |(φ z).im| ≤
        2 * B.bound * δ + P.height z * (2 * B.bound * (φ z).im ^ 2) := by
      refine le_trans (le_of_eq ?_) (hterm s)
      rw [show P.sign z * _ = P.height z * (φ z).im from sub_eq_zero.1 hse, abs_mul,
        abs_of_nonneg hpos]
    rw [← sq_abs] at h5
    have hv := hbd s
    set a := |(φ z).im|
    have ha : 0 ≤ a := abs_nonneg _
    have h6 : 2 * B.bound * a ^ 2 ≤ a / 2 := by nlinarith
    have h7 : P.height z * a ≤ 4 * B.bound * δ := by
      nlinarith [mul_le_mul_of_nonneg_left h6 hpos]
    have h8 : cutGauge φ z * P.height z ≤ 2 * a * (P.height z * a) := by
      rw [show 2 * a * (P.height z * a) = 2 * a ^ 2 * P.height z by ring, sq_abs]
      exact mul_le_mul_of_nonneg_right (hgauge s) hpos
    nlinarith [mul_le_mul_of_nonneg_left h7 (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha),
      mul_le_mul_of_nonneg_right hR8 hδ.le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg (show (0 : ℝ) ≤ 8 * B.bound by linarith) hδ.le)]
  exact ⟨lev s, hmem⟩

/-- The height rises along the band of the sheet too fast for two zeros in the gap. -/
theorem slope_lt_false {Δ : ℝ} (hΔ : 0 < Δ) :
    let r₀ := 6 * B.bound * δ / c ^ 2
    let E := L * (2 * δ / c) + B.bound * (4 * r₀)
    c / 2 * ((C.width - E) * Δ) ≤
      E * Δ + δ * (L * Δ) + (B.bound * (2 * δ / c) + r₀) * (B.speed * Δ) → False := by
  intro r₀ E hmain
  have hc := hB.height_pos
  have hδ := hB.width_pos
  have hw := C.width_pos
  have hM : 1 ≤ B.bound := B.one_le_bound
  have hK : 1 ≤ B.speed := B.one_le_speed
  have hc2 := hB.height_le_half
  have hL := hB.one_le
  have hEc : E * c ^ 2 ≤ (L + 24 * B.bound ^ 2) * δ := by
    simp only [E, r₀]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ 2 * L)]
  have h10 : c / 2 * (C.width - E) * c ^ 2 ≤
      (E + δ * L + (B.bound * (2 * δ / c) + r₀) * B.speed) * c ^ 2 :=
    mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (by linarith) hΔ) (by positivity)
  have h11 : (B.bound * (2 * δ / c) + r₀) * B.speed * c ^ 2 ≤ 7 * B.bound * B.speed * δ := by
    simp only [r₀]
    field_simp
    linarith
  have h12 : δ * L * c ^ 2 ≤ δ * L := mul_le_of_le_one_right (by positivity) (by nlinarith)
  have h13 : c * (E * c ^ 2) ≤ (L + 24 * B.bound ^ 2) * δ := by
    have hE0 : 0 ≤ E := by
      have : 0 ≤ B.bound := by linarith
      have : 0 ≤ L := by linarith
      positivity
    nlinarith [mul_nonneg hE0 (sq_nonneg c)]
  have hMK : 0 ≤ B.bound * B.speed * δ := by positivity
  have hLδ : 0 ≤ L * δ := by positivity
  linarith [hB.width_slope, mul_pos (pow_pos hc 3) hw]

/-- There is only one such zero. -/
theorem sheetBand_unique (hφ : P.IsSheet φ) {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}}
    (hl : c / 2 ≤ P.height l.1) {a b : Ioo (-1 : ℝ) 1}
    (hmem : C.sheetBand (l, a) ∈ P.gapSurface φ δ) (hb : C.sheetBand (l, b) ∈ P.gapSurface φ δ) :
    a = b := by
  have hc := hB.height_pos
  have hδ := hB.width_pos
  have hw := C.width_pos
  have hM : 1 ≤ B.bound := B.one_le_bound
  have hK : 1 ≤ B.speed := B.one_le_speed
  have hc2 := hB.height_le_half
  have hh : ∀ s, c / 2 ≤ P.height (C.sheetBand (l, s)) := fun s =>
    (hB.height_sheetBand_iff (Or.inl rfl) l s).2 hl
  have hn : ∀ s, ‖φ (C.sheetBand (l, s))‖ = 1 := fun s =>
    hφ.norm_eq_one _ (le_trans (half_pos hc).le (hh s))
  by_contra hne
  obtain ⟨hda, hva, -, hra⟩ := hB.near_sheet hφ hmem (hh a)
  obtain ⟨hdb, hvb, -, hrb⟩ := hB.near_sheet hφ hb (hh b)
  set za := C.sheetBand (l, a)
  set zb := C.sheetBand (l, b)
  set Δ := |(a : ℝ) - b|
  have hΔ : 0 < Δ := abs_pos.2 (sub_ne_zero.2 fun h => hne (Subtype.ext h))
  set r₀ := 6 * B.bound * δ / c ^ 2 with hr₀
  have hr₀0 : 0 ≤ r₀ := by positivity
  have hv : |(φ za).im - (φ zb).im| = C.width * Δ := by
    rw [C.im_sheetBand, C.im_sheetBand, ← mul_sub, abs_mul, abs_of_pos hw]
  have hhalf : ∀ {z : N}, ‖φ z‖ = 1 → 0 < (φ z).re → cutGauge φ z ≤ 2 * δ / c →
      1 / 2 ≤ (φ z).re := fun {z} hn hre hd => by
    have := normSq_sub_one_eq hn
    rw [cutGauge] at hd
    have : 2 * δ / c ≤ 1 := by
      rw [div_le_one hc]
      nlinarith [hB.width_height, pow_lt_one₀ hw.le C.width_lt_one two_ne_zero]
    linarith
  have hdd : |cutGauge φ za - cutGauge φ zb| ≤ 4 * r₀ * Δ := by
    rw [show cutGauge φ za = 2 * (1 - (φ za).re) from normSq_sub_one_eq (hn a),
      show cutGauge φ zb = 2 * (1 - (φ zb).re) from normSq_sub_one_eq (hn b)]
    have e : ((φ za).re - (φ zb).re) * ((φ za).re + (φ zb).re) =
        -(((φ za).im - (φ zb).im) * ((φ za).im + (φ zb).im)) := by
      have ea : (φ za).re * (φ za).re + (φ za).im * (φ za).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn a, one_pow]
      have eb : (φ zb).re * (φ zb).re + (φ zb).im * (φ zb).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn b, one_pow]
      linear_combination ea - eb
    have h1 : 1 ≤ (φ za).re + (φ zb).re := by
      linarith [hhalf (hn a) hra hda, hhalf (hn b) hrb hdb]
    have h2 : |(φ za).re - (φ zb).re| ≤ C.width * Δ * (2 * r₀) := by
      calc |(φ za).re - (φ zb).re|
          ≤ |(φ za).re - (φ zb).re| * |(φ za).re + (φ zb).re| :=
            le_mul_of_one_le_right (abs_nonneg _) (h1.trans (le_abs_self _))
        _ = C.width * Δ * |(φ za).im + (φ zb).im| := by rw [← abs_mul, e, abs_neg, abs_mul, hv]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
    rw [← mul_sub, show (1 - (φ za).re) - (1 - (φ zb).re) = -((φ za).re - (φ zb).re) by ring,
      abs_mul, abs_neg, abs_two]
    nlinarith [mul_le_mul_of_nonneg_right C.width_lt_one.le (mul_nonneg hΔ.le hr₀0)]
  have hσd : |P.sign za * cutGauge φ za - P.sign zb * cutGauge φ zb| ≤
      (L * (2 * δ / c) + B.bound * (4 * r₀)) * Δ := by
    rw [show P.sign za * cutGauge φ za - P.sign zb * cutGauge φ zb =
      (P.sign za - P.sign zb) * cutGauge φ za +
        P.sign zb * (cutGauge φ za - cutGauge φ zb) by ring, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ cutGauge φ za from Complex.normSq_nonneg _),
        mul_right_comm]
      exact mul_le_mul (hB.sign_sheetBand l a b) hda (Complex.normSq_nonneg _)
        (mul_nonneg (zero_le_one.trans hB.one_le) hΔ.le)
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul (B.abs_sign_le zb hb.1) hdd (abs_nonneg _) (by linarith)
  set E := L * (2 * δ / c) + B.bound * (4 * r₀) with hE
  set pa := P.sign za * cutGauge φ za + (φ za).im
  set pb := P.sign zb * cutGauge φ zb + (φ zb).im
  have hp : (C.width - E) * Δ ≤ |pa - pb| := by
    have := abs_sub_abs_le_abs_sub ((φ za).im - (φ zb).im)
      (-(P.sign za * cutGauge φ za - P.sign zb * cutGauge φ zb))
    rw [abs_neg, hv, sub_neg_eq_add] at this
    rw [show pa - pb = (φ za).im - (φ zb).im +
      (P.sign za * cutGauge φ za - P.sign zb * cutGauge φ zb) by simp only [pa, pb]; ring]
    linarith
  have hpb : |pb| ≤ B.bound * (2 * δ / c) + r₀ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hvb)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cutGauge φ zb from Complex.normSq_nonneg _)]
    exact mul_le_mul (B.abs_sign_le zb hb.1) hdb (Complex.normSq_nonneg _) (by linarith)
  have ea := hmem.2.2
  have eb := hb.2.2
  simp only [gapSign] at ea eb
  have e : P.height za * (pa - pb) = (P.sign za * cutGauge φ za - P.sign zb * cutGauge φ zb) +
      δ * (P.sign za - P.sign zb) - pb * (P.height za - P.height zb) := by
    simp only [pa, pb]
    linear_combination eb - ea
  have hmain : c / 2 * ((C.width - E) * Δ) ≤
      E * Δ + δ * (L * Δ) + (B.bound * (2 * δ / c) + r₀) * (B.speed * Δ) := by
    have h9 := congrArg (|·|) e
    simp only [abs_mul, abs_of_nonneg hmem.1] at h9
    calc c / 2 * ((C.width - E) * Δ) ≤ c / 2 * |pa - pb| :=
          mul_le_mul_of_nonneg_left hp (half_pos hc).le
      _ ≤ P.height za * |pa - pb| := mul_le_mul_of_nonneg_right (hh a) (abs_nonneg _)
      _ ≤ _ := by
        rw [h9]
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hσd ?_)) ?_)
        · rw [abs_mul, abs_of_pos hδ]
          exact mul_le_mul_of_nonneg_left (hB.sign_sheetBand l a b) hδ.le
        · rw [abs_mul]
          exact mul_le_mul hpb (B.height_sheetBand l a b) (abs_nonneg _) (by positivity)
  exact hB.slope_lt_false hΔ hmain

/-- Above half the small height the zeros are homeomorphic to the sheet. -/
theorem exists_gapSheetProject [T2Space N] (hφ : P.IsSheet φ) :
    ∃ e : {z // z ∈ P.gapSurface φ δ ∧ c / 2 ≤ P.height z} ≃ₜ
        {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z},
      ∀ z, ∀ J, (J = Ioi (c / 2) ∨ J = Ioo (c / 2) c) →
        (P.height (e z).1 ∈ J ↔ P.height z.1 ∈ J) := by
  have hc := hB.height_pos
  set A : Set N := {z | z ∈ P.gapSurface φ δ ∧ c / 2 ≤ P.height z}
  have : CompactSpace {z // z ∈ P.gapSurface φ δ ∧ c / 2 ≤ P.height z} :=
    isCompact_iff_compactSpace.1 ((isCompact_gapSurface hφ.contMDiff δ).inter_right
      (isClosed_le continuous_const P.continuous_height) : IsCompact A)
  have hex : ∀ z : A, ∃ p, C.sheetBand p = z.1 := fun z => by
    obtain ⟨-, -, h1, h2⟩ := hB.near_sheet hφ z.2.1 z.2.2
    exact C.mem_range_sheetBand z.1 (lt_of_lt_of_le (half_pos hc) z.2.2) h1 h2
  choose p hp using hex
  have hp' : ∀ z, C.sheetBand ((p z).1, (p z).2) = z.1 := hp
  have hpl : ∀ z : A, c / 2 ≤ P.height (p z).1.1 := fun z =>
    (hB.height_sheetBand_iff (Or.inl rfl) _ (p z).2).1 (by
      show c / 2 ≤ P.height (C.sheetBand ((p z).1, (p z).2))
      rw [hp' z]
      exact z.2.2)
  let f : A → {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z} := fun z =>
    ⟨(p z).1.1, (p z).1.2.1, hpl z⟩
  have hpc : Continuous p := C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun z => (hp z).symm)
  have hfc : Continuous f := (continuous_subtype_val.comp hpc.fst).subtype_mk _
  have hinj : Injective f := fun z z' hzz => by
    have h1 : (p z).1 = (p z').1 := Subtype.ext (congrArg (fun q => (q.1 : N)) hzz :)
    have h2 : (p z).2 = (p z').2 :=
      hB.sheetBand_unique hφ (hpl z) (by rw [hp' z]; exact z.2.1)
        (by rw [h1, hp' z']; exact z'.2.1)
    exact Subtype.ext (by rw [← hp z, ← hp z', Prod.ext h1 h2])
  have hsurj : Surjective f := fun x => by
    let l : {l // l ∈ P.sheet φ ∧ 0 < P.height l} :=
      ⟨x.1, x.2.1, lt_of_lt_of_le (half_pos hc) x.2.2⟩
    obtain ⟨s, hs⟩ := hB.exists_sheetBand_mem hφ (l := l) x.2.2
    have hh := (hB.height_sheetBand_iff (Or.inl rfl) l s).2 x.2.2
    refine ⟨⟨_, hs, hh⟩, Subtype.ext ?_⟩
    exact congrArg (fun q => (q.1 : N)) (C.isOpenEmbedding_sheetBand.injective (hp ⟨_, hs, hh⟩))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc,
    fun z J hJ => ?_⟩
  show P.height (p z).1.1 ∈ J ↔ P.height z.1 ∈ J
  have key := hB.height_sheetBand_iff (J := Ioi (c / 2)) (Or.inr rfl) (p z).1 (p z).2
  rw [hp' z] at key
  rcases hJ with rfl | rfl
  · exact key.symm
  · by_cases hd : P.height (p z).1.1 < C.depth
    · rw [← hp' z, C.height_sheetBand_eq _ _ hd]
    · have := C.depth_le_height_sheetBand (p z).1 (p z).2 (not_lt.1 hd)
      rw [hp' z] at this
      have := hB.height_lt_depth
      exact iff_of_false (fun h => by linarith [h.2, not_lt.1 hd]) fun h => by linarith [h.2]

/-- The zeros above half the small height have the Euler characteristic of the sheet, those
below the height as well that of the rim. -/
theorem hasEulerChar_gap_above [T2Space N] (hφ : P.IsSheet φ) {e : ℤ}
    (hS : HasEulerChar (P.sheet φ) e) (hrim : HasEulerChar (P.rim φ) 0) :
    HasEulerChar ↥(P.gapSurface φ δ ∩ {z | c / 2 < P.height z}) e ∧
      HasEulerChar ↥(P.gapSurface φ δ ∩ {z | P.height z ∈ Ioo (c / 2) c}) 0 := by
  have hc := hB.height_pos
  have hd := hB.height_lt_depth
  obtain ⟨E, hE⟩ := hB.exists_gapSheetProject hφ
  have hpart : ∀ J : Set ℝ, (J = Ioi (c / 2) ∨ J = Ioo (c / 2) c) → Nonempty
      (↥(P.gapSurface φ δ ∩ {z | P.height z ∈ J}) ≃ₜ
        {z | z ∈ P.sheet φ ∧ P.height z ∈ J}) := by
    intro J hJ
    have hJ' : ∀ r ∈ J, c / 2 ≤ r := by
      rcases hJ with rfl | rfl
      · exact fun r hr => le_of_lt hr
      · exact fun r hr => le_of_lt hr.1
    let i : ↥(P.gapSurface φ δ ∩ {z | P.height z ∈ J}) →
        {z // z ∈ P.gapSurface φ δ ∧ c / 2 ≤ P.height z} := fun z => ⟨z.1, z.2.1, hJ' _ z.2.2⟩
    let k : {z | z ∈ P.sheet φ ∧ P.height z ∈ J} →
        {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z} := fun z => ⟨z.1, z.2.1, hJ' _ z.2.2⟩
    have hto : ∀ z, (E (i z)).1 ∈ {z | z ∈ P.sheet φ ∧ P.height z ∈ J} := fun z =>
      ⟨(E (i z)).2.1, (hE (i z) J hJ).2 z.2.2⟩
    have hinv : ∀ z, (E.symm (k z)).1 ∈ P.gapSurface φ δ ∩ {z | P.height z ∈ J} := fun z => by
      have h := (hE (E.symm (k z)) J hJ).1
      rw [E.apply_symm_apply] at h
      exact ⟨(E.symm (k z)).2.1, h z.2.2⟩
    exact ⟨{
      toFun := fun z => ⟨(E (i z)).1, hto z⟩
      invFun := fun z => ⟨(E.symm (k z)).1, hinv z⟩
      left_inv := fun z => Subtype.ext (by simp [i, k])
      right_inv := fun z => Subtype.ext (by simp [i, k])
      continuous_toFun := (continuous_subtype_val.comp
        (E.continuous.comp (continuous_subtype_val.subtype_mk fun z => (i z).2))).subtype_mk hto
      continuous_invFun := (continuous_subtype_val.comp
        (E.symm.continuous.comp (continuous_subtype_val.subtype_mk fun z => (k z).2))).subtype_mk
          hinv }⟩
  obtain ⟨eh⟩ := hpart _ (Or.inl rfl)
  obtain ⟨em⟩ := hpart _ (Or.inr rfl)
  refine ⟨?_, (C.hasEulerChar_sheet_between (a := c / 2) (b := c) (half_pos hc).le (by linarith)
    (by linarith) hrim).of_homeomorph em.symm⟩
  obtain ⟨H₁⟩ := C.nonempty_homotopyEquiv_sheet_above (c := c) (by linarith)
    (show c ∈ Ioi (c / 2) by simp [hc]) (isUpperSet_Ioi _)
  obtain ⟨H₂⟩ := C.nonempty_homotopyEquiv_sheet_above (c := c) (by linarith)
    (show c ∈ Ici (0 : ℝ) from hc.le) (isUpperSet_Ici _)
  exact (((hS.of_homeomorph (Homeomorph.setCongr
    (show P.sheet φ = {z | z ∈ P.sheet φ ∧ P.height z ∈ Ici 0} from
      Set.ext fun z => ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩))).of_homotopyEquiv H₂.symm
    ).of_homotopyEquiv H₁).of_homeomorph eh.symm

/-- If every component of the sheet meets the edge, every component of the zeros goes below the
height. -/
theorem exists_height_lt [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hφ : P.IsSheet φ) (hS : P.MeetsEdge φ) {z : N} (hz : z ∈ P.gapSurface φ δ) :
    ∃ y ∈ connectedComponentIn (P.gapSurface φ δ) z, P.height y < c := by
  by_contra! hhigh
  have hc := hB.height_pos
  obtain ⟨E, hE⟩ := hB.exists_gapSheetProject hφ
  have hzc : c / 2 < P.height z := by linarith [hhigh z (mem_connectedComponentIn hz)]
  have : LocallyPathConnectedSpace (P.sheet φ) :=
    (isTopologicalManifoldWithBoundary_levelPart P.isCompactSide hφ.contMDiff_im
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
      hφ.sheet_eq hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
      fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
        (hφ.transverse x h0 hx.2)).1.locallyPathConnectedSpace
  set O : Set (P.sheet φ) := {y | c / 2 < P.height y.1}
  have hh : Continuous fun y : P.sheet φ => P.height y.1 :=
    P.continuous_height.comp continuous_subtype_val
  set y₀ : P.sheet φ := ⟨(E ⟨z, hz, hzc.le⟩).1, (E ⟨z, hz, hzc.le⟩).2.1⟩
  have hy₀ : y₀ ∈ O := (hE ⟨z, hz, hzc.le⟩ _ (Or.inl rfl)).2 hzc
  set K := connectedComponentIn O y₀
  have hKO : K ⊆ O := connectedComponentIn_subset _ _
  -- the component of the sheet above half the height stays above the height
  have hKhigh : ∀ y ∈ K, c ≤ P.height y.1 := by
    let lift : K → {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z} := fun y =>
      ⟨y.1.1, y.1.2, le_of_lt (hKO y.2)⟩
    let back : K → N := fun y => (E.symm (lift y)).1
    have hback : Continuous back := continuous_subtype_val.comp (E.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hsub : range back ⊆ connectedComponentIn (P.gapSurface φ δ) z := by
      refine (isPreconnected_range hback).subset_connectedComponentIn
        ⟨⟨y₀, mem_connectedComponentIn hy₀⟩, ?_⟩ (range_subset_iff.2 fun y => (E.symm _).2.1)
      simp [back, lift, y₀]
    intro y hy
    by_contra hlt
    set w := E.symm (lift ⟨y, hy⟩)
    have h := (hE w (Ioo (c / 2) c) (Or.inr rfl)).1 (by
      rw [E.apply_symm_apply]; exact (⟨hKO hy, not_le.1 hlt⟩ : P.height y.1 ∈ Ioo (c / 2) c))
    linarith [h.2, hhigh w.1 (hsub ⟨⟨y, hy⟩, rfl⟩)]
  have hKopen : IsOpen K := (isOpen_lt continuous_const hh : IsOpen O).connectedComponentIn
  have hKclosed : IsClosed K := by
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    have hyc : c ≤ P.height y.1 := closure_minimal hKhigh (isClosed_le continuous_const hh) hy
    exact (isPreconnected_connectedComponentIn.subset_closure
      (subset_insert y K) (insert_subset hy subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem y (mem_connectedComponentIn hy₀))
        (insert_subset (show c / 2 < P.height y.1 by linarith) hKO) (mem_insert y K)
  obtain ⟨w, hw, hwe⟩ := hS y₀.1 y₀.2
  rw [connectedComponentIn_eq_image y₀.2] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  have := hKhigh w' (IsClopen.connectedComponent_subset ⟨hKclosed, hKopen⟩
    (mem_connectedComponentIn hy₀) hw')
  rw [show P.height w'.1 = 0 from hwe] at this
  linarith

end Canon.Sutured.CutCollar.Bounds.IsGapThin

end
