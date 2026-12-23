import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.FilledLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Sections

/-!
# Straightening the suture of a thin cut

A path of homeomorphisms of the edge, along lines of the window and of the band, takes the feet of
the suture of a thin cut to the sutures beyond the wall of `2 ε / c` together with the part of that
wall where the suture function has the sign of the side. It keeps the level and the filled lines.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGraph.exists_straighten`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

/-- Along a line of the window comparisons with small values are those at the rim. -/
theorem sign_window_eq_iff {v : ℝ} (hv : |v| < C.margin / 2) (l : P.rim φ)
    (s : Ioo (-1 : ℝ) 1) : P.sign (C.window (l, s)).1 = v ↔ P.sign l.1 = v := by
  rcases lt_or_ge |P.sign l.1| C.margin with h | h
  · rw [C.sign_window_eq l s h]
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rcases le_abs'.1 h with h' | h'
  · exact iff_of_false (fun e => by linarith [C.sign_window_le l s h', C.margin_pos])
      fun e => by linarith [C.margin_pos]
  · exact iff_of_false (fun e => by linarith [C.margin_le_sign_window l s h', C.margin_pos])
      fun e => by linarith [C.margin_pos]

namespace Bounds

variable {B : C.Bounds} {c ε : ℝ}

namespace IsGraph

variable {η : P.edge → Ioo (-1 : ℝ) 1} (h : IsGraph B c ε η)
include h

/-- From a quarter of the window to its half the gap compares as the suture function at the rim
with the level. -/
theorem cutGap_window_iff (l : P.rim φ) {s : Ioo (-1 : ℝ) 1} (h1 : 1 / 4 ≤ |s.1|) :
    (0 ≤ P.cutGap φ ε (C.collar (C.window (l, s), η (C.window (l, s)))) ↔
      C.crossAt ε s ≤ P.sign l.1) ∧
    (P.cutGap φ ε (C.collar (C.window (l, s), η (C.window (l, s)))) ≤ 0 ↔
      P.sign l.1 ≤ C.crossAt ε s) := by
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  have ht := (h.isOnCut _ (h.le_gauge_of_wall l (by linarith : C.wall (ε / c) ≤ |s.1|))).pos.le
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [IsThin.cutGap_window h.sheet ht hl]
    exact ⟨sub_nonneg, sub_nonpos⟩
  have hm := C.margin_pos
  have hv := abs_le.1 (h.thin.abs_crossAt_le h.sheet l h1)
  rw [cutGap, C.crossLevel_window h.sheet ε l s ht]
  rcases le_abs'.1 hl with h' | h'
  · have := C.sign_le_neg_half_margin s (η (C.window (l, s))) h'
    exact ⟨iff_of_false (fun e => by linarith) (fun e => by linarith),
      iff_of_true (by linarith) (by linarith)⟩
  · have := C.half_margin_le_sign s (η (C.window (l, s))) h'
    exact ⟨iff_of_true (by linarith) (by linarith),
      iff_of_false (fun e => by linarith) (fun e => by linarith)⟩

/-- **The straightening.** -/
theorem exists_straighten [T2Space N] {z : N → ℝ} {r : ℝ} (hC : KeepsLevel C z r) :
    ∃ θ : ℝ × P.edge → P.edge, Continuous θ ∧ (∀ τ, Bijective fun x => θ (τ, x)) ∧
      (∀ x, θ (1, x) = x) ∧ (∀ τ x, cutGauge φ x.1 ≤ ε / c → θ (τ, x) = x) ∧
      (∀ τ x, z (θ (τ, x)).1 = r ↔ z x.1 = r) ∧
      (∀ τ x, θ (τ, x) ∈ C.filledLines ↔ x ∈ C.filledLines) ∧
      ∀ x : P.edge, ε / c ≤ cutGauge φ x.1 →
        (P.cutGap φ ε (C.collar (x, η x)) = 0 ↔
          P.sign (θ (0, x)).1 = 0 ∧ 2 * ε / c ≤ cutGauge φ (θ (0, x)).1 ∨
          cutGauge φ (θ (0, x)).1 = 2 * ε / c ∧
            0 ≤ P.sign (θ (0, x)).1 * (φ (θ (0, x)).1).im) := by
  classical
  have hε := h.thin.width_pos
  have hc := h.thin.height_pos
  have hm := C.margin_pos
  have hw := C.width_pos
  have hγ : 0 < ε / c := div_pos hε hc
  have hγ2 : 0 < 2 * ε / c := by positivity
  have := compactSpace_rim h.sheet
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  set a := C.wall (ε / c)
  set a₁ := C.wall (2 * ε / c)
  obtain ⟨Zp, hZpc, hZpI, hZp⟩ := h.exists_crossing (e := 1) (Or.inl rfl)
  obtain ⟨Zn, hZnc, hZnI, hZn⟩ := h.exists_crossing (e := -1) (Or.inr rfl)
  obtain ⟨δ, hδc, hδI, hδs, hδ⟩ := h.exists_bandSection
  have hP : ∀ l, Zp l ∈ Ioo a (1 / 2) := fun l => ⟨ha.trans (hZpI l).1, by linarith [(hZpI l).2]⟩
  have hN : ∀ l, -Zn l ∈ Ioo (-(1 / 2) : ℝ) (-a) := fun l =>
    ⟨by linarith [(hZnI l).2], by linarith [ha.trans (hZnI l).1]⟩
  obtain ⟨A, hAc, hAb, hA1, hAout, hA⟩ := exists_bendMove C.isOpenEmbedding_window
    (lo := a) (hi := 1 / 2) (by linarith) le_rfl hZpc (continuous_const (y := a₁)) hP
    fun _ => ⟨ha, by linarith⟩
  obtain ⟨A', hA'c, hA'b, hA'1, hA'out, hA'⟩ := exists_bendMove C.isOpenEmbedding_window
    (lo := -(1 / 2)) (hi := -a) le_rfl (by linarith) hZnc.neg (continuous_const (y := -a₁)) hN
    fun _ => ⟨by linarith, by linarith⟩
  obtain ⟨H, hHc, hHb, hH1, hHout, hH⟩ := exists_bendMove C.isOpenEmbedding_band
    (lo := -(1 / 2)) (hi := 1 / 2) le_rfl le_rfl hδc (continuous_const (y := (0 : ℝ)))
    (fun p => ⟨by linarith [(hδI p).1], by linarith [(hδI p).2]⟩)
    fun _ => ⟨by norm_num, by norm_num⟩
  set M : ℝ × P.edge → P.edge := fun v => A' (v.1, A v)
  set θ : ℝ × P.edge → P.edge := fun v => H (v.1, M v)
  -- the first move, along the lines of the window
  have hMout : ∀ τ x, x ∉ range C.window → M (τ, x) = x := fun τ x hx => by
    simp only [M, hAout τ x hx, hA'out τ x hx]
  let Z : ℝ → P.rim φ → ℝ := fun e l => if e = 1 then Zp l else Zn l
  have hM : ∀ τ l (s : Ioo (-1 : ℝ) 1), ∃ s' : Ioo (-1 : ℝ) 1,
      M (τ, C.window (l, s)) = C.window (l, s') ∧
      (|s.1| ≤ a → s' = s) ∧ (1 / 2 ≤ |s.1| → s' = s) ∧
      (τ = 0 → ∀ e : ℝ, (e = 1 ∨ e = -1) → a ≤ e * s.1 → e * s.1 < 1 / 2 →
        e * s'.1 = bend a (1 / 2) (Z e l) a₁ (e * s.1)) := by
    intro τ l s
    obtain ⟨u, hu, hui, huo, -, hu0⟩ := hA τ l s
    obtain ⟨s', hs', hsi, hso, -, hs0⟩ := hA' τ l u
    refine ⟨s', by simp only [M, hu, hs'], fun hsa => ?_, fun hsa => ?_, fun hτ e he h1 h2 => ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 hsa
      obtain rfl := huo fun hI => by linarith [hI.1]
      exact hso fun hI => by linarith [hI.2]
    · obtain rfl := huo fun hI => by
        rcases le_abs'.1 hsa with e | e <;> linarith [hI.1, hI.2]
      exact hso fun hI => by rcases le_abs'.1 hsa with e | e <;> linarith [hI.1, hI.2]
    rcases he with rfl | rfl
    · simp only [one_mul] at h1 h2 ⊢
      have hu' : a ≤ u.1 := by
        rcases h1.lt_or_eq with hlt | heq
        · exact (hui.2 ⟨hlt, h2⟩).1.le
        · rw [huo fun hI => by linarith [hI.1]]
          exact h1
      rw [show s' = u from hso fun hI => by linarith [hI.2], hu0 hτ]
      simp only [Z, if_true]
    · simp only [neg_mul, one_mul] at h1 h2 ⊢
      obtain rfl := huo fun hI => by linarith [hI.1]
      rw [hs0 hτ]
      simp only [Z, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
      simp only [Pi.neg_apply]
      rw [← bend_neg (a := -(1 / 2)) (b := -a) (p := -Zn l) (q := -a₁) (x := u.1)]
      simp only [neg_neg]
  -- the second move, along the lines of the band
  set sl := C.slide ε a a₁
  have hHwin : ∀ τ l (s : Ioo (-1 : ℝ) 1), |s.1| < 1 / 2 → ∃ l',
      H (τ, C.window (l, s)) = C.window (l', s) ∧ (|s.1| ≤ a → H (τ, C.window (l, s)) =
        C.window (l, s)) ∧
      (τ = 0 → (0 ≤ P.sign (C.window (l', s)).1 ↔ C.margin * sl s ≤ P.sign l.1) ∧
        (P.sign (C.window (l', s)).1 ≤ 0 ↔ P.sign l.1 ≤ C.margin * sl s)) := by
    intro τ l s hs
    have hsl : |C.margin * sl s| ≤ C.margin / 4 := by
      rw [abs_mul, abs_of_pos hm]
      nlinarith [h.abs_slide_le l hs.le]
    have hcmp : ∀ v : ℝ, |v| < C.margin / 2 →
        (v ≤ P.sign (C.window (l, s)).1 ↔ v ≤ P.sign l.1) ∧
        (P.sign (C.window (l, s)).1 ≤ v ↔ P.sign l.1 ≤ v) := fun v hv => by
      refine ⟨C.le_sign_window_iff hv l s, ?_⟩
      rw [le_iff_eq_or_lt, le_iff_eq_or_lt, sign_window_eq_iff hv, ← not_le, ← not_le,
        C.le_sign_window_iff hv l s]
    obtain ⟨hc1, hc2⟩ := hcmp _ (lt_of_le_of_lt hsl (by linarith))
    rw [← hc1, ← hc2]
    by_cases hb : C.window (l, s) ∈ range C.band
    · obtain ⟨⟨p, σ⟩, hp⟩ := hb
      obtain ⟨σ', hσ', -, -, hσeq, hσ0⟩ := hH τ p σ
      obtain ⟨l', hl'⟩ := C.exists_window_eq_band hp σ'
      have hδp : δ p = sl s := by
        obtain ⟨l₀, hl₀⟩ := C.exists_window_eq_band hp (middle 0)
        have hfar : C.bandLine (p, 0) ∉ C.farEdge := fun hf => hf (by
          rw [bandLine, hl₀]
          exact C.window_mem_slab_iff.2 (abs_lt.1 hs))
        rw [hδs p hfar]
        congr 1
        have hv : (φ p.1).im = C.width * s := by
          rw [← C.band_zero p, show (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) = middle 0 from
            Subtype.ext (middle_eq (by norm_num)).symm, hl₀, C.im_window]
        rw [hv, mul_div_cancel_left₀ _ hw.ne']
      refine ⟨l', by rw [← hp, hσ', hl'], fun hsa => ?_, fun hτ => ?_⟩
      · rw [← hp, hσ', hσeq (by rw [hδp]; exact C.slide_of_abs_le ha hsa)]
      · rw [← hl', ← hp, C.sign_band, C.sign_band, hσ0 hτ, hδp]
        have hI : sl s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
          obtain ⟨h1, h2⟩ := abs_le.1 (h.abs_slide_le l hs.le)
          exact ⟨by linarith, by linarith⟩
        have h0 : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
        refine ⟨?_, ?_⟩
        · rw [mul_nonneg_iff_of_pos_left hm, mul_le_mul_iff_right₀ hm]
          rw [← (bend_strictMono hI h0).le_iff_le (a := sl s) (b := σ.1), bend_apply hI]
        · rw [show C.margin * bend (-(1 / 2)) (1 / 2) (sl s) 0 σ.1 ≤ 0 ↔
              bend (-(1 / 2)) (1 / 2) (sl s) 0 σ.1 ≤ 0 from
            ⟨fun h' => by nlinarith, fun h' => mul_nonpos_of_nonneg_of_nonpos hm.le h'⟩,
            mul_le_mul_iff_right₀ hm]
          exact bend_le_iff hI h0
    · refine ⟨l, hHout τ _ hb, fun _ => hHout τ _ hb, fun _ => ?_⟩
      have hbig : C.margin ≤ |P.sign (C.window (l, s)).1| :=
        not_lt.1 fun hlt => hb (C.mem_range_band _ hlt)
      obtain ⟨h1, h2⟩ := abs_le.1 hsl
      rcases le_abs'.1 hbig with e | e
      · exact ⟨iff_of_false (fun e' => by linarith) (fun e' => by linarith),
          iff_of_true (by linarith) (by linarith)⟩
      · exact ⟨iff_of_true (by linarith) (by linarith),
          iff_of_false (fun e' => by linarith) (fun e' => by linarith)⟩
  have hMlines : ∀ τ x, (z (M (τ, x)).1 = r ↔ z x.1 = r) ∧
      (M (τ, x) ∈ C.filledLines ↔ x ∈ C.filledLines) := fun τ x => by
    by_cases hx : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hx
      obtain ⟨s', hs', -⟩ := hM τ l s
      rw [hs']
      exact ⟨(hC.window l s').trans (hC.window l s).symm,
        (C.window_mem_filledLines_iff h.sheet).trans (C.window_mem_filledLines_iff h.sheet).symm⟩
    · rw [hMout τ x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hHlines : ∀ τ x, (z (H (τ, x)).1 = r ↔ z x.1 = r) ∧
      (H (τ, x) ∈ C.filledLines ↔ x ∈ C.filledLines) := fun τ x => by
    by_cases hx : x ∈ range C.band
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx
      obtain ⟨s', hs', -⟩ := hH τ p s
      rw [hs']
      exact ⟨(hC.band p s').trans (hC.band p s).symm,
        C.band_mem_filledLines_iff.trans C.band_mem_filledLines_iff.symm⟩
    · rw [hHout τ x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨θ, hHc.comp (continuous_fst.prodMk (hA'c.comp (continuous_fst.prodMk hAc))),
    fun τ => (hHb τ).comp ((hA'b τ).comp (hAb τ)),
    fun x => by simp only [θ, M, hA1, hA'1, hH1], fun τ x hx => ?_,
    fun τ x => (hHlines τ _).1.trans (hMlines τ x).1,
    fun τ x => (hHlines τ _).2.trans (hMlines τ x).2, fun x hx => ?_⟩
  · have hxw : x ∈ range C.window := by_contra fun hxw => (h.thin.div_lt_cutGauge hxw).not_ge hx
    obtain ⟨⟨l, s⟩, rfl⟩ := hxw
    have hsa := (C.gauge_window_le_iff hγ h.thin.div_le_width h.sheet l s).1 hx
    obtain ⟨s', hs', hfix, -⟩ := hM τ l s
    obtain rfl := hfix hsa
    obtain ⟨l', -, hfix', -⟩ := hHwin τ l s' (by linarith)
    simp only [θ, hs']
    exact hfix' hsa
  -- the crossing
  by_cases hfar : x ∈ C.farEdge
  · have hMx : M (0, x) = x := by
      by_cases hxw : x ∈ range C.window
      · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
        obtain ⟨s', hs', -, hfix, -⟩ := hM 0 l s
        rw [hs', hfix (not_lt.1 fun hlt => hfar (C.window_mem_slab_iff.2 (abs_lt.1 hlt)))]
      · exact hMout 0 x hxw
    have hbig : ∀ y ∈ C.farEdge, 2 * ε / c < cutGauge φ y.1 := fun y hy => by
      by_cases hyw : y ∈ range C.window
      · obtain ⟨⟨l, s⟩, rfl⟩ := hyw
        by_contra hle
        have hs := (C.gauge_window_le_iff hγ2 h.thin.two_mul_div_le h.sheet l s).1 (not_lt.1 hle)
        exact hy (C.window_mem_slab_iff.2 (abs_lt.1 (by linarith)))
      · refine lt_of_le_of_lt h.thin.two_mul_div_le (lt_of_lt_of_le ?_ (C.le_cutGauge_edge hyw))
        linarith [pow_pos hw 2]
    have hyfar : H (0, x) ∈ C.farEdge := by
      by_cases hxb : x ∈ range C.band
      · obtain ⟨⟨p, σ⟩, rfl⟩ := hxb
        obtain ⟨σ', hσ', -⟩ := hH 0 p σ
        rw [hσ']
        exact fun hs => hfar (C.band_mem_slab (Ioo_subset_Ioo (by norm_num) (by norm_num)) σ hs)
      · rwa [hHout 0 x hxb]
    have hg := hbig _ hyfar
    simp only [θ, hMx]
    rw [and_iff_left hg.le, or_iff_left fun hh => hg.ne' hh.1]
    by_cases hxb : x ∈ range C.band
    · obtain ⟨⟨p, σ⟩, rfl⟩ := hxb
      have hpF : C.bandLine (p, 0) ∈ C.farEdge := fun hs =>
        hfar (C.band_mem_slab (Ioo_subset_Ioo (by norm_num) (by norm_num)) σ hs)
      obtain ⟨σ', hσ', -, -, -, hσ0⟩ := hH 0 p σ
      rw [hσ', C.sign_band, hσ0 rfl, mul_eq_zero, or_iff_right hm.ne', hδ p hpF σ,
        bend_eq_iff ⟨by linarith [(hδI p).1], by linarith [(hδI p).2]⟩
          ⟨by norm_num, by norm_num⟩]
    · rw [hHout 0 x hxb]
      have hbs : C.margin ≤ |P.sign x.1| := not_lt.1 fun hlt => hxb (C.mem_range_band _ hlt)
      have hlev := abs_le.1 (h.abs_crossLevel_le hfar)
      refine iff_of_false (fun h0 => ?_) fun h0 => by rw [h0, abs_zero] at hbs; linarith
      rw [cutGap, sub_eq_zero] at h0
      rcases le_abs'.1 hbs with e | e
      · linarith [C.sign_collar_le x (η x) e, h0]
      · linarith [C.margin_le_sign_collar x (η x) e, h0]
  -- in the middle half of the window
  obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) (not_not.1 hfar)
  have hsa : a ≤ |s.1| := by
    by_contra hlt
    exact hx.not_gt ((C.gauge_window_lt_iff hγ h.thin.div_le_width h.sheet l s).2 (not_le.1 hlt))
  obtain ⟨e, he, hes⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * s.1 = |s.1| := by
    rcases le_total 0 s.1 with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h0]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h0]⟩
  have hs2 : |s.1| < 1 / 2 := abs_lt.2 hs
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hea : ∀ v : ℝ, |e * v| = |v| := fun v => by rcases he with rfl | rfl <;> simp
  set t := |s.1|
  have hse : s.1 = e * t := by rw [← hes, ← mul_assoc, hee, one_mul]
  have hline : C.line (l, e * t) = C.window (l, s) := by
    rw [line, ← hse, middle_coe hs2.le]
  set Zl := Z e l
  have hZI : Zl ∈ Ioc a₁ (1 / 4) := by
    rcases he with rfl | rfl
    · simpa [Zl, Z] using hZpI l
    · simpa [Zl, Z, show (-1 : ℝ) ≠ 1 by norm_num] using hZnI l
  have hcross : ∀ u ∈ Icc a (1 / 2),
      (u < Zl → e * P.cutGap φ ε (C.collar (C.line (l, e * u), η (C.line (l, e * u)))) < 0) ∧
      (Zl < u → Zl < 1 / 4 →
        0 < e * P.cutGap φ ε (C.collar (C.line (l, e * u), η (C.line (l, e * u))))) ∧
      (u = Zl → Zl < 1 / 4 →
        P.cutGap φ ε (C.collar (C.line (l, e * u), η (C.line (l, e * u)))) = 0) ∧
      (u = 1 / 4 → (0 < e * P.cutGap φ ε (C.collar (C.line (l, e * u), η (C.line (l, e * u)))) ↔
        Zl < 1 / 4)) := by
    rcases he with rfl | rfl
    · simpa [Zl, Z] using hZp l
    · simpa [Zl, Z, show (-1 : ℝ) ≠ 1 by norm_num] using hZn l
  -- the moved point
  obtain ⟨s', hs', -, -, hs0⟩ := hM 0 l s
  have ht' := hs0 rfl e he (by rw [hes]; exact hsa) (by rw [hes]; exact hs2)
  rw [hes] at ht'
  have hpI : Zl ∈ Ioo a (1 / 2) := ⟨ha.trans hZI.1, by linarith [hZI.2]⟩
  have hqI : a₁ ∈ Ioo a (1 / 2) := ⟨ha, by linarith⟩
  have h4I : (1 / 4 : ℝ) ∈ Ioo a (1 / 2) := ⟨by linarith, by norm_num⟩
  set t' := bend a (1 / 2) Zl a₁ t
  have htI : t' ∈ Icc a (1 / 2) := bend_mem_Icc hpI hqI ⟨hsa, hs2.le⟩
  have hst' : |s'.1| = t' := by rw [← hea, ht', abs_of_nonneg (ha0.le.trans htI.1)]
  have ht2 : t' < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = bend a (1 / 2) Zl a₁ (1 / 2) from (bend_of_right_le hpI le_rfl).symm]
    exact bend_strictMono hpI hqI hs2
  obtain ⟨l', hl', -, hsgn⟩ := hHwin 0 l s' (hst'.trans_lt ht2)
  obtain ⟨hge, hle⟩ := hsgn rfl
  simp only [θ, hs', hl']
  have hg2 := C.gauge_window_eq_iff hγ2 h.thin.two_mul_div_le h.sheet l' s'
  have hg1 : 2 * ε / c ≤ cutGauge φ (C.window (l', s')).1 ↔ a₁ ≤ t' := by
    rw [← not_lt, C.gauge_window_lt_iff hγ2 h.thin.two_mul_div_le h.sheet, hst', not_lt]
  rw [hg1, hg2, hst', C.im_window]
  set σ' := P.sign (C.window (l', s')).1
  rcases lt_trichotomy t Zl with hlt | heq | hlt
  · -- before the crossing
    have hlo : t' < a₁ := by
      rw [← bend_apply (q := a₁) hpI]
      exact bend_strictMono hpI hqI hlt
    have := (hcross t ⟨hsa, hs2.le⟩).1 hlt
    rw [hline] at this
    exact iff_of_false (fun h0 => by rw [h0, mul_zero] at this; exact lt_irrefl _ this)
      fun hh => hh.elim (fun hh => hh.2.not_gt hlo) fun hh => hlo.ne hh.1
  all_goals
    -- from the crossing on the slide is the level
    have hge1 : a₁ ≤ t' := by
      rw [← bend_apply (q := a₁) hpI]
      exact (bend_strictMono hpI hqI).monotone (by linarith)
    have hes' : s'.1 = e * t' := by rw [← ht', ← mul_assoc, hee, one_mul]
    have hslide : C.margin * sl s' = e * C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) t') := by
      have h0 : sl t' = C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) t') / C.margin :=
        C.slide_eq ha0 ha hge1
      rw [hes']
      rcases he with rfl | rfl
      · rw [one_mul, h0, mul_div_cancel₀ _ hm.ne', one_mul]
      · rw [neg_one_mul, show sl (-t') = -sl t' from C.slide_neg .., h0, mul_neg,
          mul_div_cancel₀ _ hm.ne', neg_one_mul]
    set q := C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) t')
    rw [hslide] at hge hle
    have hquarter : ∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ G,
        G = P.cutGap φ ε (C.collar (C.line (l, e * u), η (C.line (l, e * u)))) →
        (0 ≤ G ↔ e * C.crossAt ε u ≤ P.sign l.1) ∧ (G ≤ 0 ↔ P.sign l.1 ≤ e * C.crossAt ε u) := by
      intro u hu G hG
      have hu' : (middle (e * u)).1 = e * u :=
        middle_eq (by rw [hea, abs_of_pos (by linarith [hu.1])]; exact hu.2)
      have := h.cutGap_window_iff l (s := middle (e * u))
        (by rw [hu', hea, abs_of_pos (by linarith [hu.1])]; exact hu.1)
      have hodd : C.crossAt ε (e * u) = e * C.crossAt ε u := by
        rcases he with rfl | rfl
        · rw [one_mul, one_mul]
        · rw [neg_one_mul, C.crossAt_neg, neg_one_mul]
      rw [hu', hodd] at this
      exact hG ▸ this
  · -- at the crossing
    have htt : t' = a₁ := by simp only [t', heq, bend_apply hpI]
    have hq : q = C.crossAt ε (1 / 4) := by simp only [q, htt, bend_apply hqI]
    have hmul : 0 ≤ σ' * (C.width * s'.1) ↔ 0 ≤ e * σ' := by
      rw [hes', show σ' * (C.width * (e * t')) = e * σ' * (C.width * t') by ring,
        mul_nonneg_iff_of_pos_right (mul_pos hw (by linarith [htI.1]))]
    rw [hmul]
    obtain ⟨hG4, hG4'⟩ := hquarter (1 / 4) ⟨le_rfl, by norm_num⟩ _ rfl
    have h44 := (hcross (1 / 4) ⟨h4I.1.le, by norm_num⟩).2.2.2 rfl
    set G4 := P.cutGap φ ε (C.collar (C.line (l, e * (1 / 4)), η (C.line (l, e * (1 / 4)))))
    have hσG : 0 ≤ e * σ' ↔ 0 ≤ e * G4 := by
      rcases he with rfl | rfl
      · simp only [one_mul] at hge hG4 hq ⊢
        rw [hge, hG4, hq]
      · simp only [neg_one_mul, neg_nonneg] at hle hG4' ⊢
        rw [hle, hG4', hq]
    rcases hZI.2.lt_or_eq with h4 | h4
    · have h0 := (hcross t ⟨hsa, hs2.le⟩).2.2.1 heq h4
      rw [hline] at h0
      exact iff_of_true h0 (Or.inr ⟨htt, hσG.2 (h44.2 h4).le⟩)
    · have ht4 : t = 1 / 4 := heq.trans h4
      have hG : P.cutGap φ ε (C.collar (C.window (l, s), η (C.window (l, s)))) = G4 := by
        simp only [G4, ← ht4, hline]
      have hnp : e * G4 ≤ 0 := not_lt.1 fun hp => (h44.1 hp).ne h4
      rw [hG]
      refine ⟨fun h0 => Or.inr ⟨htt, hσG.2 (by rw [h0, mul_zero])⟩, fun hh => ?_⟩
      have h1 : 0 ≤ e * σ' := hh.elim (fun hh => by rw [hh.1, mul_zero]) And.right
      exact (mul_eq_zero.1 (le_antisymm hnp (hσG.1 h1))).resolve_left
        (fun h0 => by simp [h0] at hee)
  · -- beyond the crossing
    have hgt : a₁ < t' := by
      rw [← bend_apply (q := a₁) hpI]
      exact bend_strictMono hpI hqI hlt
    rw [or_iff_left fun hh => hgt.ne' hh.1, and_iff_left hge1]
    rcases hZI.2.lt_or_eq with h4 | h4
    · have h0 := (hcross t ⟨hsa, hs2.le⟩).2.1 hlt h4
      rw [hline] at h0
      refine iff_of_false (fun h00 => by rw [h00, mul_zero] at h0; exact lt_irrefl _ h0)
        fun hh => ?_
      set u := bend a (1 / 2) a₁ (1 / 4) t'
      have hu4 : 1 / 4 < u := by
        rw [← bend_apply (q := (1 / 4 : ℝ)) hqI]
        exact bend_strictMono hqI h4I hgt
      have hu2 : u ≤ 1 / 2 := (bend_mem_Icc hqI h4I htI).2
      have hqlt : q < C.crossAt ε (1 / 4) :=
        h.thin.crossAt_lt h.sheet l (s := ⟨1 / 4, by norm_num⟩)
          (s' := ⟨u, by linarith, by linarith⟩) (by norm_num) hu4
      obtain ⟨hG4, hG4'⟩ := hquarter (1 / 4) ⟨le_rfl, by norm_num⟩ _ rfl
      have hp := ((hcross (1 / 4) ⟨h4I.1.le, by norm_num⟩).2.2.2 rfl).2 h4
      rcases he with rfl | rfl
      · simp only [one_mul] at hle hG4 hp
        linarith [hG4.1 hp.le, hle.1 hh.le]
      · simp only [neg_one_mul, neg_pos] at hge hG4' hp
        linarith [hG4'.1 hp.le, hge.1 hh.ge]
    · have hback : bend a (1 / 2) a₁ (1 / 4) t' = t := by
        simp only [t', h4]
        exact bend_bend h4I hqI t
      obtain ⟨hG, hG'⟩ := hquarter t ⟨by linarith, hs2.le⟩ _ rfl
      rw [hline] at hG hG'
      rw [le_antisymm_iff, le_antisymm_iff, hle, hge, hG, hG']
      simp only [q, hback]

end IsGraph

end Bounds

end Canon.Sutured.CutCollar

end
