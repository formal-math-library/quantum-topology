import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetCollar

/-!
# The plus part of a thin cut along the sheet

Above half the small height the plus part of a thin cut is the part seen from the negative side of
the sheet, a graph over the sheet. So it has the Euler characteristic of the sheet, and between
half the height and the height that of the rim.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_hasEulerChar_sheetPart`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

namespace IsThin

variable (hB : B.IsThin c ε)
include hB

/-- High on the cut one is near the sheet, off it. -/
theorem near_sheet (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : c / 2 ≤ P.height z) :
    0 < cutGauge φ z ∧ cutGauge φ z ≤ 2 * ε / c ∧ |(φ z).im| < C.width ∧ 0 < (φ z).re ∧
      (φ z).im ≠ 0 := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hpos : 0 < P.height z := lt_of_lt_of_le (half_pos hc) hh
  have he : cutGauge φ z * P.height z = ε := sub_eq_zero.1 hz
  have hD : 0 < cutGauge φ z := pos_of_mul_pos_left (he ▸ hε) hpos.le
  have hle : cutGauge φ z ≤ 2 * ε / c := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hh hD.le]
  have hsmall : 2 * ε / c < C.width ^ 2 := by
    rw [div_lt_iff₀ hc]
    nlinarith [hB.width_height, mul_pos hc (pow_pos hw 2)]
  have hn := hφ.norm_eq_one z hpos.le
  have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
  have hre : 0 < (φ z).re := by
    by_contra hre
    have h2 := normSq_sub_one_eq hn
    rw [cutGauge] at hle
    linarith
  refine ⟨hD, hle, ?_, hre, fun h0 => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 hw.le ?_
    rw [sq_abs]
    exact lt_of_le_of_lt ((sq_im_le_normSq_sub_one _).trans hle) hsmall
  · have h2 := normSq_sub_one_le_two_mul hn hre.le
    rw [h0] at h2
    simp only [cutGauge] at hD
    norm_num at h2
    linarith

/-- There the cut suture function and the imaginary part have strictly opposite signs. -/
theorem cutSign_mul_im_neg (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : c / 2 ≤ P.height z) : P.cutSign φ z * (φ z).im < 0 := by
  obtain ⟨hD, hle, -, hre, hne⟩ := hB.near_sheet hφ hz hh
  have hc := hB.height_pos
  have hpos : 0 < P.height z := lt_of_lt_of_le (half_pos hc) hh
  have hM : 0 < B.bound := zero_lt_one.trans_le B.one_le_bound
  have hσ := abs_le.1 (B.abs_sign_le z hpos.le)
  have hv : (φ z).im ^ 2 ≤ 2 * ε / c := (sq_im_le_normSq_sub_one _).trans hle
  have hD2 : cutGauge φ z ≤ 2 * (φ z).im ^ 2 :=
    normSq_sub_one_le_two_mul (hφ.norm_eq_one z hpos.le) hre.le
  have hsmall : 4 * B.bound * |(φ z).im| < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
    rw [mul_pow, sq_abs]
    calc (4 * B.bound) ^ 2 * (φ z).im ^ 2 ≤ (4 * B.bound) ^ 2 * (2 * ε / c) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ < c ^ 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hc]
          nlinarith [hB.width_cube, hB.width_pos, pow_pos hM 2]
  have hmain : cutGauge φ z * B.bound < P.height z * |(φ z).im| := by
    have habs : 0 < |(φ z).im| := abs_pos.2 hne
    calc cutGauge φ z * B.bound ≤ 2 * |(φ z).im| ^ 2 * B.bound := by
          rw [sq_abs]; exact mul_le_mul_of_nonneg_right hD2 hM.le
      _ = |(φ z).im| * (2 * B.bound * |(φ z).im|) := by ring
      _ < |(φ z).im| * (c / 2) := mul_lt_mul_of_pos_left (by linarith) habs
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hh habs.le
  have h1 := mul_le_mul_of_nonneg_left hσ.1 hD.le
  have h2 := mul_le_mul_of_nonneg_left hσ.2 hD.le
  rcases lt_or_gt_of_ne hne with hneg | hpos'
  · rw [abs_of_neg hneg] at hmain
    refine mul_neg_of_pos_of_neg ?_ hneg
    simp only [cutSign]
    nlinarith
  · rw [abs_of_pos hpos'] at hmain
    refine mul_neg_of_neg_of_pos ?_ hpos'
    simp only [cutSign]
    nlinarith

/-- There the cut suture function is non-negative on the negative side of the sheet. -/
theorem cutSign_nonneg_iff_im (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : c / 2 ≤ P.height z) : 0 ≤ P.cutSign φ z ↔ (φ z).im < 0 := by
  rcases mul_neg_iff.1 (hB.cutSign_mul_im_neg hφ hz hh) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true h1.le h2
  · exact iff_of_false h1.not_ge h2.not_gt

omit hB in
/-- Along the band of the sheet small heights are passed by all points or by none. -/
theorem le_height_sheetBand_iff {a : ℝ} (ha : 2 * a ≤ C.depth)
    (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1) :
    (a ≤ P.height (C.sheetBand (l, s)) ↔ a ≤ P.height l.1) ∧
      (a < C.depth / 2 → (a < P.height (C.sheetBand (l, s)) ↔ a < P.height l.1)) := by
  rcases lt_or_ge (P.height l.1) C.depth with h | h
  · rw [C.height_sheetBand_eq l s h]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · have := C.depth_le_height_sheetBand l s h
    exact ⟨iff_of_true (by linarith) (by linarith [C.depth_pos]),
      fun ha' => iff_of_true (by linarith) (by linarith [C.depth_pos])⟩

/-- Along the band of the sheet heights from half the small height on are kept. -/
theorem height_sheetBand_iff {J : Set ℝ} (hJ : J = Ici (c / 2) ∨ J = Ioi (c / 2))
    (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1) :
    P.height (C.sheetBand (l, s)) ∈ J ↔ P.height l.1 ∈ J := by
  obtain ⟨h1, h2⟩ := le_height_sheetBand_iff (C := C) (a := c / 2)
    (by linarith [hB.height_lt_depth, hB.height_pos]) l s
  rcases hJ with rfl | rfl
  exacts [h1, h2 (by linarith [hB.height_lt_depth, hB.height_pos])]

/-- On either side of a point of the sheet of height at least half the small height lies a point
of the cut. -/
theorem exists_sheetBand (hφ : P.IsSheet φ) (e : Bool)
    {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1) :
    ∃ s : Ioo (-1 : ℝ) 1, 0 < (bif e then 1 else -1) * s.1 ∧
      P.cutHeight φ ε (C.sheetBand (l, s)) = 0 := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have hd := hB.height_lt_depth
  set σ : ℝ := bif e then 1 else -1
  have hσσ : σ * σ = 1 := by cases e <;> simp [σ]
  have hh : ∀ s, c / 2 ≤ P.height (C.sheetBand (l, s)) := fun s =>
    (le_height_sheetBand_iff (by linarith) l s).1.2 hl
  set r := 2 * Real.sqrt (ε / c) / C.width with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hw, ← lt_div_iff₀' two_pos, Real.sqrt_lt' (by positivity), div_lt_iff₀ hc]
    nlinarith [hB.width_height, mul_pos hc (pow_pos hw 2)]
  have habs : ∀ u, |σ * u| = |u| := fun u => by
    rw [abs_mul, show |σ| = 1 by cases e <;> simp [σ], one_mul]
  let lev : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨σ * max 0 (min r s), abs_lt.1 (by
    rw [habs, abs_of_nonneg (le_max_left _ _)]
    exact max_lt one_pos (min_lt_of_left_lt hr1))⟩
  have hlev : ∀ s ∈ Icc 0 r, (lev s).1 = σ * s := fun s hs => by
    simp [lev, min_eq_right hs.2, hs.1]
  have hf : Continuous fun s => P.cutHeight φ ε (C.sheetBand (l, lev s)) :=
    (P.continuous_cutHeight hφ.contMDiff.continuous ε).comp
      (C.isOpenEmbedding_sheetBand.continuous.comp
        (continuous_const.prodMk (by fun_prop : Continuous lev)))
  have h0 : P.cutHeight φ ε (C.sheetBand (l, lev 0)) = -ε := by
    rw [show lev 0 = ⟨0, by norm_num⟩ from
      Subtype.ext ((hlev 0 ⟨le_rfl, hr0.le⟩).trans (mul_zero _)), C.sheetBand_zero]
    simp [cutHeight, cutGauge, l.2.1.2]
  have h1 : 0 ≤ P.cutHeight φ ε (C.sheetBand (l, lev r)) := by
    set z := C.sheetBand (l, lev r)
    have hu : (φ z).im = C.width * (σ * r) := by rw [C.im_sheetBand, hlev _ ⟨hr0.le, le_rfl⟩]
    have hD : 4 * ε / c ≤ cutGauge φ z := by
      refine le_trans (le_of_eq ?_) (sq_im_le_normSq_sub_one _)
      rw [hu, mul_left_comm, mul_pow, sq σ, hσσ, one_mul, hr, mul_div_cancel₀ _ hw.ne', mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    show 0 ≤ cutGauge φ z * P.height z - ε
    have := mul_le_mul hD (hh (lev r)) (by positivity) (le_trans (by positivity) hD)
    rw [show 4 * ε / c * (c / 2) = 2 * ε by field_simp; ring] at this
    linarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hr0.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (P.cutHeight φ ε (C.sheetBand (l, lev 0)))
      (P.cutHeight φ ε (C.sheetBand (l, lev r))) from ⟨by linarith [h0], h1⟩)
  have hs0 : s ≠ 0 := fun h => by
    simp only [h, h0] at hse
    linarith
  exact ⟨lev s, by rw [hlev s hs, ← mul_assoc, hσσ, one_mul]; exact lt_of_le_of_ne hs.1 hs0.symm,
    hse⟩

/-- On either side of a point of the sheet of height at least half the small height lies at most
one point of the cut. -/
theorem sheetBand_unique (hφ : P.IsSheet φ) (e : Bool)
    {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1) {a b : Ioo (-1 : ℝ) 1}
    (ha : 0 < (bif e then 1 else -1) * a.1 ∧ P.cutHeight φ ε (C.sheetBand (l, a)) = 0)
    (hb : 0 < (bif e then 1 else -1) * b.1 ∧ P.cutHeight φ ε (C.sheetBand (l, b)) = 0) :
    a = b := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have hd := hB.height_lt_depth
  set σ : ℝ := bif e then 1 else -1
  have hσσ : σ * σ = 1 := by cases e <;> simp [σ]
  have hh : ∀ s, c / 2 ≤ P.height (C.sheetBand (l, s)) := fun s =>
    (le_height_sheetBand_iff (by linarith) l s).1.2 hl
  have habs : ∀ u, |σ * u| = |u| := fun u => by
    rw [abs_mul, show |σ| = 1 by cases e <;> simp [σ], one_mul]
  -- two such points differ too little
  by_contra hne
  wlog hab : σ * a.1 < σ * b.1 generalizing a b with H
  · refine H hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hab) fun h => hne (Subtype.ext ?_))
    have := congrArg (σ * ·) h
    simp only [← mul_assoc, hσσ, one_mul] at this
    exact this.symm
  obtain ⟨hn1, hle1, -, hre1, -⟩ := hB.near_sheet hφ ha.2 (hh a)
  obtain ⟨-, -, -, hre2, -⟩ := hB.near_sheet hφ hb.2 (hh b)
  set za := C.sheetBand (l, a)
  set zb := C.sheetBand (l, b)
  set α := σ * a.1
  set β := σ * b.1
  have hua : |(φ za).im| = C.width * α := by
    rw [C.im_sheetBand, abs_mul, abs_of_pos hw, ← habs a.1, abs_of_pos ha.1]
  have hub : |(φ zb).im| = C.width * β := by
    rw [C.im_sheetBand, abs_mul, abs_of_pos hw, ← habs b.1, abs_of_pos hb.1]
  have hna := hφ.norm_eq_one za (le_trans (half_pos hc).le (hh a))
  have hgap := sq_im_sub_le_normSq_sub hna
    (hφ.norm_eq_one zb (le_trans (half_pos hc).le (hh b))) hre1 hre2
    (by rw [hua, hub]; exact mul_le_mul_of_nonneg_left hab.le hw.le)
  rw [← sq_abs, hub, ← sq_abs (φ za).im, hua] at hgap
  have ea : cutGauge φ za * P.height za = ε := sub_eq_zero.1 ha.2
  have eb : cutGauge φ zb * P.height zb = ε := sub_eq_zero.1 hb.2
  have hΔ : |a.1 - b.1| = β - α := by
    rw [← habs (a.1 - b.1), mul_sub, abs_sub_comm]
    exact abs_of_pos (sub_pos.2 hab)
  have hD1 : cutGauge φ za ≤ 2 * (C.width * α) ^ 2 := by
    rw [← hua, sq_abs]
    exact normSq_sub_one_le_two_mul hna hre1.le
  have hα : (C.width * α) ^ 2 ≤ 2 * ε / c := by
    rw [← hua, sq_abs]
    exact (sq_im_le_normSq_sub_one _).trans hle1
  have hmain : C.width ^ 2 * (β ^ 2 - α ^ 2) * (c / 2) ≤
      2 * (C.width * α) ^ 2 * (B.speed * (β - α)) := by
    calc C.width ^ 2 * (β ^ 2 - α ^ 2) * (c / 2)
        ≤ (cutGauge φ zb - cutGauge φ za) * P.height zb := by
          refine mul_le_mul (le_trans (le_of_eq (by ring)) hgap) (hh b) (half_pos hc).le ?_
          exact le_trans (sub_nonneg.2 (pow_le_pow_left₀ (mul_nonneg hw.le ha.1.le)
            (mul_le_mul_of_nonneg_left hab.le hw.le) 2)) hgap
      _ = cutGauge φ za * (P.height za - P.height zb) := by linear_combination eb - ea
      _ ≤ cutGauge φ za * (B.speed * |a.1 - b.1|) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B.height_sheetBand l a b)) hn1.le
      _ ≤ _ := by
          rw [hΔ]
          exact mul_le_mul_of_nonneg_right hD1 (mul_nonneg hK.le (sub_pos.2 hab).le)
  have hsum : (β + α) * (c / 2) ≤ 2 * α ^ 2 * B.speed := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos hw 2) (sub_pos.2 hab))
    calc C.width ^ 2 * (β - α) * ((β + α) * (c / 2))
        = C.width ^ 2 * (β ^ 2 - α ^ 2) * (c / 2) := by ring
      _ ≤ _ := hmain
      _ = _ := by ring
  have hαK : c < 4 * α * B.speed := by
    refine lt_of_mul_lt_mul_left (?_ : α * c < α * (4 * α * B.speed)) ha.1.le
    nlinarith [mul_lt_mul_of_pos_right hab (half_pos hc)]
  have hkey := pow_lt_pow_left₀ hαK hc.le two_ne_zero
  have hα' : (C.width * α) ^ 2 * c ≤ 2 * ε := (le_div_iff₀ hc).1 hα
  nlinarith [mul_lt_mul_of_pos_right hkey (mul_pos hc (pow_pos hw 2)), hB.width_sheet,
    mul_pos (pow_pos hK 2) hε, mul_le_mul_of_nonneg_left hα' (sq_nonneg (4 * B.speed))]

/-- On either side of a point of the sheet of height at least half the small height lies one point
of the cut. -/
theorem existsUnique_sheetBand (hφ : P.IsSheet φ) (e : Bool)
    {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1) :
    ∃! s : Ioo (-1 : ℝ) 1, 0 < (bif e then 1 else -1) * s.1 ∧
      P.cutHeight φ ε (C.sheetBand (l, s)) = 0 :=
  have ⟨s, hs⟩ := hB.exists_sheetBand hφ e hl
  ⟨s, hs, fun _ ha => hB.sheetBand_unique hφ e hl ha hs⟩

/-- Above a small height each side of the cut is a graph over the sheet along the band. -/
theorem exists_sheetGraph [T2Space N] (hφ : P.IsSheet φ) (e : Bool) {a : ℝ} (ha : c / 2 ≤ a)
    (had : 2 * a ≤ C.depth) :
    ∃ E : {z // P.cutHeight φ ε z = 0 ∧ a ≤ P.height z ∧ 0 ≤ (bif e then 1 else -1) * (φ z).im}
        ≃ₜ {z // z ∈ P.sheet φ ∧ a ≤ P.height z},
      ∀ z, ∃ p, C.sheetBand p = z.1 ∧ p.1.1 = (E z).1 := by
  have hc := hB.height_pos
  have ha0 : 0 < a := lt_of_lt_of_le (half_pos hc) ha
  set σ : ℝ := bif e then 1 else -1
  have hu : Continuous fun z => σ * (φ z).im :=
    continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)
  set A : Set N := {z | P.cutHeight φ ε z = 0 ∧ a ≤ P.height z ∧ 0 ≤ σ * (φ z).im}
  have hA : IsCompact A := P.isCompact_side.of_isClosed_subset
    ((isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const).inter
      ((isClosed_le continuous_const P.continuous_height).inter
        (isClosed_le continuous_const hu)))
    fun z hz => (ha0.le.trans hz.2.1 : (0 : ℝ) ≤ P.height z)
  have : CompactSpace {z // P.cutHeight φ ε z = 0 ∧ a ≤ P.height z ∧ 0 ≤ σ * (φ z).im} :=
    isCompact_iff_compactSpace.1 hA
  have hex : ∀ z : A, ∃ p, C.sheetBand p = z.1 := fun z => by
    obtain ⟨-, -, h1, h2, -⟩ := hB.near_sheet hφ z.2.1 (ha.trans z.2.2.1)
    exact C.mem_range_sheetBand z.1 (ha0.trans_le z.2.2.1) h1 h2
  choose p hp using hex
  have hpl : ∀ z : A, a ≤ P.height (p z).1.1 ∧ 0 < σ * (p z).2.1 := fun z => by
    have hpz : C.sheetBand ((p z).1, (p z).2) = z.1 := hp z
    refine ⟨(le_height_sheetBand_iff had _ (p z).2).1.1 (by rw [hpz]; exact z.2.2.1), ?_⟩
    have hne := (hB.near_sheet hφ z.2.1 (ha.trans z.2.2.1)).2.2.2.2
    have hnn := z.2.2.2
    rw [← hpz, C.im_sheetBand] at hne hnn
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (mul_left_comm σ _ _ ▸ hnn) C.width_pos)
      fun h0 => hne ?_
    have hσ : σ ≠ 0 := by cases e <;> simp [σ]
    rw [(mul_eq_zero.1 h0.symm).resolve_left hσ, mul_zero]
  let f : A → {z // z ∈ P.sheet φ ∧ a ≤ P.height z} := fun z =>
    ⟨(p z).1.1, (p z).1.2.1, (hpl z).1⟩
  have hpc : Continuous p := C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun z => (hp z).symm)
  have hfc : Continuous f := (continuous_subtype_val.comp hpc.fst).subtype_mk _
  have hon : ∀ z : A, 0 < σ * (p z).2.1 ∧
      P.cutHeight φ ε (C.sheetBand ((p z).1, (p z).2)) = 0 := fun z =>
    ⟨(hpl z).2, by rw [show C.sheetBand ((p z).1, (p z).2) = z.1 from hp z]; exact z.2.1⟩
  have hinj : Injective f := fun z z' hzz => by
    have h1 : (p z).1 = (p z').1 := Subtype.ext (congrArg (fun q => (q.1 : N)) hzz :)
    have h2 : (p z).2 = (p z').2 :=
      (hB.existsUnique_sheetBand hφ e (ha.trans (hpl z).1)).unique (hon z) (h1 ▸ hon z')
    exact Subtype.ext (by rw [← hp z, ← hp z', Prod.ext h1 h2])
  have hsurj : Surjective f := fun x => by
    let l : {l // l ∈ P.sheet φ ∧ 0 < P.height l} := ⟨x.1, x.2.1, ha0.trans_le x.2.2⟩
    obtain ⟨s, ⟨hs, hse⟩, -⟩ := hB.existsUnique_sheetBand hφ e (l := l) (ha.trans x.2.2)
    have hz : C.sheetBand (l, s) ∈ A := ⟨hse, (le_height_sheetBand_iff had l s).1.2 x.2.2, by
      rw [C.im_sheetBand, mul_left_comm]
      exact (mul_pos C.width_pos hs).le⟩
    refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
    exact congrArg (fun q => (q.1 : N)) (C.isOpenEmbedding_sheetBand.injective (hp ⟨_, hz⟩))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc,
    fun z => ⟨p z, hp z, rfl⟩⟩

/-- Above half the small height the plus part of the cut is homeomorphic to the sheet. -/
theorem exists_sheetProject [T2Space N] (hφ : P.IsSheet φ) :
    ∃ e : {z // P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧ 0 ≤ P.cutSign φ z} ≃ₜ
        {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z},
      ∀ z, ∀ J, (J = Ici (c / 2) ∨ J = Ioi (c / 2) ∨ J = Ioo (c / 2) c) →
        (P.height (e z).1 ∈ J ↔ P.height z.1 ∈ J) := by
  have hc := hB.height_pos
  have hd := hB.height_lt_depth
  obtain ⟨E, hE⟩ := hB.exists_sheetGraph hφ false le_rfl (by linarith)
  have hsets : {z | P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧ 0 ≤ P.cutSign φ z} =
      {z | P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧
        0 ≤ (bif false then (1 : ℝ) else -1) * (φ z).im} := Set.ext fun z =>
    and_congr_right fun h0 => and_congr_right fun hh => by
      rw [hB.cutSign_nonneg_iff_im hφ h0 hh]
      have hne := (hB.near_sheet hφ h0 hh).2.2.2.2
      simp [hne.le_iff_lt]
  refine ⟨(Homeomorph.setCongr hsets).trans E, fun z J hJ => ?_⟩
  obtain ⟨⟨l, s⟩, hps, hpl⟩ := hE (Homeomorph.setCongr hsets z)
  change P.height (E (Homeomorph.setCongr hsets z)).1 ∈ J ↔ _
  rw [← show l.1 = (E (Homeomorph.setCongr hsets z)).1 from hpl,
    ← show C.sheetBand (l, s) = z.1 from hps]
  obtain ⟨h1, h2⟩ := le_height_sheetBand_iff (C := C) (a := c / 2) (by linarith) l s
  rcases hJ with rfl | rfl | rfl
  · exact h1.symm
  · exact (h2 (by linarith)).symm
  · refine and_congr (h2 (by linarith)).symm ?_
    rcases lt_or_ge (P.height l.1) C.depth with h | h
    · rw [C.height_sheetBand_eq l s h]
    · have := C.depth_le_height_sheetBand l s h
      exact iff_of_false (by linarith) (by linarith)

/-- The plus part of the cut above half the small height has the Euler characteristic of the
sheet, and below the height that of the rim. -/
theorem exists_hasEulerChar_sheetPart [T2Space N] (hφ : P.IsSheet φ) {e : ℤ}
    (hcut : HasEulerChar {z // P.cutHeight φ ε z = 0} e) (hrim : HasEulerChar (P.rim φ) 0) :
    ∃ s, HasEulerChar (P.sheet φ) s ∧
      HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ c / 2 < P.height z ∧ 0 ≤ P.cutSign φ z} s ∧
      HasEulerChar
        ↥{z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ Ioo (c / 2) c ∧ 0 ≤ P.cutSign φ z} 0 := by
  have hc := hB.height_pos
  have hd := hB.height_lt_depth
  obtain ⟨E, hE⟩ := hB.exists_sheetProject hφ
  have hpart : ∀ J : Set ℝ, (J = Ioi (c / 2) ∨ J = Ioo (c / 2) c) → Nonempty
      ({z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ J ∧ 0 ≤ P.cutSign φ z} ≃ₜ
        {z | z ∈ P.sheet φ ∧ P.height z ∈ J}) := by
    intro J hJ
    have hJ' : ∀ r ∈ J, c / 2 ≤ r := by
      rcases hJ with rfl | rfl
      · exact fun r hr => le_of_lt hr
      · exact fun r hr => le_of_lt hr.1
    let i : {z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ J ∧ 0 ≤ P.cutSign φ z} →
        {z // P.cutHeight φ ε z = 0 ∧ c / 2 ≤ P.height z ∧ 0 ≤ P.cutSign φ z} := fun z =>
      ⟨z.1, z.2.1, hJ' _ z.2.2.1, z.2.2.2⟩
    let k : {z | z ∈ P.sheet φ ∧ P.height z ∈ J} →
        {z // z ∈ P.sheet φ ∧ c / 2 ≤ P.height z} := fun z => ⟨z.1, z.2.1, hJ' _ z.2.2⟩
    have hto : ∀ z, (E (i z)).1 ∈ {z | z ∈ P.sheet φ ∧ P.height z ∈ J} := fun z =>
      ⟨(E (i z)).2.1, (hE (i z) J (Or.inr hJ)).2 z.2.2.1⟩
    have hinv : ∀ z, (E.symm (k z)).1 ∈
        {z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ J ∧ 0 ≤ P.cutSign φ z} := fun z => by
      have h := (hE (E.symm (k z)) J (Or.inr hJ)).1
      rw [E.apply_symm_apply] at h
      exact ⟨(E.symm (k z)).2.1, h z.2.2, (E.symm (k z)).2.2.2⟩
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
  have hmid := (C.hasEulerChar_sheet_between (a := c / 2) (b := c) (half_pos hc).le (by linarith)
    (by linarith) hrim).of_homeomorph em.symm
  -- existence from the whole edge of the cut
  set E₀ : Set N := {z | P.cutHeight φ ε z = 0}
  set O₁ : Set N := {z | c / 2 < P.height z ∧ (φ z).im < 0}
  set O₂ : Set N := {z | P.height z < c} ∪ {z | 0 < (φ z).im}
  have hu : Continuous fun z => (φ z).im := Complex.continuous_im.comp hφ.contMDiff.continuous
  have hU : E₀ ∩ O₁ =
      {z | P.cutHeight φ ε z = 0 ∧ c / 2 < P.height z ∧ 0 ≤ P.cutSign φ z} := Set.ext fun z =>
    ⟨fun h => ⟨h.1, h.2.1, (hB.cutSign_nonneg_iff_im hφ h.1 h.2.1.le).2 h.2.2⟩,
      fun h => ⟨h.1, h.2.1, (hB.cutSign_nonneg_iff_im hφ h.1 h.2.1.le).1 h.2.2⟩⟩
  have hUV : (E₀ ∩ O₁) ∩ (E₀ ∩ O₂) =
      {z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ Ioo (c / 2) c ∧ 0 ≤ P.cutSign φ z} := by
    rw [hU]
    ext z
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, -, h3 | h3⟩
      · exact ⟨h0, ⟨h1, h3⟩, h2⟩
      · exact absurd ((hB.cutSign_nonneg_iff_im hφ h0 h1.le).1 h2) (not_lt.2 (le_of_lt h3))
    · exact fun h => ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.1, Or.inl h.2.1.2⟩
  obtain ⟨s, hs⟩ := (HasEulerChar.of_cover_subset (A := E₀) (U := E₀ ∩ O₁) (V := E₀ ∩ O₂)
    ((isOpen_lt continuous_const P.continuous_height).inter (isOpen_lt hu continuous_const))
    ((isOpen_lt P.continuous_height continuous_const).union (isOpen_lt continuous_const hu))
    (inter_comm _ _) (inter_comm _ _)
    (fun z hz => by
      rcases lt_or_ge (P.height z) c with h | h
      · exact Or.inr ⟨hz, Or.inl h⟩
      · rcases lt_or_gt_of_ne (hB.near_sheet hφ hz (by linarith)).2.2.2.2 with h' | h'
        · exact Or.inl ⟨hz, by linarith, h'⟩
        · exact Or.inr ⟨hz, Or.inr h'⟩)
    (by rw [hUV]; exact hmid)).2 hcut
  rw [hU] at hs
  refine ⟨s, ?_, hs, hmid⟩
  obtain ⟨H₁⟩ := C.nonempty_homotopyEquiv_sheet_above (c := c) (by linarith)
    (show c ∈ Ioi (c / 2) by simp [hc]) (isUpperSet_Ioi _)
  obtain ⟨H₂⟩ := C.nonempty_homotopyEquiv_sheet_above (c := c) (by linarith)
    (show c ∈ Ici (0 : ℝ) from hc.le) (isUpperSet_Ici _)
  exact (((hs.of_homeomorph eh).of_homotopyEquiv H₁.symm).of_homotopyEquiv H₂).of_homeomorph
    (Homeomorph.setCongr (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩))

end IsThin

end Canon.Sutured.CutCollar.Bounds

end
