import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Sections

/-!
# Pushing the collar of a cornered cut onto a half of its edge

On either side `e` of the sheet the half of the edge of the collar is that copy of the sheet with
the part of the window on which the sign of the edge is that of `e`. Along the lines of the
window this half moves, off the filled sutures, up to the copy, and the whole collar goes onto
the copy, raised along the collar to the small height and then moved along the band of the sheet.
So a loop of a half off the filled sutures that bounds a disc in the collar bounds one in the
edge off them.

## Main definitions

* `Canon.Sutured.Piece.cornerHalf`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_disc_of_cornerHalf`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The half at the side `e` of the edge of the collar of a cornered cut: the points of the old edge
where the sign is that of `e` or zero, and the copy of the sheet on that side. -/
def cornerHalf (P : Piece N) (φ : N → ℂ) (c ε : ℝ) (e : Bool) : Set N :=
  {x ∈ (P.cornerCut φ c ε true).edge |
    (P.height x = 0 ∧ 0 ≤ (bif e then 1 else -1) * P.sign x) ∨
      (cutGauge φ x * max (P.height x) c = ε ∧ 0 ≤ (bif e then 1 else -1) * (φ x).im)}

/-- The halves are closed. -/
theorem isClosed_cornerHalf (P : Piece N) {φ : N → ℂ} (hφ : P.IsSheet φ) (c ε : ℝ) (e : Bool) :
    IsClosed (P.cornerHalf φ c ε e) := by
  have hgc : Continuous fun x => cutGauge φ x * max (P.height x) c :=
    (Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      (P.continuous_height.max continuous_const)
  have hside : IsClosed P.side := isClosed_le continuous_const P.continuous_height
  have hedge : IsClosed (P.cornerCut φ c ε true).edge :=
    ((isClosed_eq P.continuous_height continuous_const).inter
      (hside.inter (isClosed_le hgc continuous_const))).union
        (hside.inter (isClosed_eq hgc continuous_const))
  exact hedge.inter (((isClosed_eq P.continuous_height continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))).union
      ((isClosed_eq hgc continuous_const).inter (isClosed_le continuous_const
        (continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)))))

end Piece

open Piece

namespace CutCollar.Bounds.IsThin

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

/-- Where the gauge is small the piece is near the sheet, off it where the gauge is not zero. -/
theorem near_sheet_of_gauge (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x)
    (hd : cutGauge φ x ≤ ε / c) :
    |(φ x).im| < C.width ∧ 0 < (φ x).re ∧ (0 < cutGauge φ x → (φ x).im ≠ 0) := by
  have hw := C.width_pos
  have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
  have hn := hφ.norm_eq_one x hx
  have hsmall : cutGauge φ x < C.width ^ 2 := by
    have := hB.div_le_width
    have := pow_pos hw 2
    linarith
  have hre : 0 < (φ x).re := by
    by_contra hre
    have h2 := normSq_sub_one_eq hn
    rw [cutGauge] at hsmall
    linarith
  refine ⟨?_, hre, fun hd0 h0 => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 hw.le ?_
    rw [sq_abs]
    exact lt_of_le_of_lt (sq_im_le_normSq_sub_one _) hsmall
  · have h2 := normSq_sub_one_le_two_mul hn hre.le
    rw [h0] at h2
    simp only [cutGauge] at hd0
    norm_num at h2
    linarith

/-- The gauge is small on the collar. -/
theorem gauge_le_of_mem_side {x : N} (hx : x ∈ (P.cornerCut φ c ε true).side) :
    cutGauge φ x ≤ ε / c := by
  rw [le_div_iff₀ hB.height_pos]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Complex.normSq_nonneg _)).trans hx.2

/-- The copies of the sheet are off the sheet. -/
theorem im_ne_zero_of_copy (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x)
    (hg : cutGauge φ x * max (P.height x) c = ε) : (φ x).im ≠ 0 :=
  (hB.near_sheet_of_gauge hφ hx (hB.gauge_le_of_mem_side ⟨hx, hg.le⟩)).2.2
    (pos_of_mul_pos_left (hg.symm ▸ hB.width_pos) (le_max_of_le_right hB.height_pos.le))

/-- A point of the window in the collar has its parameter within the wall. -/
theorem abs_le_wall (hφ : P.IsSheet φ) {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}
    (h : (C.window (l, s)).1 ∈ (P.cornerCut φ c ε true).side) : |s.1| ≤ C.wall (ε / c) :=
  (C.gauge_window_le_iff (div_pos hB.width_pos hB.height_pos) hB.div_le_width hφ l s).1
    (hB.gauge_le_of_mem_side h)

/-- The filled sutures of the collar are on seams where sign and imaginary part differ. -/
theorem mem_seam_of_filled (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ (P.cornerCut φ c ε true).filled) :
    P.height x = 0 ∧ cutGauge φ x * max (P.height x) c = ε ∧ P.sign x * (φ x).im < 0 := by
  rcases hx with ⟨hf, hs⟩ | ⟨⟨he, -, hg⟩, hsw, -⟩
  · obtain ⟨p, hp⟩ := hB.mem_range_window_of_le (x := ⟨x, (P.filled_subset hf).1⟩)
      (hB.gauge_le_of_mem_side hs)
    exact absurd (show (C.window p).1 ∈ P.filled by rw [hp]; exact hf) (C.window_notMem_filled hφ p)
  · exact ⟨he, hg, by simpa using hsw⟩

/-- The collar rises to the small height along its lines. -/
theorem exists_raise (hφ : P.IsSheet φ) :
    ∃ D : ℝ × N → N, ContinuousOn D (Icc 0 1 ×ˢ (P.cornerCut φ c ε true).side) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ (P.cornerCut φ c ε true).side, 0 ≤ P.height (D (t, y)) ∧
        φ (D (t, y)) = φ y ∧
        cutGauge φ (D (t, y)) * max (P.height (D (t, y))) c =
          cutGauge φ y * max (P.height y) c ∧
        (P.height (D (t, y)) = 0 → D (t, y) = y) ∧ D (0, y) = y ∧ c ≤ P.height (D (1, y)) ∧
        (c ≤ P.height y → D (t, y) = y) := by
  classical
  have hd := C.depth_pos
  have hc := hB.height_pos
  have hc1 : c / C.depth < 1 := (div_lt_one hd).2 (by linarith [hB.height_lt_depth])
  have hc0 : 0 ≤ c / C.depth := div_nonneg hc.le hd.le
  let lev : ℝ × Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun v =>
    ⟨max v.2.1 (min v.1 1 * (c / C.depth)), lt_max_of_lt_left v.2.2.1,
      max_lt v.2.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left hc0 (min_le_right _ _)) hc1)⟩
  have hlev : Continuous lev := by fun_prop
  let D : ℝ × N → N := fun v =>
    if h : ∃ p, C.collar p = v.2 ∧ P.height v.2 ≤ c then
      C.collar (h.choose.1, lev (v.1, h.choose.2)) else v.2
  set q := (P.cornerCut φ c ε true).side
  have hDp : ∀ t (p : P.edge × Ioo (-1 : ℝ) 1), P.height (C.collar p) ≤ c →
      D (t, C.collar p) = C.collar (p.1, lev (t, p.2)) := fun t p hp => by
    have h : ∃ p', C.collar p' = C.collar p ∧ P.height (C.collar p) ≤ c := ⟨p, rfl, hp⟩
    simp only [D]
    rw [dif_pos h, C.isOpenEmbedding_collar.injective h.choose_spec.1]
  have hhigh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ P.height y → D (t, y) = y := fun t ht y hy => by
    by_cases h : ∃ p, C.collar p = y ∧ P.height y ≤ c
    · obtain ⟨p, rfl, hp⟩ := h
      rw [hDp t p hp]
      refine congrArg (fun u => C.collar (p.1, u)) (Subtype.ext (max_eq_left ?_))
      have hpc := hp.antisymm hy
      rw [show p = (p.1, p.2) from rfl, C.height_collar] at hpc
      rw [show min t 1 = t from min_eq_left ht.2, ← hpc, mul_div_cancel_left₀ _ hd.ne']
      exact mul_le_of_le_one_left (nonneg_of_mul_nonneg_right (hpc ▸ hc.le) hd) ht.2
    · exact dif_neg h
  refine ⟨D, ?_, fun t ht y hy => ?_⟩
  · set s₁ : Set (ℝ × N) := Icc 0 1 ×ˢ (q ∩ {y | P.height y ≤ c})
    set s₂ : Set (ℝ × N) := Icc 0 1 ×ˢ (q ∩ {y | c ≤ P.height y})
    have hq : IsClosed q := by
      have : q = P.side ∩ {x | cutGauge φ x * max (P.height x) c ≤ ε} := rfl
      rw [this]
      exact (isClosed_le continuous_const P.continuous_height).inter
        (isClosed_le ((Complex.continuous_normSq.comp
          (hφ.contMDiff.continuous.sub continuous_const)).mul
          (P.continuous_height.max continuous_const)) continuous_const)
    have h₁ : ContinuousOn D s₁ := by
      let F : ℝ × (P.edge × Ioo (-1 : ℝ) 1) → ℝ × N := fun v => (v.1, C.collar v.2)
      have hF : IsInducing F := IsInducing.id.prodMap C.isOpenEmbedding_collar.isInducing
      have hsub : s₁ ⊆ range F := fun v hv => by
        obtain ⟨p, hp⟩ := C.mem_range_collar v.2 hv.2.1.1
          (lt_of_le_of_lt hv.2.2 (by linarith [hB.height_lt_depth]))
        exact ⟨(v.1, p), Prod.ext rfl hp⟩
      rw [← image_preimage_eq_of_subset hsub, hF.continuousOn_image_iff]
      exact (C.isOpenEmbedding_collar.continuous.comp
        (continuous_snd.fst.prodMk (hlev.comp (continuous_fst.prodMk continuous_snd.snd)))
        ).continuousOn.congr fun v hv => hDp v.1 v.2 hv.2.2
    have h₂ : ContinuousOn D s₂ :=
      continuous_snd.continuousOn.congr fun v hv => hhigh v.1 hv.1 v.2 hv.2.2
    refine (h₁.union_of_isClosed h₂ (isClosed_Icc.prod (hq.inter (isClosed_le P.continuous_height
      continuous_const))) (isClosed_Icc.prod (hq.inter (isClosed_le continuous_const
      P.continuous_height)))).mono fun v hv => ?_
    exact (le_total (P.height v.2) c).imp (fun h => ⟨hv.1, hv.2, h⟩) fun h => ⟨hv.1, hv.2, h⟩
  rcases le_total c (P.height y) with hle | hle
  · rw [hhigh t ht y hle, hhigh 1 (by norm_num) y hle, hhigh 0 (by norm_num) y hle]
    exact ⟨hy.1, rfl, rfl, fun _ => rfl, rfl, hle, fun _ => rfl⟩
  obtain ⟨l, s, τ, hτ, rfl, -⟩ := hB.exists_eq_window hy (by linarith)
  rw [C.height_collar] at hle
  have hτc : τ.1 ≤ c / C.depth := (le_div_iff₀' hd).2 hle
  set τ' := lev (t, τ)
  have hτ' : 0 ≤ τ'.1 := hτ.trans (le_max_left _ _)
  have hτ'c : C.depth * τ'.1 ≤ c := (le_div_iff₀' hd).1
    (max_le hτc (mul_le_of_le_one_left hc0 (min_le_right _ _)))
  have hφe : φ (C.collar (C.window (l, s), τ')) = φ (C.collar (C.window (l, s), τ)) := by
    rw [C.apply_collar l s τ' hτ', C.apply_collar l s τ hτ]
  simp only [hDp _ (C.window (l, s), τ) (by rwa [C.height_collar])]
  refine ⟨C.height_nonneg _ hτ', hφe, ?_, fun h0 => ?_, ?_, ?_,
    fun hle' => ?_⟩
  · rw [C.height_collar, C.height_collar, max_eq_right hτ'c, max_eq_right hle]
    simp only [cutGauge, hφe, τ']
  · rw [C.height_collar] at h0
    refine congrArg (fun u => C.collar (C.window (l, s), u)) (Subtype.ext ?_)
    have h1 : τ'.1 = 0 := (mul_eq_zero.1 h0).resolve_left hd.ne'
    have h2 : τ.1 ≤ τ'.1 := le_max_left _ _
    show τ'.1 = τ.1
    linarith
  · refine congrArg (fun u => C.collar (C.window (l, s), u)) (Subtype.ext (max_eq_left ?_))
    simpa using hτ
  · rw [C.height_collar]
    refine le_of_eq ?_
    show c = C.depth * max τ.1 (min (1 : ℝ) 1 * (c / C.depth))
    rw [min_self, one_mul, max_eq_right hτc, mul_div_cancel₀ _ hd.ne']
  · rw [← hDp t (C.window (l, s), τ) (by rwa [C.height_collar])]
    exact hhigh t ht _ hle'

/-- Above the small height the collar moves along the band of the sheet onto either copy. -/
theorem exists_onto_copy [T2Space N] (hφ : P.IsSheet φ) (e : Bool) :
    ∃ R : N → N, ContinuousOn R ((P.cornerCut φ c ε true).side ∩ {y | c ≤ P.height y}) ∧
      ∀ y ∈ (P.cornerCut φ c ε true).side ∩ {y | c ≤ P.height y},
        c ≤ P.height (R y) ∧ cutGauge φ (R y) * max (P.height (R y)) c = ε ∧
        (cutGauge φ y * max (P.height y) c = ε → 0 ≤ (bif e then 1 else -1) * (φ y).im →
          R y = y) := by
  classical
  have hc := hB.height_pos
  have hd := hB.height_lt_depth
  obtain ⟨E, hE⟩ := hB.exists_sheetGraph hφ e (a := c) (by linarith) (by linarith)
  let R : N → N := fun y =>
    if h : ∃ p, C.sheetBand p = y ∧ c ≤ P.height p.1.1 then
      (E.symm ⟨h.choose.1.1, h.choose.1.2.1, h.choose_spec.2⟩).1 else y
  have hRp : ∀ p (hp : c ≤ P.height p.1.1),
      R (C.sheetBand p) = (E.symm ⟨p.1.1, p.1.2.1, hp⟩).1 := fun p hp => by
    have h : ∃ p', C.sheetBand p' = C.sheetBand p ∧ c ≤ P.height p'.1.1 := ⟨p, rfl, hp⟩
    simp only [R]
    rw [dif_pos h]
    exact congrArg (fun x => (E.symm x).1) (Subtype.ext
      (congrArg (fun v => (v.1 : N)) (C.isOpenEmbedding_sheetBand.injective h.choose_spec.1)))
  set T := (P.cornerCut φ c ε true).side ∩ {y | c ≤ P.height y}
  have hT : ∀ y ∈ T, ∃ p, C.sheetBand p = y ∧ c ≤ P.height p.1.1 := fun y hy => by
    have hpos : 0 < P.height y := hc.trans_le hy.2
    obtain ⟨him, hre, -⟩ :=
      hB.near_sheet_of_gauge hφ hpos.le (hB.gauge_le_of_mem_side hy.1)
    obtain ⟨⟨l, s⟩, rfl⟩ := C.mem_range_sheetBand y hpos him hre
    exact ⟨(l, s), rfl, (le_height_sheetBand_iff (by linarith) l s).1.1 hy.2⟩
  refine ⟨R, ?_, fun y hy => ?_⟩
  · rw [← image_preimage_eq_of_subset (s := T) (f := C.sheetBand)
      fun y hy => (hT y hy).imp fun p hp => hp.1,
      C.isOpenEmbedding_sheetBand.isInducing.continuousOn_image_iff]
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hmem : ∀ p : ↥(C.sheetBand ⁻¹' T), c ≤ P.height p.1.1.1 := fun p => by
      obtain ⟨p', hp', hpc⟩ := hT _ p.2
      rwa [← C.isOpenEmbedding_sheetBand.injective hp']
    refine (continuous_subtype_val.comp (E.symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        fun p => ⟨p.1.1.2.1, hmem p⟩))).congr fun p => ?_
    exact (hRp p.1 (hmem p)).symm
  obtain ⟨p, rfl, hp⟩ := hT y hy
  rw [hRp p hp]
  set z := E.symm ⟨p.1.1, p.1.2.1, hp⟩
  have hz := z.2
  refine ⟨hz.2.1, ?_, fun hg hs => ?_⟩
  · rw [max_eq_left hz.2.1]
    exact sub_eq_zero.1 hz.1
  · rw [max_eq_left hy.2] at hg
    let w : {z // P.cutHeight φ ε z = 0 ∧ c ≤ P.height z ∧
        0 ≤ (bif e then 1 else -1) * (φ z).im} :=
      ⟨C.sheetBand p, sub_eq_zero.2 hg, hy.2, hs⟩
    obtain ⟨p', hp', hpE⟩ := hE w
    have : E w = ⟨p.1.1, p.1.2.1, hp⟩ :=
      Subtype.ext (by rw [← hpE, C.isOpenEmbedding_sheetBand.injective hp'])
    show (E.symm _).1 = _
    rw [← this, E.symm_apply_apply]

/-- A half of the edge moves along the window onto its copy, off the filled sutures. -/
theorem exists_slide [T2Space N] (hφ : P.IsSheet φ) (e : Bool) :
    ∃ S : ℝ × N → N, ContinuousOn S (Icc 0 1 ×ˢ P.cornerHalf φ c ε e) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ P.cornerHalf φ c ε e, y ∉ (P.cornerCut φ c ε true).filled →
        S (t, y) ∈ (P.cornerCut φ c ε true).edge \ (P.cornerCut φ c ε true).filled ∧
        S (0, y) = y ∧
        cutGauge φ (S (1, y)) * max (P.height (S (1, y))) c = ε ∧
        0 ≤ (bif e then 1 else -1) * (φ (S (1, y))).im := by
  classical
  set ς : ℝ := bif e then 1 else -1
  have hςς : ς * ς = 1 := by cases e <;> simp [ς]
  have habs : ∀ u, |ς * u| = |u| := fun u => by
    rw [abs_mul, show |ς| = 1 by cases e <;> simp [ς], one_mul]
  have hc := hB.height_pos
  have hγ : 0 < ε / c := div_pos hB.width_pos hc
  obtain ⟨hs₁, hs₁8⟩ := C.wall_pos_lt hγ hB.div_le_width
  set s₁ := C.wall (ε / c)
  have hgc : Continuous fun x => cutGauge φ x * max (P.height x) c :=
    (Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      (P.continuous_height.max continuous_const)
  have hwin : ∀ y ∈ P.cornerHalf φ c ε e, P.height y = 0 →
      ∃ v : P.rim φ × Ioo (-1 : ℝ) 1, (C.window v).1 = y ∧ |v.2.1| ≤ s₁ := fun y hy h0 => by
    have hys : y ∈ (P.cornerCut φ c ε true).side := hy.1.elim (·.2) fun h => ⟨h.1, h.2.le⟩
    obtain ⟨⟨l, s⟩, hv⟩ :=
      hB.mem_range_window_of_le (x := ⟨y, h0⟩) (hB.gauge_le_of_mem_side hys)
    refine ⟨(l, s), congrArg Subtype.val hv, hB.abs_le_wall hφ (l := l) (s := s) ?_⟩
    rw [hv]
    exact hys
  let S : ℝ × N → N := fun v =>
    if h : P.height v.2 = 0 ∧ ∃ p, (C.window p).1 = v.2 then
      (C.line (h.2.choose.1, (1 - v.1) * h.2.choose.2.1 + v.1 * (ς * s₁))).1 else v.2
  have hSp : ∀ t (p : P.rim φ × Ioo (-1 : ℝ) 1),
      S (t, (C.window p).1) = (C.line (p.1, (1 - t) * p.2.1 + t * (ς * s₁))).1 := fun t p => by
    have h : P.height (C.window p).1 = 0 ∧ ∃ p', (C.window p').1 = (C.window p).1 :=
      ⟨(C.window p).2, p, rfl⟩
    simp only [S]
    rw [dif_pos h, C.isOpenEmbedding_window.injective (Subtype.ext h.2.choose_spec)]
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ s₁ → |(1 - t) * s + t * (ς * s₁)| ≤ s₁ :=
    fun t ht s hs => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, habs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2),
        abs_of_pos hs₁]
      nlinarith [ht.2]
  -- the copy stays
  have hcopy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ P.cornerHalf φ c ε e,
      cutGauge φ y * max (P.height y) c = ε → 0 ≤ ς * (φ y).im → S (t, y) = y :=
    fun t ht y hy hg hs => by
      by_cases h0 : P.height y = 0
      swap
      · exact dif_neg fun h => h0 h.1
      obtain ⟨⟨l, s⟩, rfl, hsle⟩ := hwin y hy h0
      rw [mul_max_height_of_mem_edge hc.le (C.window (l, s)).2, ← eq_div_iff hc.ne'] at hg
      have h1 : |s.1| = s₁ := (C.gauge_window_eq_iff hγ hB.div_le_width hφ l s).1 hg
      rw [C.im_window, mul_left_comm] at hs
      have h2 : ς * s.1 = s₁ := by
        rw [← h1, ← habs s.1, abs_of_nonneg (nonneg_of_mul_nonneg_right hs C.width_pos)]
      have h3 : ς * s₁ = s.1 := by rw [← h2, ← mul_assoc, hςς, one_mul]
      rw [hSp, CutCollar.line, h3, show (1 - t) * s.1 + t * s.1 = s.1 by ring,
        CutCollar.middle_coe (by linarith)]
  refine ⟨S, ?_, fun t ht y hy hyf => ?_⟩
  · set W₀ : Set (ℝ × N) := Icc 0 1 ×ˢ (P.cornerHalf φ c ε e ∩ {y | P.height y = 0})
    set W₁ : Set (ℝ × N) := Icc 0 1 ×ˢ (P.cornerHalf φ c ε e ∩
      {y | cutGauge φ y * max (P.height y) c = ε ∧ 0 ≤ ς * (φ y).im})
    have hWc : IsClosed (P.cornerHalf φ c ε e) := P.isClosed_cornerHalf hφ c ε e
    have h₀ : ContinuousOn S W₀ := by
      let F : ℝ × (P.rim φ × Ioo (-1 : ℝ) 1) → ℝ × N := fun v => (v.1, (C.window v.2).1)
      have hF : IsInducing F := IsInducing.id.prodMap
        (IsInducing.subtypeVal.comp C.isOpenEmbedding_window.isInducing)
      have hsub : W₀ ⊆ range F := fun v hv => by
        obtain ⟨p, hp, -⟩ := hwin v.2 hv.2.1 hv.2.2
        exact ⟨(v.1, p), Prod.ext rfl hp⟩
      rw [← image_preimage_eq_of_subset hsub, hF.continuousOn_image_iff]
      exact (continuous_subtype_val.comp (C.continuous_line.comp (continuous_snd.fst.prodMk
        (((continuous_const.sub continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd.snd)).add
            (continuous_fst.mul continuous_const))))).continuousOn.congr
        fun v _ => hSp v.1 v.2
    have h₁ : ContinuousOn S W₁ :=
      continuous_snd.continuousOn.congr fun v hv => hcopy v.1 hv.1 v.2 hv.2.1 hv.2.2.1 hv.2.2.2
    refine (h₀.union_of_isClosed h₁ (isClosed_Icc.prod (hWc.inter (isClosed_eq P.continuous_height
      continuous_const))) (isClosed_Icc.prod (hWc.inter ((isClosed_eq hgc continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul
          (Complex.continuous_im.comp hφ.contMDiff.continuous))))))).mono fun v hv => ?_
    exact hv.2.2.imp (fun h => ⟨hv.1, hv.2, h.1⟩) fun h => ⟨hv.1, hv.2, h⟩
  by_cases hfix : cutGauge φ y * max (P.height y) c = ε ∧ 0 ≤ ς * (φ y).im
  · rw [hcopy t ht y hy hfix.1 hfix.2, hcopy 0 (by norm_num) y hy hfix.1 hfix.2,
      hcopy 1 (by norm_num) y hy hfix.1 hfix.2]
    exact ⟨⟨hy.1, hyf⟩, rfl, hfix⟩
  -- on the window the sign is kept
  obtain ⟨h0, ha⟩ : P.height y = 0 ∧ 0 ≤ ς * P.sign y := hy.2.resolve_right hfix
  obtain ⟨⟨l, s⟩, rfl, hs⟩ := hwin y hy h0
  have hsign : ∀ r : Ioo (-1 : ℝ) 1, 0 ≤ ς * P.sign (C.window (l, r)).1 := fun r => by
    rcases eq_or_ne (P.sign l.1) 0 with hl | hl
    · rw [(C.sign_window_eq_zero_iff l r).2 hl, mul_zero]
    have hv : |(0 : ℝ)| < C.margin / 2 := by simpa using C.margin_pos
    have h1 := C.le_sign_window_iff hv l r
    have h2 := C.le_sign_window_iff hv l s
    have h3 := (C.sign_window_eq_zero_iff l r).not.2 hl
    have h4 := (C.sign_window_eq_zero_iff l s).not.2 hl
    cases e <;> simp only [ς, cond_false, cond_true, neg_one_mul, one_mul, neg_nonneg] at ha ⊢
    · exact (not_le.1 fun h => h4 (le_antisymm ha (h2.2 (h1.1 h)))).le
    · exact h1.2 (h2.1 ha)
  set r := (1 - t) * s.1 + t * (ς * s₁)
  have hr := hlin t ht s.1 hs
  have hr2 : |r| ≤ 1 / 2 := by linarith
  rw [hSp, hSp, hSp]
  refine ⟨⟨Or.inl ⟨(C.line _).2, (C.line _).2.ge, ?_⟩, fun hf => hyf ?_⟩, ?_, ?_, ?_⟩
  · show cutGauge φ (C.line (l, r)).1 * max (P.height (C.line (l, r)).1) c ≤ ε
    rw [mul_max_height_of_mem_edge hc.le (C.line (l, r)).2, ← le_div_iff₀ hc]
    refine (C.gauge_window_le_iff hγ hB.div_le_width hφ l _).2 ?_
    rwa [CutCollar.middle_eq hr2]
  · obtain ⟨-, hg, hneg⟩ := hB.mem_seam_of_filled hφ hf
    set u := CutCollar.middle r
    have hu : u.1 = r := CutCollar.middle_eq hr2
    change cutGauge φ (C.window (l, u)).1 * max (P.height (C.window (l, u)).1) c = ε at hg
    change P.sign (C.window (l, u)).1 * (φ (C.window (l, u)).1).im < 0 at hneg
    rw [mul_max_height_of_mem_edge hc.le (C.window (l, u)).2, ← eq_div_iff hc.ne'] at hg
    have h1 : |r| = s₁ := hu ▸ (C.gauge_window_eq_iff hγ hB.div_le_width hφ l u).1 hg
    rw [C.im_window, hu] at hneg
    have h2 : ς * r < 0 := by
      by_contra hge
      have h3 : 0 ≤ ς * P.sign (C.window (l, u)).1 * (C.width * (ς * r)) :=
        mul_nonneg (hsign u) (mul_nonneg C.width_pos.le (not_lt.1 hge))
      have h4 : ς * P.sign (C.window (l, u)).1 * (C.width * (ς * r)) =
          ς * ς * (P.sign (C.window (l, u)).1 * (C.width * r)) := by ring
      rw [h4, hςς, one_mul] at h3
      exact hneg.not_ge h3
    have h5 : ς * r = (1 - t) * (ς * s.1) + t * s₁ := by
      simp only [r, mul_add, ← mul_assoc, mul_comm ς (1 - t), mul_comm ς t]
      rw [mul_assoc t ς ς, hςς, mul_one]
    have h6 : -s₁ ≤ ς * s.1 := (abs_le.1 ((habs s.1).trans_le hs)).1
    have h7 : ς * r = -s₁ := by
      rw [← h1, ← habs r, abs_of_neg h2, neg_neg]
    have h8 : t = 0 := by nlinarith [ht.1, ht.2]
    have h9 : (C.line (l, r)).1 = (C.window (l, s)).1 := by
      simp only [r, h8, sub_zero, one_mul, zero_mul, add_zero, CutCollar.line,
        CutCollar.middle_coe (show |s.1| ≤ 1 / 2 by linarith)]
    rw [← h9]
    exact hf
  · simp only [sub_zero, one_mul, zero_mul, add_zero, CutCollar.line,
      CutCollar.middle_coe (show |s.1| ≤ 1 / 2 by linarith)]
  all_goals
    have h1 : (CutCollar.middle ((1 - (1 : ℝ)) * s.1 + 1 * (ς * s₁))).1 = ς * s₁ := by
      rw [show (1 - (1 : ℝ)) * s.1 + 1 * (ς * s₁) = ς * s₁ by ring, CutCollar.middle_eq]
      rw [habs, abs_of_pos hs₁]
      linarith
  · rw [mul_max_height_of_mem_edge hc.le (C.line _).2, ← eq_div_iff hc.ne']
    refine (C.gauge_window_eq_iff hγ hB.div_le_width hφ l _).2 ?_
    rw [h1, habs, abs_of_pos hs₁]
  · simp only [CutCollar.line]
    rw [C.im_window, h1, mul_left_comm, ← mul_assoc ς ς, hςς, one_mul]
    exact (mul_pos C.width_pos hs₁).le

/-- A loop of a half of the edge off the filled sutures that bounds a disc in the collar bounds
one in the edge off them. -/
theorem exists_disc_of_cornerHalf [T2Space N] (hφ : P.IsSheet φ) (e : Bool) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1))
    (hfs : MapsTo f (closedBall 0 1) (P.cornerCut φ c ε true).side)
    (hfe : MapsTo f (sphere 0 1) (((P.cornerCut φ c ε true).edge \
      (P.cornerCut φ c ε true).filled) ∩ P.cornerHalf φ c ε e)) :
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1)
        ((P.cornerCut φ c ε true).edge \ (P.cornerCut φ c ε true).filled) ∧
      EqOn f' f (sphere 0 1) := by
  obtain ⟨D, hD, hDp⟩ := hB.exists_raise hφ
  obtain ⟨R, hR, hRp⟩ := hB.exists_onto_copy hφ e
  obtain ⟨S, hS, hSp⟩ := hB.exists_slide hφ e
  set side := (P.cornerCut φ c ε true).side
  set A := (P.cornerCut φ c ε true).edge \ (P.cornerCut φ c ε true).filled
  have hmem : ∀ θ : Circle, (θ : ℂ) ∈ sphere (0 : ℂ) 1 := fun θ =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ)
  have hI : ∀ t : I, t.1 ∈ Icc (0 : ℝ) 1 := fun t => t.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hh0 : ∀ y ∈ P.edge, y ∈ P.side := fun y hy => (show P.height y = 0 from hy).ge
  have hAside : A ⊆ side := fun y hy => hy.1.elim (·.2) fun h => ⟨h.1, h.2.le⟩
  -- high on the copies there is no filled suture
  have hcopyA : ∀ y, 0 < P.height y → cutGauge φ y * max (P.height y) c = ε → y ∈ A :=
    fun y hy hg => ⟨Or.inr ⟨hy.le, hg⟩, fun hF => hy.ne' (hB.mem_seam_of_filled hφ hF).1⟩
  have hside1 : ∀ y ∈ side, D (1, y) ∈ side ∩ {y | c ≤ P.height y} := fun y hy =>
    ⟨⟨(hDp 1 h1 y hy).1, (hDp 1 h1 y hy).2.2.1.le.trans hy.2⟩, (hDp 1 h1 y hy).2.2.2.2.2.1⟩
  have hRA : ∀ y ∈ side, R (D (1, y)) ∈ A := fun y hy =>
    hcopyA _ (hB.height_pos.trans_le (hRp _ (hside1 y hy)).1) (hRp _ (hside1 y hy)).2.1
  have hfc : Continuous fun θ : Circle => f θ :=
    hf.comp_continuous continuous_subtype_val fun θ => sphere_subset_closedBall (hmem θ)
  have hsl : ∀ (t : I) (θ : Circle), S (t.1, f θ) ∈ A := fun t θ =>
    (hSp t.1 (hI t) _ (hfe (hmem θ)).2 (hfe (hmem θ)).1.2).1
  have hslc : Continuous fun v : I × Circle => S (v.1.1, f v.2) :=
    hS.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hfc.comp continuous_snd)) fun v => ⟨hI v.1, (hfe (hmem v.2)).2⟩
  have hS1 : ∀ θ : Circle, cutGauge φ (S (1, f θ)) * max (P.height (S (1, f θ))) c = ε ∧
      0 ≤ (bif e then 1 else -1) * (φ (S (1, f θ))).im := fun θ =>
    (hSp 1 h1 _ (hfe (hmem θ)).2 (hfe (hmem θ)).1.2).2.2
  have hlift : ∀ (t : I) (θ : Circle), D (t.1, S (1, f θ)) ∈ A := fun t θ => by
    have hy : S (1, f θ) ∈ A := hsl 1 θ
    obtain ⟨h0, -, hg, hz, -⟩ := hDp t.1 (hI t) _ (hAside hy)
    rcases h0.eq_or_lt with h | h
    · rwa [hz h.symm]
    · exact hcopyA _ h (hg.trans (hS1 θ).1)
  have hslside : ∀ (t : I) (θ : Circle), S (t.1, f θ) ∈ side := fun t θ => hAside (hsl t θ)
  have hliftc : Continuous fun v : I × Circle => D (v.1.1, S (1, f v.2)) :=
    hD.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hslc.comp ((continuous_const (y := (1 : I))).prodMk continuous_snd)))
        fun v => ⟨hI v.1, hslside 1 v.2⟩
  have hgoc : Continuous fun v : I × Circle => R (D (1, S (v.1.1, f v.2))) :=
    hR.comp_continuous (hD.comp_continuous (continuous_const.prodMk hslc)
      fun v => ⟨h1, hslside v.1 v.2⟩) fun v => hside1 _ (hslside v.1 v.2)
  -- the three moves
  let γ₀ : C(Circle, A) := ⟨fun θ => ⟨f θ, (hfe (hmem θ)).1⟩, hfc.subtype_mk _⟩
  let γ₁ : C(Circle, A) := ⟨fun θ => ⟨S (1, f θ), hsl 1 θ⟩,
    (hslc.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)).subtype_mk _⟩
  let γ₂ : C(Circle, A) := ⟨fun θ => ⟨D (1, S (1, f θ)), hlift 1 θ⟩,
    (hliftc.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)).subtype_mk _⟩
  let γ₃ : C(Circle, A) := ⟨fun θ => ⟨R (D (1, f θ)), hRA _ (hfs (sphere_subset_closedBall
    (hmem θ)))⟩, (hR.comp_continuous (hD.comp_continuous (continuous_const.prodMk hfc)
      fun θ => ⟨h1, hfs (sphere_subset_closedBall (hmem θ))⟩)
      fun θ => hside1 _ (hfs (sphere_subset_closedBall (hmem θ)))).subtype_mk _⟩
  have hS0 : ∀ θ : Circle, S (0, f θ) = f θ := fun θ =>
    (hSp 0 (by norm_num) _ (hfe (hmem θ)).2 (hfe (hmem θ)).1.2).2.1
  have h01 : γ₀.Homotopic γ₁ := ⟨
    { toFun := fun v => ⟨S (v.1.1, f v.2), hsl v.1 v.2⟩
      continuous_toFun := hslc.subtype_mk _
      map_zero_left := fun θ => Subtype.ext (hS0 θ)
      map_one_left := fun θ => rfl }⟩
  have h12 : γ₁.Homotopic γ₂ := ⟨
    { toFun := fun v => ⟨D (v.1.1, S (1, f v.2)), hlift v.1 v.2⟩
      continuous_toFun := hliftc.subtype_mk _
      map_zero_left := fun θ => Subtype.ext (hDp 1 h1 _ (hslside 1 θ)).2.2.2.2.1
      map_one_left := fun θ => rfl }⟩
  have h32 : γ₃.Homotopic γ₂ := ⟨
    { toFun := fun v => ⟨R (D (1, S (v.1.1, f v.2))), hRA _ (hslside v.1 v.2)⟩
      continuous_toFun := hgoc.subtype_mk _
      map_zero_left := fun θ => Subtype.ext (by
        show R (D (1, S (0, f θ))) = R (D (1, f θ))
        rw [hS0])
      map_one_left := fun θ => Subtype.ext (by
        obtain ⟨-, hφe, hg, -, -⟩ := hDp 1 h1 _ (hslside 1 θ)
        exact (hRp _ (hside1 _ (hslside 1 θ))).2.2 (hg.trans (hS1 θ).1)
          (le_of_le_of_eq (hS1 θ).2
            (congrArg (fun w : ℂ => (bif e then 1 else -1) * w.im) hφe).symm)) }⟩
  obtain ⟨y, hy⟩ : γ₃.Nullhomotopic :=
    Chartwise.nullhomotopic_of_disc (f := fun z => R (D (1, f z)))
      (hR.comp (hD.comp (continuousOn_const.prodMk hf) fun z hz => ⟨h1, hfs hz⟩)
        fun z hz => hside1 _ (hfs hz))
      (fun z hz => hRA _ (hfs hz)) γ₃ fun θ => rfl
  obtain ⟨f', hf', hf'A, hf'e⟩ := Chartwise.exists_disc_of_nullhomotopic γ₀
    ⟨y, ((h01.trans h12).trans h32.symm).trans hy⟩
  exact ⟨f', hf', hf'A, fun z hz => hf'e ⟨z, hz⟩⟩

end CutCollar.Bounds.IsThin

end Canon.Sutured
