/-
The map of the surface glued from a folding to the bands with the stems collapsed.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Frame
import Canon.Lemmas.Surface.FatGraph.Gluing.Place
import Canon.Lemmas.Topology.ArcCollapse

/-!
# Folding onto the collapsed bands

With tubes round the stems, a point of a line with its share of the way to the top goes to the
band and down the slide.  The rooms of the corners go to the bases, so this is a map on each
quarter of a rectangle.  It agrees on the borders of the quarters and so is a map of the points of
the rectangles which does not see turns.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.Frame.IsStemTubes`: tubes round the stems.
* `Surface.FatGraph.FatMap.Folding.Frame.rectRead`: the map of the points of the rectangles.
-/

noncomputable section

open Set Filter OnePoint
open scoped Topology Classical

namespace Surface

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G} {R : g.Folding}

namespace Frame

variable (F : R.Frame) (tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening)

/-- Tubes which have the stems as their arcs and meet infinity in bases only. -/
structure IsStemTubes : Prop where
  /-- They are tubes. -/
  isTubes : ArcCollapse.IsTubes tube
  /-- The bases. -/
  base_eq : ∀ e, tube e (0, 0) = F.stemBase e
  /-- The arcs. -/
  arc_eq : ∀ e, tube e '' ({0} ×ˢ Icc 0 1) = F.stemSet e
  /-- Infinity is on the bottoms only. -/
  eq_infty : ∀ e, ∀ p ∈ ArcCollapse.box, tube e p = ∞ → p.2 = 0

/-- The point of the band of a point of a line along a cycle with its share. -/
def cycleLift (d : G.Dart) (U l : ℝ) : OnePoint G.blowUp.Thickening :=
  F.cycleVal d U (F.alongTips.profile d U + l * (F.level - F.alongTips.profile d U))

/-- The point of the band of a point of a line round a vertex with its share. -/
def vertexLift (d : G.Dart) (U l : ℝ) : OnePoint G.blowUp.Thickening :=
  F.vertexVal d U (F.crossTips.profile d U + l * (F.level - F.crossTips.profile d U))

/-- The value at a point with the shares `(a, b)` of the quarter of a corner on the side `ε`. -/
def cornerRead (e : G.Dart) (ε a b : ℝ) : OnePoint G.blowUp.Thickening :=
  if b ≤ a then
    Contour.foldRead (fun u l => ArcCollapse.slide tube 1 (F.cycleLift e (ε * u) l))
      (R.along.collapse e) a b
  else
    Contour.foldRead (fun u l => ArcCollapse.slide tube 1 (F.vertexLift e (ε * u) l))
      (R.cross.collapse e) b a

/-- The value on the lower half of a rectangle. -/
def halfRead (p : RectPoint G) : OnePoint G.blowUp.Thickening :=
  if p.2.1 ≤ R.len p.1 / 2 then
    F.cornerRead tube p.1 1 (p.2.1 / (R.len p.1 / 2)) (p.2.2 / (R.wid p.1 / 2))
  else
    F.cornerRead tube (G.nextPerm p.1) (-1) ((R.len p.1 - p.2.1) / (R.len p.1 / 2))
      (p.2.2 / (R.wid p.1 / 2))

/-- The value at a point of the rectangles. -/
def rectRead (p : RectPoint G) : OnePoint G.blowUp.Thickening :=
  if p.2.2 ≤ R.wid p.1 / 2 then F.halfRead tube p else F.halfRead tube (R.turnPt p)

variable {F tube}

theorem lerp_mem {δ H l : ℝ} (hδ : δ ≤ H) (hl : l ∈ Icc (0 : ℝ) 1) :
    δ + l * (H - δ) ∈ Icc δ H :=
  ⟨le_add_of_nonneg_right (mul_nonneg hl.1 (sub_nonneg.2 hδ)), by
    linarith [mul_le_of_le_one_left (sub_nonneg.2 hδ) hl.2]⟩

theorem cycleLift_zpow (d : G.Dart) (n : ℤ) (U : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.cycleLift ((G.nextPerm ^ n) d) U l = F.cycleLift d (U + 2 * n) l := by
  unfold cycleLift
  rw [F.alongTips.profile_zpow d n U, F.cycleVal_zpow d n U]
  exact ((F.isHeight_along d).nonneg _).trans (lerp_mem (F.along_profile_lt _ _).le hl).1

theorem vertexLift_zpow (d : G.Dart) (n : ℤ) (U : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.vertexLift ((G.σ ^ n) d) U l = F.vertexLift d (U + 2 * n) l := by
  unfold vertexLift
  rw [F.crossTips.profile_zpow d n U, F.vertexVal_zpow d n U]
  exact ((F.isHeight_cross d).nonneg _).trans (lerp_mem (F.cross_profile_lt _ _).le hl).1

theorem cycleLift_next (e : G.Dart) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.cycleLift (G.nextPerm e) (-1) l = F.cycleLift e 1 l := by
  have := cycleLift_zpow (F := F) e 1 (-1) hl
  rw [zpow_one] at this
  rw [this]
  norm_num

theorem vertexLift_σ (e : G.Dart) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.vertexLift (G.σ e) (-1) l = F.vertexLift e 1 l := by
  have := vertexLift_zpow (F := F) e 1 (-1) hl
  rw [zpow_one] at this
  rw [this]
  norm_num

theorem lift_top (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    F.cycleLift e v 1 = F.vertexLift e v 1 := by
  simp only [cycleLift, vertexLift, one_mul, add_sub_cancel]
  exact F.cycleVal_top_eq e hv

variable (hT : F.IsStemTubes tube)

include hT

theorem slide_stem {e : G.Dart} {z : OnePoint G.blowUp.Thickening} (hz : z ∈ F.stemSet e) :
    ArcCollapse.slide tube 1 z = F.stemBase e := by
  rw [← hT.arc_eq e] at hz
  obtain ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩ := hz
  obtain rfl : x = 0 := hx
  rw [hT.isTubes.slide_arc e hτ, hT.base_eq]

theorem slide_cycleLift_corner {e : G.Dart} {v l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h : v = 0 ∨ l = 0 ∧ |v| ≤ R.along.collapse e) :
    ArcCollapse.slide tube 1 (F.cycleLift e v l) = F.stemBase e := by
  refine slide_stem hT (.inl ?_)
  rcases h with rfl | ⟨rfl, hv⟩
  · refine ⟨_, ?_, rfl⟩
    rw [F.alongTips.profile_zero]
    exact Icc_subset_Icc_left (F.alongTips.foot_le_top e) (lerp_mem F.along_lt.le hl)
  · obtain ⟨hm, hx⟩ := Contour.Tips.coneX_collapsed R.len_pos F.along_lt hv
    refine ⟨F.alongTips.profile e v, ⟨hm.1, (F.along_profile_lt e v).le⟩, ?_⟩
    rw [cycleLift, zero_mul, add_zero]
    exact F.cycleVal_congr
      ((Contour.Tips.coneX_stem R.len_pos e ⟨hm.1, (F.along_profile_lt e v).le⟩).trans hx.symm)

theorem slide_vertexLift_corner {e : G.Dart} {v l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h : v = 0 ∨ l = 0 ∧ |v| ≤ R.cross.collapse e) :
    ArcCollapse.slide tube 1 (F.vertexLift e v l) = F.stemBase e := by
  refine slide_stem hT (.inr ?_)
  rcases h with rfl | ⟨rfl, hv⟩
  · refine ⟨_, ?_, rfl⟩
    rw [F.crossTips.profile_zero]
    exact Icc_subset_Icc_left (F.crossTips.foot_le_top e) (lerp_mem F.cross_lt.le hl)
  · obtain ⟨hm, hx⟩ := Contour.Tips.coneX_collapsed R.wid_pos F.cross_lt hv
    refine ⟨F.crossTips.profile e v, ⟨hm.1, (F.cross_profile_lt e v).le⟩, ?_⟩
    rw [vertexLift, zero_mul, add_zero]
    exact F.vertexVal_congr
      ((Contour.Tips.coneX_stem R.wid_pos e ⟨hm.1, (F.cross_profile_lt e v).le⟩).trans hx.symm)

theorem cycleRead_const (e : G.Dart) {ε : ℝ} (hε : |ε| = 1) :
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, (u = 0 ∨ l = 0 ∧ u ≤ R.along.collapse e) →
      ArcCollapse.slide tube 1 (F.cycleLift e (ε * u) l) =
        ArcCollapse.slide tube 1 (F.cycleLift e (ε * 0) 0) := by
  intro u hu l hl h
  rw [mul_zero, slide_cycleLift_corner hT ⟨le_rfl, zero_le_one⟩ (.inl rfl),
    slide_cycleLift_corner hT hl (h.imp (fun h => by simp [h])
      fun h => ⟨h.1, by rw [abs_mul, hε, one_mul, abs_of_nonneg hu.1]; exact h.2⟩)]

theorem vertexRead_const (e : G.Dart) {ε : ℝ} (hε : |ε| = 1) :
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, (u = 0 ∨ l = 0 ∧ u ≤ R.cross.collapse e) →
      ArcCollapse.slide tube 1 (F.vertexLift e (ε * u) l) =
        ArcCollapse.slide tube 1 (F.vertexLift e (ε * 0) 0) := by
  intro u hu l hl h
  rw [mul_zero, slide_vertexLift_corner hT ⟨le_rfl, zero_le_one⟩ (.inl rfl),
    slide_vertexLift_corner hT hl (h.imp (fun h => by simp [h])
      fun h => ⟨h.1, by rw [abs_mul, hε, one_mul, abs_of_nonneg hu.1]; exact h.2⟩)]

theorem cornerRead_foldPt (e : G.Dart) {ε u l : ℝ} (hε : |ε| = 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) :
    F.cornerRead tube e ε (Contour.foldPt (R.along.collapse e) u l).1
      (Contour.foldPt (R.along.collapse e) u l).2 =
      ArcCollapse.slide tube 1 (F.cycleLift e (ε * u) l) := by
  rw [cornerRead, if_pos (Contour.foldPt_mem (R.along.collapse_mem e) hu hl).2.1]
  exact Contour.foldRead_foldPt (R.along.collapse_mem e) (cycleRead_const hT e hε) hu hl

theorem cornerRead_swap_foldPt (e : G.Dart) {ε u l : ℝ} (hε : |ε| = 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) :
    F.cornerRead tube e ε (Contour.foldPt (R.cross.collapse e) u l).2
      (Contour.foldPt (R.cross.collapse e) u l).1 =
      ArcCollapse.slide tube 1 (F.vertexLift e (ε * u) l) := by
  obtain ⟨h0, h1, h2⟩ := Contour.foldPt_mem (R.cross.collapse_mem e) hu hl
  rw [cornerRead]
  split_ifs with h
  · -- the common diagonal
    set a := (Contour.foldPt (R.cross.collapse e) u l).1
    have ha : a ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1, h2⟩
    have e1 : (Contour.foldPt (R.cross.collapse e) u l).2 = a := le_antisymm h1 h
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← Contour.foldRead_foldPt (R.cross.collapse_mem e) (vertexRead_const hT e hε) hu hl, e1]
    have v1 := Contour.foldRead_foldPt (R.cross.collapse_mem e) (vertexRead_const hT e hε) ha h11
    have c1 := Contour.foldRead_foldPt (R.along.collapse_mem e) (cycleRead_const hT e hε) ha h11
    rw [Contour.foldPt_diag (R.cross.collapse_mem e) ha.2] at v1
    rw [Contour.foldPt_diag (R.along.collapse_mem e) ha.2] at c1
    dsimp only at v1 c1
    rw [v1, c1, lift_top e]
    exact abs_le.1 (by rw [abs_mul, hε, one_mul, abs_of_nonneg ha.1]; exact ha.2)
  · exact Contour.foldRead_foldPt (R.cross.collapse_mem e) (vertexRead_const hT e hε) hu hl

/-- On the middle line of a rectangle. -/
theorem cornerRead_side (e : G.Dart) {ε a : ℝ} (hε : |ε| = 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    F.cornerRead tube e ε a 1 = ArcCollapse.slide tube 1 (F.vertexLift e ε a) := by
  have := cornerRead_swap_foldPt hT e hε (u := 1) ⟨zero_le_one, le_rfl⟩ ha
  rwa [Contour.foldPt_side (R.cross.collapse_mem e) ha.2, mul_one] at this

/-- On the middle line across a rectangle. -/
theorem cornerRead_across (e : G.Dart) {ε b : ℝ} (hε : |ε| = 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    F.cornerRead tube e ε 1 b = ArcCollapse.slide tube 1 (F.cycleLift e ε b) := by
  have := cornerRead_foldPt hT e hε (u := 1) ⟨zero_le_one, le_rfl⟩ hb
  rwa [Contour.foldPt_side (R.along.collapse_mem e) hb.2, mul_one] at this

theorem rectRead_cornerPt (e : G.Dart) (v : ℝ) {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1)
    (h2 : p.2 ∈ Icc (0 : ℝ) 1) :
    F.rectRead tube (R.cornerPt e v p) =
      F.cornerRead tube e (if 0 ≤ v then 1 else -1) p.1 p.2 := by
  have hy : ∀ d, R.wid d / 2 * p.2 ≤ R.wid d / 2 := fun d =>
    mul_le_of_le_one_right (half_pos (R.wid_pos d)).le h2.2
  unfold cornerPt
  split_ifs with hv
  · rw [rectRead, if_pos (hy e), halfRead,
      if_pos (mul_le_of_le_one_right (half_pos (R.len_pos e)).le h1.2),
      mul_div_cancel_left₀ _ (half_pos (R.len_pos e)).ne',
      mul_div_cancel_left₀ _ (half_pos (R.wid_pos e)).ne']
  · set b := G.backDart e with hb
    have hL := half_pos (R.len_pos b)
    have hn : G.nextPerm b = e := nextPerm_backDart e
    rw [rectRead, if_pos (hy b), halfRead]
    simp only [mul_div_cancel_left₀ _ (half_pos (R.wid_pos b)).ne']
    rcases h1.2.eq_or_lt with e1 | e1
    · rw [e1, mul_one, if_pos (by linarith), sub_half, div_self hL.ne',
        cornerRead_across hT b abs_one h2, cornerRead_across hT e (by simp) h2, ← hn,
        cycleLift_next b h2]
    · rw [if_neg (by linarith [mul_lt_of_lt_one_right hL e1]), hn, sub_sub_cancel,
        mul_div_cancel_left₀ _ hL.ne']

/-- The map does not see turns. -/
theorem rectRead_turn {p : RectPoint G} (hp : R.InRect p) :
    F.rectRead tube (R.turnPt p) = F.rectRead tube p := by
  obtain ⟨d, x, y⟩ := p
  obtain ⟨hx, hy⟩ := hp
  have hW := half_pos (R.wid_pos d)
  have hL := half_pos (R.len_pos d)
  rcases lt_trichotomy y (R.wid d / 2) with hlt | heq | hgt
  · rw [rectRead, rectRead, R.turnPt_turnPt, if_pos hlt.le, if_neg]
    simp only [turnPt, R.isLength_wid.2]
    linarith
  swap
  · rw [rectRead, rectRead, R.turnPt_turnPt, if_neg (not_le.2 hgt), if_pos]
    simp only [turnPt, R.isLength_wid.2]
    linarith
  subst heq
  rw [rectRead, rectRead, if_pos (by simp only [turnPt, R.isLength_wid.2]; linarith), if_pos le_rfl]
  -- both are on the middle line
  have hn : G.nextPerm (G.τ d) = G.σ d := by rw [nextPerm_apply, G.τ_τ]
  have key : ∀ d (x : ℝ), x ∈ Icc 0 (R.len d) → x < R.len d / 2 →
      F.halfRead tube (G.τ d, R.len d - x, R.wid d / 2) =
        F.halfRead tube (d, x, R.wid d / 2) := fun d x hx hlt => by
    have hL := half_pos (R.len_pos d)
    have ha : x / (R.len d / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hL.le, (div_le_one hL).2 hlt.le⟩
    simp only [halfRead, R.isLength_len.2, R.isLength_wid.2]
    rw [if_pos hlt.le, if_neg (by linarith), div_self (half_pos (R.wid_pos d)).ne',
      show G.nextPerm (G.τ d) = G.σ d by rw [nextPerm_apply, G.τ_τ], sub_sub_cancel,
      cornerRead_side hT _ (by simp) ha, cornerRead_side hT _ abs_one ha, vertexLift_σ d ha]
  simp only [turnPt, sub_half]
  rcases lt_trichotomy x (R.len d / 2) with hlt | heq | hgt
  · exact key d x hx hlt
  swap
  · have := key (G.τ d) (R.len d - x) (by rw [R.isLength_len.2]; exact ⟨by linarith [hx.2],
      by linarith [hx.1]⟩) (by rw [R.isLength_len.2]; linarith)
    simp only [G.τ_τ, R.isLength_len.2, R.isLength_wid.2, sub_sub_cancel] at this
    exact this.symm
  subst heq
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  simp only [halfRead, R.isLength_len.2, R.isLength_wid.2, sub_half, le_refl, if_true,
    div_self hW.ne', div_self hL.ne', cornerRead_across hT _ abs_one h1]
  rw [lift_top (G.τ d) hm, ← vertexLift_σ (G.τ d) h1,
    ← lift_top (G.σ (G.τ d)) ⟨le_rfl, by norm_num⟩, ← nextPerm_apply, cycleLift_next d h1]

theorem rectRead_cyclePlace (e : G.Dart) {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) :
    F.rectRead tube (R.cyclePlace e v l) = ArcCollapse.slide tube 1 (F.cycleLift e v l) := by
  obtain ⟨h1, h2⟩ := foldPt_mem_square (R.along.collapse_mem e) hv hl
  rw [cyclePlace, rectRead_cornerPt hT e v h1 h2, cornerRead_foldPt hT e
    (by split_ifs <;> simp) ⟨abs_nonneg v, abs_le.2 hv⟩ hl]
  congr 2
  split_ifs with h0
  · rw [one_mul, abs_of_nonneg h0]
  · rw [neg_one_mul, abs_of_neg (not_le.1 h0), neg_neg]

theorem rectRead_vertexPlace (e : G.Dart) {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) :
    F.rectRead tube (R.vertexPlace e v l) = ArcCollapse.slide tube 1 (F.vertexLift e v l) := by
  obtain ⟨h1, h2⟩ := foldPt_mem_square (R.cross.collapse_mem e) hv hl
  rw [vertexPlace, rectRead_cornerPt hT e v
    (p := (Contour.foldPt (R.cross.collapse e) |v| l).swap) h2 h1]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [cornerRead_swap_foldPt hT e (by split_ifs <;> simp) ⟨abs_nonneg v, abs_le.2 hv⟩ hl]
  congr 2
  split_ifs with h0
  · rw [one_mul, abs_of_nonneg h0]
  · rw [neg_one_mul, abs_of_neg (not_le.1 h0), neg_neg]

end Frame

end Folding

end FatMap

end FatGraph

end Surface

end
