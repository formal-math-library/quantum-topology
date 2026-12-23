/-
The cones of the two profiles of a folding, read in the bands of the blown up fat graph.
-/
import Canon.Lemmas.Surface.Collar.ConeMap
import Canon.Lemmas.Surface.FatGraph.Gluing.Band
import Canon.Lemmas.Surface.FatGraph.Gluing.Classes
import Canon.Lemmas.Surface.FatGraph.Gluing.Stem

/-!
# Frames

A frame of a folding has tips for both contours and one level above both tops.  A point above
the profile along a boundary cycle, or above the one round a vertex, goes through its angle and
its level to the band of the cycle or of the vertex.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.Frame`, `exists_frame`.
* `Surface.FatGraph.FatMap.Folding.Frame.cycleVal`, `vertexVal`: the maps to the bands.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Surface

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G}

/-- Tips for the two contours and a level above both tops. -/
structure Frame (R : g.Folding) where
  /-- The tips along the boundary cycles. -/
  alongTips : R.along.Tips
  /-- The tips round the vertices. -/
  crossTips : R.cross.Tips
  /-- The level of the top lines. -/
  level : ℝ
  along_lt : alongTips.top < level
  cross_lt : crossTips.top < level

theorem exists_frame (R : g.Folding) : Nonempty R.Frame := by
  obtain ⟨A⟩ := R.along.exists_tips R.len_pos
  obtain ⟨B⟩ := R.cross.exists_tips R.wid_pos
  exact ⟨⟨A, B, max A.top B.top + 1, (le_max_left _ _).trans_lt (lt_add_one _),
    (le_max_right _ _).trans_lt (lt_add_one _)⟩⟩

/-- The corners at which the slide ends round the vertex: where the long sides are folded. -/
def VertexBase (R : g.Folding) (e : G.Dart) : Prop :=
  R.along.IsPeak e

/-- The corners at which the slide ends along the boundary cycle. -/
def CycleBase (R : g.Folding) (e : G.Dart) : Prop :=
  ¬ R.along.IsPeak e

namespace Frame

variable {R : g.Folding} (F : R.Frame)

theorem isHeight_along (d : G.Dart) :
    Collar.IsHeight (2 * orderOf G.nextPerm) (F.alongTips.profile d) :=
  F.alongTips.isHeight_profile R.len_pos d

theorem isHeight_cross (d : G.Dart) :
    Collar.IsHeight (2 * orderOf G.σ) (F.crossTips.profile d) :=
  F.crossTips.isHeight_profile R.wid_pos d

theorem along_profile_lt (d : G.Dart) (U : ℝ) : F.alongTips.profile d U < F.level :=
  Contour.Tips.profile_lt R.len_pos F.along_lt d U

theorem cross_profile_lt (d : G.Dart) (U : ℝ) : F.crossTips.profile d U < F.level :=
  Contour.Tips.profile_lt R.wid_pos F.cross_lt d U

theorem level_pos (d : G.Dart) : 0 < F.level :=
  (F.isHeight_along d).top_pos (F.along_profile_lt d)

/-- The point of the band of a cycle of a point above the profile along it. -/
def cycleVal (d : G.Dart) (U s : ℝ) : OnePoint G.blowUp.Thickening :=
  Collar.coneRead (G.cycleBand d) (F.alongTips.profile d) F.level U s

/-- The point of the band of a vertex of a point above the profile round it. -/
def vertexVal (d : G.Dart) (U s : ℝ) : OnePoint G.blowUp.Thickening :=
  Collar.coneRead (G.vertexBand d) (F.crossTips.profile d) F.level U s

theorem continuousOn_cycleVal (d : G.Dart) :
    ContinuousOn (fun p : ℝ × ℝ => F.cycleVal d p.1 p.2) (univ ×ˢ Icc 0 F.level) :=
  (F.isHeight_along d).continuousOn_coneRead (F.along_profile_lt d) (continuousOn_cycleBand d)
    fun θ θ' => by rw [(cycleBand_eq_infty_iff le_rfl).2 rfl, (cycleBand_eq_infty_iff le_rfl).2 rfl]

theorem continuousOn_vertexVal (d : G.Dart) :
    ContinuousOn (fun p : ℝ × ℝ => F.vertexVal d p.1 p.2) (univ ×ˢ Icc 0 F.level) :=
  (F.isHeight_cross d).continuousOn_coneRead (F.cross_profile_lt d) (continuousOn_vertexBand d)
    fun θ θ' => by
      by_cases hd : d ∈ G.marked
      · rw [(vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩,
          (vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩]
      · rw [vertexBand_zero_eq hd, vertexBand_zero_eq hd]

theorem cycleVal_zpow (d : G.Dart) (n : ℤ) (U : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F.cycleVal ((G.nextPerm ^ n) d) U s = F.cycleVal d (U + 2 * n) s := by
  unfold cycleVal Collar.coneRead
  rw [show F.alongTips.profile ((G.nextPerm ^ n) d) = fun V => F.alongTips.profile d (V + 2 * n)
    from funext (F.alongTips.profile_zpow d n), cycleBand_zpow]
  rcases hs.eq_or_lt with rfl | hs
  · rw [(cycleBand_eq_infty_iff (zero_div F.level).ge).2 (zero_div _),
      (cycleBand_eq_infty_iff (zero_div F.level).ge).2 (zero_div _)]
  · rw [(F.isHeight_along d).angle_shift (F.along_profile_lt d) _ _ hs, sub_add_cancel]

theorem vertexVal_zpow (d : G.Dart) (n : ℤ) (U : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F.vertexVal ((G.σ ^ n) d) U s = F.vertexVal d (U + 2 * n) s := by
  unfold vertexVal Collar.coneRead
  rw [show F.crossTips.profile ((G.σ ^ n) d) = fun V => F.crossTips.profile d (V + 2 * n)
    from funext (F.crossTips.profile_zpow d n), vertexBand_zpow]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_div]
    by_cases hd : d ∈ G.marked
    · rw [(vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩,
        (vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩]
    · rw [vertexBand_zero_eq hd, vertexBand_zero_eq hd]
  · rw [(F.isHeight_cross d).angle_shift (F.cross_profile_lt d) _ _ hs, sub_add_cancel]

theorem cycleVal_congr {d : G.Dart} {U V s : ℝ}
    (h : Collar.coneX (F.alongTips.profile d) U s = Collar.coneX (F.alongTips.profile d) V s) :
    F.cycleVal d U s = F.cycleVal d V s := by
  simp only [cycleVal, Collar.coneRead, Collar.angle, h]

theorem vertexVal_congr {d : G.Dart} {U V s : ℝ}
    (h : Collar.coneX (F.crossTips.profile d) U s = Collar.coneX (F.crossTips.profile d) V s) :
    F.vertexVal d U s = F.vertexVal d V s := by
  simp only [vertexVal, Collar.coneRead, Collar.angle, h]

theorem cycleVal_top (d : G.Dart) (U : ℝ) :
    F.cycleVal d U F.level = G.cycleBand d U 1 := by
  rw [cycleVal, Collar.coneRead, (F.isHeight_along d).angle_top (F.along_profile_lt d),
    div_self (F.level_pos d).ne']

theorem vertexVal_top (d : G.Dart) (U : ℝ) :
    F.vertexVal d U F.level = G.vertexBand d U 1 := by
  rw [vertexVal, Collar.coneRead, (F.isHeight_cross d).angle_top (F.cross_profile_lt d),
    div_self (F.level_pos d).ne']

/-- The two maps agree on the top line. -/
theorem cycleVal_top_eq (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    F.cycleVal e v F.level = F.vertexVal e v F.level := by
  rw [F.cycleVal_top, F.vertexVal_top, cycleBand_one e hv]

/-- The stem of a corner in the bands. -/
def stemSet (e : G.Dart) : Set (OnePoint G.blowUp.Thickening) :=
  F.cycleVal e 0 '' Icc (F.alongTips.foot e) F.level ∪
    F.vertexVal e 0 '' Icc (F.crossTips.foot e) F.level

open Classical in
/-- The point to which the slide takes the stem of a corner. -/
def stemBase (e : G.Dart) : OnePoint G.blowUp.Thickening :=
  if R.VertexBase e then F.vertexVal e 0 (F.crossTips.foot e)
  else F.cycleVal e 0 (F.alongTips.foot e)

end Frame

theorem not_isPeak_of_vertexBase {R : g.Folding} {e : G.Dart} (h : R.VertexBase e) :
    ¬ R.cross.IsPeak e :=
  fun h' => R.not_peak e ⟨h', h⟩

end Folding

end FatMap

end FatGraph

end Surface

end
