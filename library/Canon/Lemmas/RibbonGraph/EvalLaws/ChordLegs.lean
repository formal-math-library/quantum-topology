/-
The legs of the mark of a cut: the times of the two legs along the arc of the cut.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Bridge
import Canon.Lemmas.RibbonGraph.EvalLaws.CutReparam
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark
import Canon.Lemmas.RibbonGraph.EvalLaws.ReparamCurve

/-!
# The legs of the mark of a cut

Let `x` be a cut of a ribbon diagram `D` on a ribbon that is not an annulus, and `x.diagram` the
diagram with the mark inserted at the cut. The two legs of the mark are the ends of the two
pieces of the ribbon of the cut; in the time after they have reached the mark, the ribbons of
the two legs run along the arc of the cut, from its two ends.

* `RibbonGraphB.Diagram.Cut.botEnd`, `topEnd`, `botRate`, `topRate`, `botTime`, `topTime`: the
  parameters of the two ends of the arc, and the times of the two legs at a parameter of the
  ribbon of the cut.
* `RibbonGraphB.Diagram.Cut.legPath_legBot`, `legPath_legTop`: the ribbons of the two legs of
  the mark through the ribbon of the cut.
* `RibbonGraphB.Diagram.Cut.legBase_legBot`, `legBase_legTop`: the points of the two legs on the
  bases of the square.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The two ends of the arc -/

/-- The parameter of the ribbon of the cut at which the arc meets the bottom base of the
square. -/
def botEnd : ℝ := if x.up then x.lo else x.hi

/-- The parameter of the ribbon of the cut at which the arc meets the top base of the square. -/
def topEnd : ℝ := if x.up then x.hi else x.lo

/-- The length, in the parameter of the ribbon of the cut, of the piece attached to the bottom
base of the square. -/
def botRate : ℝ := if x.up then x.lo - x.base else x.apex - x.hi

/-- The length, in the parameter of the ribbon of the cut, of the piece attached to the top
base of the square. -/
def topRate : ℝ := if x.up then x.apex - x.hi else x.lo - x.base

/-- The time of the leg at the bottom base of the mark at the parameter `θ` of the ribbon of
the cut. -/
def botTime (θ : ℝ) : ℝ := outward x.up * (θ - x.botEnd) / x.botRate

/-- The time of the leg at the top base of the mark at the parameter `θ` of the ribbon of the
cut. -/
def topTime (θ : ℝ) : ℝ := outward x.up * (x.topEnd - θ) / x.topRate

/-- The rate `x.botRate` is positive. -/
theorem botRate_pos : 0 < x.botRate := by
  unfold botRate
  split_ifs
  · linarith [x.base_lt_lo]
  · linarith [x.hi_lt_apex]

/-- The rate `x.topRate` is positive. -/
theorem topRate_pos : 0 < x.topRate := by
  unfold topRate
  split_ifs
  · linarith [x.hi_lt_apex]
  · linarith [x.base_lt_lo]

/-- The bottom end lies in the interval `Icc x.lo x.hi`. -/
theorem botEnd_mem : x.botEnd ∈ Icc x.lo x.hi := by
  unfold botEnd
  split_ifs
  · exact left_mem_Icc.2 x.lo_lt_hi.le
  · exact right_mem_Icc.2 x.lo_lt_hi.le

/-- The top end lies in the interval `Icc x.lo x.hi`. -/
theorem topEnd_mem : x.topEnd ∈ Icc x.lo x.hi := by
  unfold topEnd
  split_ifs
  · exact right_mem_Icc.2 x.lo_lt_hi.le
  · exact left_mem_Icc.2 x.lo_lt_hi.le

/-- The function `x.topTime` is smooth. -/
theorem contDiff_topTime : ContDiff ℝ ∞ x.topTime :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _

/-! ### The ribbons of the two legs of the mark -/

/-- The ribbon of a base of a piece, in the time after the base. -/
theorem strand_endMap_add {p : Piece D} (hp : D.graph.annular (x.rib p) = false) (e : Bool)
    (t : ℝ) :
    x.diagram.strand (x.assembly.endMap (p, e)).1
        (level (x.assembly.endMap (p, e)).2 + outward (x.assembly.endMap (p, e)).2 * t) =
      x.curve p (level e + outward e * t) := by
  rw [x.endMap_of_not_annular hp e]
  show x.diagram.strand (x.ribbon p) _ = _
  rw [x.strand_ribbon hp, flipParam_level_add]

/-- The framing of a base of a piece, in the time after the base. -/
theorem framing_endMap_add {p : Piece D} (hp : D.graph.annular (x.rib p) = false) (e : Bool)
    (t : ℝ) :
    x.diagram.framing (x.assembly.endMap (p, e)).1
        (level (x.assembly.endMap (p, e)).2 + outward (x.assembly.endMap (p, e)).2 * t) =
      x.frame p (level e + outward e * t) := by
  rw [x.endMap_of_not_annular hp e]
  show x.diagram.framing (x.ribbon p) _ = _
  rw [x.framing_ribbon hp, flipParam_level_add]

/-- At the time `t` from its base, the piece attached to the bottom base of the new coupon is at the
parameter `x.botEnd + outward x.up * x.botRate * t` of the ribbon. -/
theorem param_zbot (t : ℝ) :
    x.param x.zbot.1 (level x.zbot.2 + outward x.zbot.2 * t) =
      x.botEnd + outward x.up * x.botRate * t := by
  unfold zbot botEnd botRate
  cases hu : x.up
  · simp only [Bool.false_eq_true, if_false, param_aft, level, outward]
    ring
  · simp only [if_true, param_fore, level, outward]
    ring

/-- At the time `t` from its base, the piece attached to the top base of the new coupon is at the
parameter `x.topEnd - outward x.up * x.topRate * t` of the ribbon. -/
theorem param_ztop (t : ℝ) :
    x.param x.ztop.1 (level x.ztop.2 + outward x.ztop.2 * t) =
      x.topEnd - outward x.up * x.topRate * t := by
  unfold ztop topEnd topRate
  cases hu : x.up
  · simp only [Bool.false_eq_true, if_false, param_fore, level, outward, if_true]
    ring
  · simp only [if_true, param_aft, level, outward, Bool.false_eq_true, if_false]
    ring

/-- The piece attached to the bottom base of the new coupon is a part of the ribbon of the cut. -/
theorem rib_zbot : x.rib x.zbot.1 = x.r := by
  unfold zbot
  split_ifs <;> rfl

/-- The piece attached to the top base of the new coupon is a part of the ribbon of the cut. -/
theorem rib_ztop : x.rib x.ztop.1 = x.r := by
  unfold ztop
  split_ifs <;> rfl

/-- **The ribbon of the leg at the bottom base of the mark**, in the time after it has reached
the mark, is the ribbon of the cut, run along the arc from its bottom end. -/
theorem legPath_legBot (hr : D.graph.annular x.r = false) (t : ℝ) :
    x.diagram.legPath x.legBot t = D.strand x.r (x.botEnd + outward x.up * x.botRate * t) := by
  unfold legPath
  rw [x.legEnd_legBot, show x.zbot = (x.zbot.1, x.zbot.2) from rfl,
    x.strand_endMap_add (by rw [rib_zbot]; exact hr), curve, param_zbot, rib_zbot]

/-- The framing of the ribbon of the leg at the bottom base of the mark. -/
theorem legFramePath_legBot (hr : D.graph.annular x.r = false) (t : ℝ) :
    x.diagram.legFramePath x.legBot t =
      D.framing x.r (x.botEnd + outward x.up * x.botRate * t) := by
  unfold legFramePath
  rw [x.legEnd_legBot, show x.zbot = (x.zbot.1, x.zbot.2) from rfl,
    x.framing_endMap_add (by rw [rib_zbot]; exact hr), frame, param_zbot, rib_zbot]

/-- **The ribbon of the leg at the top base of the mark**, in the time after it has reached the
mark, is the ribbon of the cut, run along the arc from its top end. -/
theorem legPath_legTop (hr : D.graph.annular x.r = false) (t : ℝ) :
    x.diagram.legPath x.legTop t = D.strand x.r (x.topEnd - outward x.up * x.topRate * t) := by
  unfold legPath
  rw [x.legEnd_legTop, show x.ztop = (x.ztop.1, x.ztop.2) from rfl,
    x.strand_endMap_add (by rw [rib_ztop]; exact hr), curve, param_ztop, rib_ztop]

/-- The framing of the ribbon of the leg at the top base of the mark. -/
theorem legFramePath_legTop (hr : D.graph.annular x.r = false) (t : ℝ) :
    x.diagram.legFramePath x.legTop t =
      D.framing x.r (x.topEnd - outward x.up * x.topRate * t) := by
  unfold legFramePath
  rw [x.legEnd_legTop, show x.ztop = (x.ztop.1, x.ztop.2) from rfl,
    x.framing_endMap_add (by rw [rib_ztop]; exact hr), frame, param_ztop, rib_ztop]

/-- The arc meets the bottom base of the square at the point `(x.xbot, 0)`. -/
theorem square_xbot : x.square (x.xbot, 0) = D.strand x.r x.botEnd := by
  unfold xbot botEnd
  cases hu : x.up
  · simpa [level, hu] using x.square_exit
  · simpa [level, hu] using x.square_entry

/-- The arc meets the top base of the square at the point `(x.xtop, 1)`. -/
theorem square_xtop : x.square (x.xtop, 1) = D.strand x.r x.topEnd := by
  unfold xtop topEnd
  cases hu : x.up
  · simpa [level, hu] using x.square_entry
  · simpa [level, hu] using x.square_exit

/-- The leg at the bottom base of the mark is attached at the point `(x.xbot, 0)`. -/
theorem legBase_legBot (hr : D.graph.annular x.r = false) :
    x.diagram.legBase x.legBot = (x.xbot, 0) := by
  have h1 := x.diagram.strand_legEnd x.legBot
  have h2 := x.legPath_legBot hr 0
  rw [x.diagram.legPath_zero, mul_zero, add_zero, ← x.square_xbot] at h2
  rw [h2, show x.legBot.coupon = x.coupon from rfl, plaque_coupon] at h1
  have hm := x.diagram.legBase_mem_unitSquare x.legBot
  exact (x.square_injOn ⟨⟨x.xbot_mem.1.le, x.xbot_mem.2.le⟩, by simp⟩ hm h1).symm

/-- The leg at the top base of the mark is attached at the point `(x.xtop, 1)`. -/
theorem legBase_legTop (hr : D.graph.annular x.r = false) :
    x.diagram.legBase x.legTop = (x.xtop, 1) := by
  have h1 := x.diagram.strand_legEnd x.legTop
  have h2 := x.legPath_legTop hr 0
  rw [x.diagram.legPath_zero, mul_zero, sub_zero, ← x.square_xtop] at h2
  rw [h2, show x.legTop.coupon = x.coupon from rfl, plaque_coupon] at h1
  have hm := x.diagram.legBase_mem_unitSquare x.legTop
  exact (x.square_injOn ⟨⟨x.xtop_mem.1.le, x.xtop_mem.2.le⟩, by simp⟩ hm h1).symm

/-- For a cut of a ribbon that is not an annulus, the leg of the mark at its bottom base is attached
at the position `x.xbot` of that base. -/
theorem legX_legBot (hr : D.graph.annular x.r = false) : x.diagram.legX x.legBot = x.xbot :=
  congrArg Prod.fst (x.legBase_legBot hr)

/-- For a cut of a ribbon that is not an annulus, the leg of the mark at its top base is attached at
the position `x.xtop` of that base. -/
theorem legX_legTop (hr : D.graph.annular x.r = false) : x.diagram.legX x.legTop = x.xtop :=
  congrArg Prod.fst (x.legBase_legTop hr)

end Cut

end Diagram

end RibbonGraphB

end
