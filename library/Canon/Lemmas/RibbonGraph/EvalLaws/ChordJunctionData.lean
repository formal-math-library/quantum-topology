/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordArc
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordCurve
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionHeight
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionTails

/-!
# The junction of the arc of a chord cut

Let `x` be a cut of a ribbon diagram `D` whose arc is a chord of its square, on a ribbon that is
not an annulus, and `τ` a system of tails of the diagram `x.diagram` with the mark.  The arc of
the cut, run from the bottom base of the square to its top base, with the chart of the tail of
the mark, is the arc of a junction (`RibbonGraphB.ArcJunction`) that matches the two legs of the
mark (`RibbonGraphB.Diagram.Cut.IsChord.exists_arcJunction`).

## Main definitions

* `RibbonGraphB.Diagram.Cut.arcParam`: the parameter of the ribbon of the cut at a parameter of
  the arc run from the bottom base of the square to its top base: the arc itself, or the arc
  reflected in `[lo, hi]`.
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

/-- The parameter of the ribbon of the cut at the parameter `v` of the arc run from the bottom
base of the square to its top base: the arc itself, or the arc reflected in `[lo, hi]`. -/
def arcParam (v : ℝ) : ℝ :=
  if x.up then v else x.lo + x.hi - v

/-- At the parameter `x.lo` the arc run from the bottom base is at the end of the arc on the bottom
base of the square. -/
theorem arcParam_lo : x.arcParam x.lo = x.botEnd := by
  unfold arcParam botEnd
  split_ifs
  · rfl
  · ring

/-- At the parameter `x.hi` the arc run from the bottom base is at the end of the arc on the top
base of the square. -/
theorem arcParam_hi : x.arcParam x.hi = x.topEnd := by
  unfold arcParam topEnd
  split_ifs
  · rfl
  · ring

/-- The change of parameter `x.arcParam` maps the closed interval from `x.lo` to `x.hi` to itself.
-/
theorem arcParam_mem_Icc {v : ℝ} (hv : v ∈ Icc x.lo x.hi) : x.arcParam v ∈ Icc x.lo x.hi := by
  unfold arcParam
  split_ifs
  · exact hv
  · exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

/-- The change of parameter `x.arcParam` maps the open interval from `x.lo` to `x.hi` to itself. -/
theorem arcParam_mem_Ioo {v : ℝ} (hv : v ∈ Ioo x.lo x.hi) : x.arcParam v ∈ Ioo x.lo x.hi := by
  unfold arcParam
  split_ifs
  · exact hv
  · exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

/-- The arc run from the bottom base has the velocity of the arc, up to the sign of the
direction of the cut. -/
theorem hasDerivAt_arcParam (v : ℝ) : HasDerivAt x.arcParam (outward x.up) v := by
  unfold arcParam
  cases x.up
  · simp only [Bool.false_eq_true, if_false, outward]
    simpa using (hasDerivAt_id v).const_sub (x.lo + x.hi)
  · simp only [if_true, outward]
    exact hasDerivAt_id v

/-- The change of parameter `x.arcParam` is smooth. -/
theorem contDiff_arcParam : ContDiff ℝ ∞ x.arcParam := by
  unfold arcParam
  cases x.up
  · simp only [Bool.false_eq_true, if_false]
    exact contDiff_const.sub contDiff_id
  · simp only [if_true]
    exact contDiff_id

/-- The arc run from the bottom base, in the time of the leg at the bottom base of the mark. -/
theorem arcParam_lo_add (t : ℝ) :
    x.arcParam (x.lo + t * x.botRate) = x.botEnd + outward x.up * x.botRate * t := by
  unfold arcParam botEnd
  cases x.up
  · simp only [Bool.false_eq_true, if_false, outward]
    ring
  · simp only [if_true, outward]
    ring

/-- The arc run from the bottom base, in the time of the leg at the top base of the mark. -/
theorem arcParam_hi_sub (t : ℝ) :
    x.arcParam (x.hi - t * x.topRate) = x.topEnd - outward x.up * x.topRate * t := by
  unfold arcParam topEnd
  cases x.up
  · simp only [Bool.false_eq_true, if_false, outward]
    ring
  · simp only [if_true, outward]
    ring

/-- **The junction of the arc of a chord cut.**  Let the arc of the cut `x` be a chord of its
square, on a ribbon that is not an annulus, and let `τ` be a system of tails of the diagram
with the mark.  There is a junction whose chart is the chart of the tail of the mark, whose arc
is the arc of the cut run from the bottom base to the top base, with its framing, between the
parameters `lo` and `hi`, whose legs have the lengths of the two pieces of the ribbon of the
cut, and which matches the two legs of the mark. -/
theorem IsChord.exists_arcJunction (hx : x.IsChord) (hr : D.graph.annular x.r = false)
    (τ : x.diagram.TailSystem) :
    ∃ J : ArcJunction, J.IsJunctionOf τ x.legBot x.legTop ∧ J.K = (τ x.coupon).chart ∧
      J.x₀ = x.xbot ∧ J.x₁ = x.xtop ∧ J.lo = x.lo ∧ J.hi = x.hi ∧ J.botLen = x.botRate ∧
      J.topLen = x.topRate ∧ (J.γ = fun v => D.strand x.r (x.arcParam v)) ∧
      J.ν = fun v => D.framing x.r (x.arcParam v) := by
  obtain ⟨u, hu, hlo, hhi, harc⟩ := hx.exists_chordParam
  have hlh := x.lo_lt_hi
  have hloI : x.lo ∈ Icc x.lo x.hi := left_mem_Icc.2 hlh.le
  have hhiI : x.hi ∈ Icc x.lo x.hi := right_mem_Icc.2 hlh.le
  have harc' : ∀ t ∈ Icc x.lo x.hi, D.strand x.r t = x.square (chord x.xbot x.xtop (u t)) :=
    fun t ht => (harc t ht).2.1
  -- the height along the arc run from the bottom base
  have hQd : ∀ v, HasDerivAt (fun v => u (x.arcParam v))
      (deriv u (x.arcParam v) * outward x.up) v := fun v =>
    (hu.differentiable (by simp) _).hasDerivAt.comp v (x.hasDerivAt_arcParam v)
  have hQpos : ∀ v ∈ Icc x.lo x.hi, 0 < deriv (fun v => u (x.arcParam v)) v := by
    intro v hv
    rw [(hQd v).deriv, mul_comm]
    exact (harc _ (x.arcParam_mem_Icc hv)).2.2
  obtain ⟨H, room, hH, hHpos, hroom, hroom2, hHb, hHt, hHbl, hHtl⟩ :=
    exists_junctionHeight hlh (hQpos _ hloI) (hQpos _ hhiI)
  -- the chart of the tail is the square on the unit square
  have hK : ∀ q ∈ unitSquare, (τ x.coupon).chart q = x.square q := fun q hq => by
    rw [(τ x.coupon).chart_eq_plaque hq, x.plaque_coupon]
  have hKd : ∀ q ∈ unitSquare, fderiv ℝ (τ x.coupon).chart q = fderiv ℝ x.square q :=
    fun q hq => by rw [(τ x.coupon).fderiv_chart_of_mem hq, x.plaque_coupon]
  have hmem : ∀ v ∈ Icc x.lo x.hi, chord x.xbot x.xtop (u (x.arcParam v)) ∈ unitSquare :=
    fun v hv => chord_mem_unitSquare x.xbot_mem x.xtop_mem (harc _ (x.arcParam_mem_Icc hv)).1
  let J : ArcJunction :=
    { K := (τ x.coupon).chart
      x₀ := x.xbot
      x₁ := x.xtop
      γ := fun v => D.strand x.r (x.arcParam v)
      ν := fun v => D.framing x.r (x.arcParam v)
      Q := fun v => u (x.arcParam v)
      H := H
      lo := x.lo
      hi := x.hi
      botLen := x.botRate
      topLen := x.topRate
      room := room
      contDiff_K := (τ x.coupon).chart_contDiff
      injOn_K := fun q hq q' hq' h => x.square_injOn hq hq' (by rw [← hK q hq, ← hK q' hq', h])
      immersion := fun q hq => (τ x.coupon).chart_immersion q (Or.inl hq)
      mem_openCube := fun q hq => by
        rw [hK q hq]
        exact x.square_mem_openCube q hq
      x₀_mem := x.xbot_mem
      x₁_mem := x.xtop_mem
      contDiff_γ := (D.strand_contDiff x.r).comp x.contDiff_arcParam
      contDiff_ν := (D.framing_contDiff x.r).comp x.contDiff_arcParam
      contDiff_Q := hu.comp x.contDiff_arcParam
      contDiff_H := hH
      lo_lt_hi := hlh
      Q_lo := by
        show u (x.arcParam x.lo) = 0
        rw [x.arcParam_lo]
        exact x.chordHeight_botEnd hlo hhi
      Q_hi := by
        show u (x.arcParam x.hi) = 1
        rw [x.arcParam_hi]
        exact x.chordHeight_topEnd hlo hhi
      deriv_Q_pos := hQpos
      arc := fun v hv => by
        show D.strand x.r (x.arcParam v) = _
        rw [hK _ (hmem v hv)]
        exact harc' _ (x.arcParam_mem_Icc hv)
      front := fun v hv => by
        show 0 < det3 (fderiv ℝ (τ x.coupon).chart (chord x.xbot x.xtop (u (x.arcParam v))) (1, 0))
          (fderiv ℝ (τ x.coupon).chart (chord x.xbot x.xtop (u (x.arcParam v))) (0, 1))
          (D.framing x.r (x.arcParam v))
        rw [hKd _ (hmem v hv)]
        exact hx.front _ (x.arcParam_mem_Icc hv) _ (hmem v hv)
          (harc' _ (x.arcParam_mem_Icc hv)).symm
      botLen_pos := x.botRate_pos
      topLen_pos := x.topRate_pos
      deriv_H_pos := hHpos
      room_pos := hroom
      H_bot := hHb
      H_top := hHt
      H_bot_le := hHbl
      H_top_le := hHtl
      room_le := hroom2 }
  refine ⟨J, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, x.legX_legBot hr, x.legX_legTop hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t
    show _ = D.strand x.r (x.arcParam (x.lo + t * x.botRate))
    rw [x.legPath_legBot hr, x.arcParam_lo_add]
  · funext t
    show _ = D.strand x.r (x.arcParam (x.hi - t * x.topRate))
    rw [x.legPath_legTop hr, x.arcParam_hi_sub]
  · funext t
    show _ = D.framing x.r (x.arcParam (x.lo + t * x.botRate))
    rw [x.legFramePath_legBot hr, x.arcParam_lo_add]
  · funext t
    show _ = D.framing x.r (x.arcParam (x.hi - t * x.topRate))
    rw [x.legFramePath_legTop hr, x.arcParam_hi_sub]
  · show _ = x.botRate * deriv (fun v => u (x.arcParam v)) x.lo
    rw [x.legSpeed_legBot hr τ hu harc' hlo hhi, (hQd x.lo).deriv, x.arcParam_lo,
      mul_comm (deriv u _)]
  · show _ = x.topRate * deriv (fun v => u (x.arcParam v)) x.hi
    rw [x.legSpeed_legTop hr τ hu harc' hlo hhi, (hQd x.hi).deriv, x.arcParam_hi,
      mul_comm (deriv u _)]

end Cut

end Diagram

end RibbonGraphB

end
