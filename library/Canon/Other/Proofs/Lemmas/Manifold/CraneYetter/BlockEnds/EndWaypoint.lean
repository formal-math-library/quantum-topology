import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndFrames
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndPolygon

/-!
# The last waypoint

The last waypoint has the nodes of the last stage, polygons of the shape of its axes and the frame
of the eye turned by `i`. Its stage is carried to the last stage in three steps: the polygons to
the axes in a time given by knots, this time to that of the last stage, and the frames.

## Main definitions

* `Canon.CraneYetter.endWaypoint`: the last waypoint.

## Main results

* `Canon.CraneYetter.endWaypoint_carried`: **the last step of the isotopy of a block**.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The images of the coordinate vectors at the end of a finger. -/
def endFrame (k : Fin 5) (i : Fin 3) : E := endSide k (endLinear (EuclideanSpace.single i 1))

theorem frameMap_endFrame (k : Fin 5) (x : E) :
    frameMap (endFrame k) x = endSide k (endLinear x) := by
  ext i
  fin_cases i <;> cases h : fingerSign true k <;>
    simp [frameMap, endFrame, endSide, endLinear, h] <;> ring

/-- The last waypoint. -/
def endWaypoint : BlockWaypoint where
  centre := endCentre
  frame := endFrame
  vertex := endVertex
  turn _ _ := Complex.I
  vertex_end j e := by cases e <;> simp [endIndex, endVertex, endKnee]
  vertex_next j e := by
    rw [frameMap_endFrame]
    cases e <;> simp [nextIndex, endVertex, endKnee, endNode, endSlot]
  turn_end _ _ := rfl

theorem endWaypoint_axis_end (j : Fin 10) (e : Bool) {x : ℝ} (hx : x ≤ 3 / 4) :
    roundedPolygon (endVertex j) 16 (if e then 16 - x else x) =
      endNode (arcEnd true j e).1 (x • legDir (endSlot j e)) := by
  have h0 := endWaypoint.vertex_end j e
  have h1 := endWaypoint.vertex_next j e
  simp only [endWaypoint, frameMap_endFrame] at h0 h1
  rw [endNode, endLinear_smul, endSide_smul]
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte, endIndex, nextIndex] at h0 h1 ⊢
    rw [roundedPolygon_first _ hx, h0, h1]
    module
  · simp only [↓reduceIte, endIndex, nextIndex] at h0 h1 ⊢
    rw [roundedPolygon_last _ (by linarith), h0, h1]
    module

/-- The polygons as curves. -/
def endPolygon : EndCore where
  axis j := roundedPolygon (endVertex j) 16
  contDiff_axis _ := contDiff_roundedPolygon _ _
  axis_end j e _ hx := endWaypoint_axis_end j e hx

theorem endWaypoint_stage : endWaypoint.stage = endPolygon.stage := by
  have hn : endWaypoint.nodeMap = endNode := funext fun k => funext fun x => by
    simp [BlockWaypoint.nodeMap, endWaypoint, frameMap_endFrame, endNode]
  have hg : ∀ j x, endWaypoint.turnAt j x = Complex.I := fun j x => by
    simp [BlockWaypoint.turnAt, endWaypoint, roundedPolygon]
  have ht : endWaypoint.tubeMap = endPolygon.tubeMap := funext fun j => by
    simp only [BlockWaypoint.tubeMap, EndCore.tubeMap]
    have hf : ∀ e w, endWaypoint.endField j e w = endCross j e w := fun e w => by
      simp [BlockWaypoint.endField, endWaypoint, frameMap_endFrame, endCross, legCross]
    have ha : endWaypoint.axis j = endPolygon.axis j := rfl
    have hc : ∀ w, endWaypoint.across j w = endPolygon.across j w := fun w => funext fun x => by
      simp only [BlockWaypoint.across, EndCore.across, hf, hg, ha]
    rw [ha, hc, hc]
  simp only [BlockWaypoint.stage, EndCore.stage, hn, ht]

/-- Near the ends any time that starts as the legs do gives a leg. -/
theorem stapleFrom_leg (j : Fin 10) (e : Bool) {x : ℝ} (hx : x ≤ 3 / 4) :
    stapleFrom j e (x / 75 - 29 / 20) =
      endNode (arcEnd true j e).1 (x • legDir (endSlot j e)) := by
  rw [stapleFrom_of_le j e (by linarith), endNode, endLinear_smul, endLinear_legDir, fingerLeg,
    show 75 * (x / 75 - 29 / 20 + 29 / 20) = x by ring, legChart_axis,
    legReach_of_le (by linarith), show legUnshear x = 0 from
      smoothTransition.zero_of_nonpos (by linarith)]
  simp only [endSlot]
  congr 2
  ext i
  fin_cases i <;> simp
  ring

/-- The time of the knots mixed with that of the last stage. -/
def mixTime (v : ℝ) (j : Fin 10) (x : ℝ) : ℝ := (1 - v) * knotTime j x + v * axisTime j x

theorem contDiff_axisTime (j : Fin 10) : ContDiff ℝ ∞ (axisTime j) := by
  unfold axisTime Staple.time
  have h : ContDiff ℝ ∞ fun x => endParam x / 75 - 29 / 20 :=
    (contDiff_endParam.div_const 75).sub contDiff_const
  exact h.add (contDiff_const.mul (smoothTransition.contDiff.comp h))

theorem deriv_axisTime_pos (j : Fin 10) (x : ℝ) : 0 < deriv (axisTime j) x := by
  have h1 : HasDerivAt (fun x => endParam x / 75 - 29 / 20) (deriv endParam x / 75) x :=
    ((contDiff_endParam.differentiable (by simp) x).hasDerivAt.div_const 75).sub_const _
  have hs : DifferentiableAt ℝ smoothTransition (endParam x / 75 - 29 / 20) :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have h : HasDerivAt (axisTime j) (deriv endParam x / 75 + ((layoutStaple j).length - 1) *
      (deriv smoothTransition (endParam x / 75 - 29 / 20) * (deriv endParam x / 75))) x :=
    h1.add ((hs.hasDerivAt.comp x h1).const_mul ((layoutStaple j).length - 1))
  rw [h.deriv]
  have hp : 0 < deriv endParam x / 75 :=
    div_pos (lt_of_lt_of_le one_pos (one_le_deriv_endParam x)) (by norm_num)
  have hm : 0 ≤ deriv smoothTransition (endParam x / 75 - 29 / 20) :=
    smoothTransition.monotone.deriv_nonneg
  have hL := (layoutStaple j).six_le_length
  have : 0 ≤ ((layoutStaple j).length - 1) *
      (deriv smoothTransition (endParam x / 75 - 29 / 20) * (deriv endParam x / 75)) :=
    mul_nonneg (by linarith) (mul_nonneg hm hp.le)
  linarith

theorem mixTime_end (v : ℝ) (j : Fin 10) (e : Bool) {x : ℝ} (hx : x ≤ 3 / 4) :
    mixTime v j (if e then 16 - x else x) =
      if e then (layoutStaple j).length - (x / 75 - 29 / 20) else x / 75 - 29 / 20 := by
  have hk : knotTime j x = x / 75 - 29 / 20 := by
    rw [knotTime, roundedPolygon_first _ hx]
    simp [knot, kneeTime]
    ring
  cases e
  · simp only [mixTime, Bool.false_eq_true, ↓reduceIte, hk, axisTime,
      endParam_of_le (show x ≤ 3 by linarith)]
    rw [(layoutStaple j).time_of_nonpos (by linarith)]
    ring
  · simp only [mixTime, ↓reduceIte, knotTime_sub, hk, axisTime, endParam_sub,
      endParam_of_le (show x ≤ 3 by linarith)]
    rw [(layoutStaple j).time_of_one_le (by simp only [endLength]; linarith)]
    simp only [endLength]
    ring

theorem contDiff_mixTime (v : ℝ) (j : Fin 10) : ContDiff ℝ ∞ (mixTime v j) :=
  (contDiff_const.mul (contDiff_roundedPolygon (knot j) 16)).add
    (contDiff_const.mul (contDiff_axisTime j))

theorem hasDerivAt_mixTime (v : ℝ) (j : Fin 10) (x : ℝ) :
    HasDerivAt (mixTime v j) ((1 - v) * deriv (knotTime j) x + v * deriv (axisTime j) x) x :=
  (((contDiff_roundedPolygon (knot j) 16).differentiable (by simp) x).hasDerivAt.const_mul _).add
    (((contDiff_axisTime j).differentiable (by simp) x).hasDerivAt.const_mul _)

theorem deriv_mixTime_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (j : Fin 10) (x : ℝ) :
    0 < (1 - v) * deriv (knotTime j) x + v * deriv (axisTime j) x :=
  (convex_iff_add_mem.1 (convex_Ioi (0 : ℝ))) (deriv_knotTime_pos j x) (deriv_axisTime_pos j x)
    (by linarith [hv.2]) hv.1 (by ring)

/-- The axes in the mixed time. -/
def mixAxis (v : ℝ) : EndCore where
  axis j x := stapleAxis j (mixTime v j x)
  contDiff_axis j := (contDiff_stapleAxis j).comp (contDiff_mixTime v j)
  axis_end j e x hx := by
    rw [mixTime_end v j e hx, ← stapleFrom_leg j e hx, stapleFrom]

/-- The polygons mixed with the axes in the time of the knots. -/
def mixPolygon (v : ℝ) : EndCore where
  axis j x := (1 - v) • endPolygon.axis j x + v • stapleAxis j (knotTime j x)
  contDiff_axis j := ((contDiff_const (c := 1 - v)).smul (endPolygon.contDiff_axis j)).add
    ((contDiff_const (c := v)).smul
      ((contDiff_stapleAxis j).comp (contDiff_roundedPolygon (knot j) 16)))
  axis_end j e x hx := by
    have h := mixTime_end 0 j e hx
    simp only [mixTime, sub_zero, one_mul, zero_mul, add_zero] at h
    rw [endPolygon.axis_end j e x hx, h, ← stapleFrom_leg j e hx, stapleFrom, ← add_smul]
    simp

theorem contDiff_deriv_stapleAxis (j : Fin 10) : ContDiff ℝ ∞ (deriv (stapleAxis j)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_stapleAxis j)).2

theorem mixPolygon_carried : (mixPolygon 0).stage.Carried (mixPolygon 1).stage := by
  refine EndCore.carried mixPolygon
    (fun v j x => (1 - v) • deriv (endPolygon.axis j) x + v • knotVelocity j x)
    (fun v j x => ?_) (fun j => ?_) (fun j => ?_) (fun v hv j x hx => ?_)
    fun v hv i j x hx y hy he => ?_
  · exact (((endPolygon.contDiff_axis j).differentiable (by simp) x).hasDerivAt.fun_const_smul
      (1 - v)).fun_add ((endShaped_knot.hasDerivAt j x).fun_const_smul v)
  · exact (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).smul
      ((endPolygon.contDiff_axis j).comp contDiff_snd)).add
      (contDiff_fst.smul (((contDiff_stapleAxis j).comp
        (contDiff_roundedPolygon (knot j) 16)).comp contDiff_snd))
  · have hd : ContDiff ℝ ∞ (deriv (endPolygon.axis j)) :=
      (contDiff_infty_iff_deriv.1 (endPolygon.contDiff_axis j)).2
    have hk : ContDiff ℝ ∞ (knotVelocity j) :=
      (contDiff_infty_iff_deriv.1 (contDiff_roundedPolygon (knot j) 16)).2.smul
        ((contDiff_deriv_stapleAxis j).comp (contDiff_roundedPolygon (knot j) 16))
    exact ((contDiff_const.sub contDiff_fst).smul (hd.comp contDiff_snd)).add
      (contDiff_fst.smul (hk.comp contDiff_snd))
  · exact (endShaped_polygon.mix endShaped_knot hv).shadow_regular j hx
  · exact (endShaped_polygon.mix endShaped_knot hv).meet i j hx hy
      (by simpa only [mixPolygon, endPolygon] using he)

theorem mixAxis_carried : (mixAxis 0).stage.Carried (mixAxis 1).stage := by
  refine EndCore.carried mixAxis
    (fun v j x => ((1 - v) * deriv (knotTime j) x + v * deriv (axisTime j) x) •
      deriv (stapleAxis j) (mixTime v j x))
    (fun v j x => ?_) (fun j => ?_) (fun j => ?_) (fun v hv j x hx => ?_)
    fun v hv i j x hx y hy he => ?_
  · exact ((contDiff_stapleAxis j).differentiable (by simp) _).hasDerivAt.scomp x
      (hasDerivAt_mixTime v j x)
  · have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => mixTime q.1 j q.2 :=
      ((contDiff_const.sub contDiff_fst).mul
        ((contDiff_roundedPolygon (knot j) 16).comp contDiff_snd)).add
        (contDiff_fst.mul ((contDiff_axisTime j).comp contDiff_snd))
    exact (contDiff_stapleAxis j).comp hm
  · have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => mixTime q.1 j q.2 :=
      ((contDiff_const.sub contDiff_fst).mul
        ((contDiff_roundedPolygon (knot j) 16).comp contDiff_snd)).add
        (contDiff_fst.mul ((contDiff_axisTime j).comp contDiff_snd))
    have h1 := (contDiff_infty_iff_deriv.1 (contDiff_roundedPolygon (knot j) 16)).2
    have h2 := (contDiff_infty_iff_deriv.1 (contDiff_axisTime j)).2
    exact (((contDiff_const.sub contDiff_fst).mul (h1.comp contDiff_snd)).add
      (contDiff_fst.mul (h2.comp contDiff_snd))).smul ((contDiff_deriv_stapleAxis j).comp hm)
  all_goals
    have h0 : ∀ l, mixTime v l 0 = -29 / 20 := fun l => by
      simpa [neg_div] using mixTime_end v l false (x := 0) (by norm_num)
    have h1 : ∀ l, mixTime v l 16 = (layoutStaple l).length + 29 / 20 := fun l => by
      simpa using mixTime_end v l true (x := 0) (by norm_num)
    have hm : ∀ l, StrictMono (mixTime v l) := fun l => strictMono_of_deriv_pos fun z => by
      rw [(hasDerivAt_mixTime v l z).deriv]; exact deriv_mixTime_pos hv l z
  · have hI : mixTime v j x ∈ Icc (-29 / 20 : ℝ) ((layoutStaple j).length + 29 / 20) :=
      ⟨h0 j ▸ (hm j).monotone hx.1, h1 j ▸ (hm j).monotone hx.2⟩
    have hp := (deriv_mixTime_pos hv j x).ne'
    refine (stapleAxis_shadow_regular j hI).imp (fun h => ?_) fun h => ?_ <;>
      simpa [hp] using h
  · exact stapleAxis_comp_meet (fun l => (hm l).strictMonoOn _) h0 h1 i j hx hy he

/-- Stages of equal curves are equal. -/
theorem EndCore.stage_congr {C D : EndCore} (h : C.axis = D.axis) : C.stage = D.stage := by
  cases C; cases D; cases h; rfl

/-- **The last step of the isotopy of a block**: the last waypoint is carried to the last stage. -/
theorem endWaypoint_carried : endWaypoint.stage.Carried endStage := by
  have e0 : (mixPolygon 0).stage = endWaypoint.stage := by
    rw [endWaypoint_stage]
    exact EndCore.stage_congr (funext fun j => funext fun x => by simp [mixPolygon])
  have e1 : (mixPolygon 1).stage = (mixAxis 0).stage :=
    EndCore.stage_congr (funext fun j => funext fun x => by simp [mixPolygon, mixAxis, mixTime])
  have e2 : (mixAxis 1).stage = endCurve.stage :=
    EndCore.stage_congr (funext fun j => funext fun x => by
      simp [mixAxis, mixTime, endCurve, endTube_axis])
  have h1 := mixPolygon_carried
  have h2 := mixAxis_carried
  rw [e0, e1] at h1
  rw [e2] at h2
  exact (h1.trans h2).trans endCurve_carried

end Canon.CraneYetter

end
