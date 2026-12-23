import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEye
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStage
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# The last stage

The tubes of the last stage are those of the last waypoint near the ends of the fingers, in a
parameter of length `16` that is the time of the legs within `3` of either end.

## Main definitions

* `Canon.CraneYetter.endParam`: the time of a tube;
* `Canon.CraneYetter.endStage`: the stage.

## Main results

* `Canon.CraneYetter.endTube_linear`: a tube is linear in the place across;
* `Canon.CraneYetter.endTube_end`: near either end a tube is a leg chart.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The time -/

/-- The time of a tube: the parameter within `3` of the first end, shifted to reach `endLength`. -/
def endParam (x : ℝ) : ℝ := x + (endLength - 16) * smoothTransition ((x - 3) / 10)

theorem endParam_of_le {x : ℝ} (h : x ≤ 3) : endParam x = x := by
  simp [endParam, smoothTransition.zero_of_nonpos (show (x - 3) / 10 ≤ 0 by linarith)]

/-- The time is the same from either end. -/
theorem endParam_sub (x : ℝ) : endParam (16 - x) = endLength - endParam x := by
  rw [endParam, endParam, show (16 - x - 3) / 10 = 1 - (x - 3) / 10 by ring,
    smoothTransition_one_sub]
  ring

theorem endParam_zero : endParam 0 = 0 := endParam_of_le (by norm_num)

theorem endParam_sixteen : endParam 16 = endLength := by
  simpa [endParam_zero] using endParam_sub 0

theorem contDiff_endParam : ContDiff ℝ ∞ endParam :=
  contDiff_id.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

theorem one_le_deriv_endParam (x : ℝ) : 1 ≤ deriv endParam x := by
  have hd : DifferentiableAt ℝ (fun y => smoothTransition ((y - 3) / 10)) x :=
    ((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable one_ne_zero x
  have hm : Monotone fun y => smoothTransition ((y - 3) / 10) := fun a b hab =>
    smoothTransition.monotone (by linarith)
  have h := (hasDerivAt_id x).add (hd.hasDerivAt.const_mul (endLength - 16))
  rw [show deriv endParam x = _ from h.deriv]
  have : 0 ≤ endLength - 16 := by norm_num [endLength]
  nlinarith [hm.deriv_nonneg (x := x), mul_nonneg this (hm.deriv_nonneg (x := x))]

theorem strictMono_endParam : StrictMono endParam :=
  strictMono_of_deriv_pos fun x => lt_of_lt_of_le one_pos (one_le_deriv_endParam x)

/-! ### The tubes -/

private theorem legChart_linear (m : Fin 4) (t : ℝ) (w : ℂ) :
    legChart m (t, w) = legChart m (t, 0) + w.re • (legChart m (t, 1) - legChart m (t, 0)) +
      w.im • (legChart m (t, Complex.I) - legChart m (t, 0)) := by
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legChart, legFootprint, legRiseAt, legTilt, endLinear, legSection, nodeVector,
      triangleLift, strandFace, Fin.insertNth, Fin.succAboveCases, Fin.castPred, Fin.castLT] <;>
    ring

private theorem fingerLeg_linear (p : Fin 5 × Fin 4) (t : ℝ) (w : ℂ) :
    fingerLeg p (t, w) = fingerLeg p (t, 0) + w.re • (fingerLeg p (t, 1) - fingerLeg p (t, 0)) +
      w.im • (fingerLeg p (t, Complex.I) - fingerLeg p (t, 0)) := by
  have h := fun i => congrArg (fun v : E => v i) (legChart_linear (upSlot p.1 p.2) t w)
  simp at h
  ext i
  fin_cases i <;> cases hk : fingerSign true p.1 <;> simp [fingerLeg, endSide, hk]
  all_goals linarith [h 0, h 1, h 2]

/-- A tube is linear in the place across. -/
theorem endTube_linear (j : Fin 10) (u : ℝ) (w : ℂ) :
    endTube j (u, w) = endTube j (u, 0) + w.re • (endTube j (u, 1) - endTube j (u, 0)) +
      w.im • (endTube j (u, Complex.I) - endTube j (u, 0)) := by
  simp only [endTube]
  split_ifs
  · exact fingerLeg_linear _ _ _
  · exact fingerLeg_linear _ _ _
  · ext i
    simp [ribbonTube]
    ring

/-- Near either end a tube is the chart of a leg. -/
theorem endTube_end (j : Fin 10) (e : Bool) {t : ℝ} (h : t < 3) (w : ℂ) :
    endTube j (if e then endLength - t else t, w) =
      endCentre (arcEnd true j e).1 +
        endSide (arcEnd true j e).1 (legChart (endSlot j e) (t, w)) := by
  cases e
  · rw [endTube, if_pos (by simpa using h)]
    rfl
  · rw [endTube, if_neg (by simp [endLength]; linarith), if_pos (by simpa using h)]
    simp [fingerLeg, endSlot]

/-- The stage at the ends of the fingers. -/
def endStage : BlockStage where
  node := endNode
  tube j p := endTube j (endParam (p 0), tubeAcross p)
  contDiffOn_node k := by
    refine ContDiff.contDiffOn ?_
    have h : ∀ i, ContDiff ℝ ∞ fun p : E => p i := fun i => by fun_prop
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> cases hk : fingerSign true k <;>
      simp [endNode, endSide, endLinear, hk] <;> fun_prop
  contDiffOn_tube j := by
    refine ((contDiff_endTube j).comp ((contDiff_endParam.comp (by fun_prop)).prodMk ?_)).contDiffOn
    have e : tubeAcross = fun p : E => (p 1 : ℂ) + (p 2 : ℂ) * Complex.I := funext fun p => by
      simp [tubeAcross, Complex.ext_iff]
    rw [e]
    have h : ∀ i, ContDiff ℝ ∞ fun p : E => ((p i : ℝ) : ℂ) := fun i =>
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    exact (h 1).add ((h 2).mul contDiff_const)
  tube_eq_node j e := by
    have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    refine h.mono fun p hp => ?_
    have hu : endParam (fromEnd e p 0) = if e then endLength - p 0 else p 0 := by
      cases e
      · simp [fromEnd, endParam_of_le (show p 0 ≤ 3 by linarith)]
      · simp [fromEnd, stageLength, endParam_sub, endParam_of_le (show p 0 ≤ 3 by linarith)]
    have hw : tubeAcross (fromEnd e p) = tubeAcross p := by simp [tubeAcross, fromEnd]
    rw [hu, hw, endTube_end j e (by linarith), legChart_of_le _ hp, endNode, legPoint]

end Canon.CraneYetter

end
