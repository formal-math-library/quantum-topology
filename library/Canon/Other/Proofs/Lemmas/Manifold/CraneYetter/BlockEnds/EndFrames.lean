import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndAxis

/-!
# The frames of the last stage

With the axes fixed, the frames of the eye are carried to the cross sections of the last stage.

## Main definitions

* `Canon.CraneYetter.endCurve`: the axes of the last stage as curves.

## Main results

* `Canon.CraneYetter.stapleAxis_meet`, `stapleAxis_shadow_regular`: the axes;
* `Canon.CraneYetter.endCurve_carried`: **the frames**.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### What the shape gives in the time of the staples -/

private theorem exists_knotTime (j : Fin 10) {T : ℝ}
    (hT : T ∈ Icc (-29 / 20 : ℝ) ((layoutStaple j).length + 29 / 20)) :
    ∃ x ∈ Icc (0 : ℝ) 16, knotTime j x = T := by
  have h1 : knotTime j 16 = (layoutStaple j).length + 29 / 20 := by
    have := knotTime_sub j 0
    rw [sub_zero, knotTime_zero] at this
    linarith
  have h := intermediate_value_Icc (show (0 : ℝ) ≤ 16 by norm_num)
    (f := knotTime j) (contDiff_roundedPolygon _ _).continuous.continuousOn
  rw [knotTime_zero, h1] at h
  obtain ⟨x, hx, he⟩ := h hT
  exact ⟨x, hx, he⟩

/-- The axes have regular shadows. -/
theorem stapleAxis_shadow_regular (j : Fin 10) {T : ℝ}
    (hT : T ∈ Icc (-29 / 20 : ℝ) ((layoutStaple j).length + 29 / 20)) :
    deriv (stapleAxis j) T 0 ≠ 0 ∨ deriv (stapleAxis j) T 1 ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_knotTime j hT
  have := endShaped_knot.shadow_regular j hx
  simp only [knotVelocity, PiLp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at this
  exact this.imp And.right And.right

/-- The axes meet only at common nodes. -/
theorem stapleAxis_meet {i j : Fin 10} {T T' : ℝ}
    (hT : T ∈ Icc (-29 / 20 : ℝ) ((layoutStaple i).length + 29 / 20))
    (hT' : T' ∈ Icc (-29 / 20 : ℝ) ((layoutStaple j).length + 29 / 20))
    (he : stapleAxis i T = stapleAxis j T') :
    i = j ∧ T = T' ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      T = (if e then (layoutStaple i).length + 29 / 20 else -29 / 20) ∧
      T' = (if e' then (layoutStaple j).length + 29 / 20 else -29 / 20) := by
  obtain ⟨x, hx, rfl⟩ := exists_knotTime i hT
  obtain ⟨y, hy, rfl⟩ := exists_knotTime j hT'
  rcases endShaped_knot.meet i j hx hy he with ⟨rfl, rfl⟩ | ⟨e, e', hk, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · have key : ∀ l (d : Bool), knotTime l (endIndex d : ℝ) =
        if d then (layoutStaple l).length + 29 / 20 else -29 / 20 := fun l d => by
      cases d
      · simpa [endIndex] using knotTime_zero l
      · have := knotTime_sub l 0
        rw [sub_zero, knotTime_zero] at this
        simp [endIndex]
        linarith
    exact .inr ⟨e, e', hk, key i e, key j e'⟩

/-- Axes in times that run once from node to node meet only at nodes. -/
theorem stapleAxis_comp_meet {ψ : Fin 10 → ℝ → ℝ}
    (hm : ∀ j, StrictMonoOn (ψ j) (Icc 0 16)) (h0 : ∀ j, ψ j 0 = -29 / 20)
    (h1 : ∀ j, ψ j 16 = (layoutStaple j).length + 29 / 20) (i j : Fin 10) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) (hy : y ∈ Icc (0 : ℝ) 16)
    (he : stapleAxis i (ψ i x) = stapleAxis j (ψ j y)) :
    i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      x = endIndex e ∧ y = endIndex e' := by
  have hI : ∀ l, ∀ z ∈ Icc (0 : ℝ) 16,
      ψ l z ∈ Icc (-29 / 20 : ℝ) ((layoutStaple l).length + 29 / 20) := fun l z hz =>
    ⟨h0 l ▸ (hm l).monotoneOn (left_mem_Icc.2 (by norm_num)) hz hz.1,
      h1 l ▸ (hm l).monotoneOn hz (right_mem_Icc.2 (by norm_num)) hz.2⟩
  rcases stapleAxis_meet (hI i x hx) (hI j y hy) he with ⟨rfl, h⟩ | ⟨e, e', hk, ha, hb⟩
  · exact .inl ⟨rfl, (hm i).injOn hx hy h⟩
  · have key : ∀ l (d : Bool), ∀ z ∈ Icc (0 : ℝ) 16,
        ψ l z = (if d then (layoutStaple l).length + 29 / 20 else -29 / 20) →
        z = endIndex d := fun l d z hz h => by
      cases d
      · simpa [endIndex] using (hm l).injOn hz (left_mem_Icc.2 (by norm_num)) (h.trans (h0 l).symm)
      · simpa [endIndex] using (hm l).injOn hz (right_mem_Icc.2 (by norm_num)) (h.trans (h1 l).symm)
    exact .inr ⟨e, e', hk, key i e x hx ha, key j e' y hy hb⟩

theorem axisTime_zero (j : Fin 10) : axisTime j 0 = -29 / 20 := by
  rw [axisTime, endParam_zero, (layoutStaple j).time_of_nonpos (by norm_num)]
  norm_num

theorem axisTime_sixteen (j : Fin 10) :
    axisTime j 16 = (layoutStaple j).length + 29 / 20 := by
  rw [axisTime, endParam_sixteen, (layoutStaple j).time_of_one_le (by norm_num [endLength])]
  simp only [endLength]
  ring

theorem strictMono_axisTime (j : Fin 10) : StrictMono (axisTime j) := fun a b h =>
  (layoutStaple j).strictMono_time (by linarith [strictMono_endParam h])

/-! ### The stage of the axes -/

/-- The axes of the last stage. -/
def endCurve : EndCore where
  axis j x := endTube j (endParam x, 0)
  contDiff_axis j := (contDiff_endTube j).comp (contDiff_endParam.prodMk contDiff_const)
  axis_end j e x hx := by
    have hu : endParam (if e then 16 - x else x) = if e then endLength - x else x := by
      cases e <;> simp [endParam_sub, endParam_of_le (show x ≤ 3 by linarith)]
    rw [hu, endTube_end j e (by linarith), endNode, endLinear_smul, endLinear_legDir, legChart_axis,
      legReach_of_le (by linarith), show legUnshear x = 0 from
        smoothTransition.zero_of_nonpos (by linarith)]
    congr 2
    ext i
    fin_cases i <;> simp
    ring

/-- The cross sections of the last stage. -/
def endSpan (j : Fin 10) (w : ℂ) (x : ℝ) : E :=
  endTube j (endParam x, w) - endTube j (endParam x, 0)

theorem contDiff_endSpan (j : Fin 10) (w : ℂ) : ContDiff ℝ ∞ (endSpan j w) :=
  ((contDiff_endTube j).comp (contDiff_endParam.prodMk contDiff_const)).sub
    ((contDiff_endTube j).comp (contDiff_endParam.prodMk contDiff_const))

theorem endSpan_end (j : Fin 10) (e : Bool) (w : ℂ) {y : ℝ} (hy : y < 3) :
    endSpan j w (timeFrom e y) =
      endSide (arcEnd true j e).1
        (legChart (endSlot j e) (y, w) - legChart (endSlot j e) (y, 0)) := by
  have hu : endParam (timeFrom e y) = if e then endLength - y else y := by
    cases e <;> simp [timeFrom, endParam_sub, endParam_of_le hy.le]
  rw [endSpan, hu, endTube_end j e hy, endTube_end j e hy, add_sub_add_left_eq_sub,
    sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (legChart (endSlot j e) (y, 0)), endSide_add,
    endSide_smul, neg_one_smul]

theorem endSpan_end_node (j : Fin 10) (e : Bool) (w : ℂ) {y : ℝ} (hy : y ≤ 1 / 4) :
    endSpan j w (timeFrom e y) = endCross j e w := by
  rw [endSpan_end j e w (by linarith), legChart_of_le _ hy, legChart_of_le _ hy, legSection_zero,
    add_zero, endCross, legCross, endLinear_add, add_sub_cancel_left]

/-- The velocity of an axis on a leg. -/
theorem deriv_endCurve_end (j : Fin 10) (e : Bool) {y : ℝ} (hy : y < 3) :
    deriv (endCurve.axis j) (timeFrom e y) =
      endRev e • endSide (arcEnd true j e).1 (legVelocity (endSlot j e) y) := by
  set m := endSlot j e
  have hS : ∀ {f : ℝ → E} {f' : E} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun t => endSide (arcEnd true j e).1 (f t)) (endSide (arcEnd true j e).1 f') t :=
    fun {f f' t} hf => by
    have hp : ∀ i, HasDerivAt (fun t => f t i) (f' i) t := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
    have h : HasDerivAt
        (fun t : ℝ => ![if fingerSign true (arcEnd true j e).1 then f t 0 else -f t 0,
        f t 1, f t 2]) (fun i => endSide (arcEnd true j e).1 f' i) t := hasDerivAt_pi.2 fun i => by
      cases h : fingerSign true (arcEnd true j e).1 <;> fin_cases i <;> simp [endSide, h] <;>
        first | exact hp 0 | exact (hp 0).neg | exact hp 1 | exact hp 2
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h
  have hd : HasDerivAt (fun t => endCentre (arcEnd true j e).1 +
      endSide (arcEnd true j e).1 (legChart m (t, 0)))
      (endSide (arcEnd true j e).1 (legVelocity m y)) y :=
    (hS (hasDerivAt_legChart m y)).const_add _
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun x => endCentre (arcEnd true j e).1 +
    endSide (arcEnd true j e).1 (legChart m (timeFrom e x, 0))) ?_ ?_).deriv
  · cases e
    · simpa [timeFrom, endRev] using hd
    · have := (show HasDerivAt _ _ (16 - (16 - y)) by simpa using hd).scomp (16 - y)
        ((hasDerivAt_id (16 - y)).const_sub 16)
      simpa [timeFrom, endRev, Function.comp_def] using this
  · cases e
    · refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hy) fun x hx => ?_
      simp only [endCurve, timeFrom, Bool.false_eq_true, ↓reduceIte, endParam_of_le (le_of_lt hx)]
      simpa using endTube_end j false hx 0
    · refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show 16 - 3 < 16 - y by linarith))
        fun x hx => ?_
      have hx' : 16 - x < 3 := by linarith [mem_Ioi.1 hx]
      have := endTube_end j true hx' 0
      simp only [endCurve, timeFrom, ↓reduceIte] at this ⊢
      rw [← this, show endParam x = endLength - (16 - x) by
        have := endParam_sub (16 - x)
        rw [sub_sub_cancel, endParam_of_le hx'.le] at this
        exact this]

/-- The frames of the eye and those of the last stage mix along the whole axis. -/
theorem tripleVolume_endSpan_pos (j : Fin 10) {v x : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 16) :
    0 < tripleVolume (deriv (endCurve.axis j) x)
      ((1 - v) • endCurve.across j 1 x + v • endSpan j 1 x)
      ((1 - v) • endCurve.across j Complex.I x + v • endSpan j Complex.I x) := by
  obtain ⟨e, y, hy, rfl⟩ := EndShaped.exists_timeFrom hx
  set S := endSide (arcEnd true j e).1
  set m := endSlot j e
  rcases le_or_gt y (5 / 2) with h | h
  · have hd := deriv_endCurve_end j e (show y < 3 by linarith)
    obtain ⟨e1, e2⟩ := eyeFrame_end j e (legVelocity m y)
    have hac : ∀ w, endCurve.across j w (timeFrom e y) = (1 - endFade y) • endCross j e w +
        endFade y • eyeFrame (Complex.I * w) (deriv (endCurve.axis j) (timeFrom e y)) := fun w => by
      cases e <;> simp [EndCore.across, timeFrom, endFade_of_ge (show 1 / 2 ≤ 16 - y by linarith)]
    rw [hac, hac, endSpan_end j e _ (by linarith), endSpan_end j e _ (by linarith), hd, e1, e2]
    simp only [endCross, ← endSide_smul, ← endSide_add]
    rw [endSide_smul, tripleVolume_end]
    have := tripleVolume_legBlend_pos m (t := y) (τ := endFade y) (v := 1 - v) h (endFade_mem y)
      (fun h' => endFade_of_ge h') ⟨by linarith [hv.2], by linarith [hv.1]⟩
    refine lt_of_lt_of_eq this ?_
    rw [legVolume, sub_sub_cancel, add_comm (v • _), add_comm (v • _)]
  · -- between the legs both frames are left and towards the eye
    have hx' : timeFrom e y ∈ Ioo (5 / 2) (27 / 2) := by
      cases e <;> simp [timeFrom] <;> constructor <;> linarith [hy.2]
    generalize timeFrom e y = x at hx' ⊢
    have hu : ∀ z ∈ Ioo (5 / 2 : ℝ) (27 / 2),
        endParam z ∈ Icc (5 / 2) (endLength - 5 / 2) := fun z hz => by
      constructor
      · rw [← endParam_of_le (show (5 / 2 : ℝ) ≤ 3 by norm_num)]
        exact (strictMono_endParam.monotone hz.1.le)
      · rw [← endParam_of_le (show (5 / 2 : ℝ) ≤ 3 by norm_num), ← endParam_sub]
        exact strictMono_endParam.monotone (by linarith [hz.2])
    set s := endParam x / 75 - 29 / 20 with hs
    have hd : deriv (endCurve.axis j) x =
        (deriv endParam x / 75) • deriv (positiveArcs.arc j) s := by
      have h1 : HasDerivAt (fun z => endParam z / 75 - 29 / 20) (deriv endParam x / 75) x :=
        ((contDiff_endParam.differentiable (by simp) x).hasDerivAt.div_const 75).sub_const _
      have h2 := ((positiveArcs.contDiff_arc j).differentiable (by simp) s).hasDerivAt.scomp x h1
      refine (h2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with z hz
      simp [endCurve, endTube_middle j (hu z hz).1 (hu z hz).2, ribbonTube]
    have hsp : ∀ w : ℂ, endSpan j w x =
        (tubeRadius * (2 * Complex.I * w).re) • shadowNormal (deriv (positiveArcs.arc j) s) +
          (tubeRadius * (2 * Complex.I * w).im) • !₂[0, 0, 1] := fun w => by
      simp only [endSpan, endTube_middle j (hu x hx').1 (hu x hx').2, ribbonTube, ← hs]
      simp
      abel
    have hac : ∀ w, endCurve.across j w x =
        eyeFrame (Complex.I * w) (deriv (endCurve.axis j) x) := fun w => by
      simp [EndCore.across, endFade_of_ge (show 1 / 2 ≤ x by linarith [hx'.1]),
        endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith [hx'.2])]
    rw [hac, hac, hsp, hsp, hd]
    set g := deriv (positiveArcs.arc j) s
    set k := deriv endParam x / 75
    have hk : 0 < k := div_pos (lt_of_lt_of_le one_pos (one_le_deriv_endParam x)) (by norm_num)
    have hg : 0 < g 0 ^ 2 + g 1 ^ 2 := by
      rcases positiveArcs.shadow_regular j s with h | h <;> positivity
    have e : tripleVolume (k • g)
        ((1 - v) • eyeFrame (Complex.I * 1) (k • g) +
          v • ((tubeRadius * (2 * Complex.I * 1).re) • shadowNormal g +
            (tubeRadius * (2 * Complex.I * 1).im) • !₂[0, 0, 1]))
        ((1 - v) • eyeFrame (Complex.I * Complex.I) (k • g) +
          v • ((tubeRadius * (2 * Complex.I * Complex.I).re) • shadowNormal g +
            (tubeRadius * (2 * Complex.I * Complex.I).im) • !₂[0, 0, 1])) =
        k * ((1 - v) * eyeHeight + v * (2 * tubeRadius)) *
          ((1 - v) * k + v * (2 * tubeRadius) * (√(g 0 ^ 2 + g 1 ^ 2))⁻¹) *
            (g 0 ^ 2 + g 1 ^ 2) := by
      simp [tripleVolume, eyeFrame, shadowLeft, shadowNormal]
      ring
    rw [e]
    obtain ⟨v0, v1⟩ := hv
    have hr : 0 < (√(g 0 ^ 2 + g 1 ^ 2))⁻¹ := by positivity
    have p1 : 0 < (1 - v) * eyeHeight + v * (2 * tubeRadius) := by
      simp only [eyeHeight, tubeRadius]; linarith
    have p2 : 0 < (1 - v) * k + v * (2 * tubeRadius) * (√(g 0 ^ 2 + g 1 ^ 2))⁻¹ := by
      rcases v0.eq_or_lt with rfl | h
      · simpa using hk
      · have : 0 < v * (2 * tubeRadius) * (√(g 0 ^ 2 + g 1 ^ 2))⁻¹ := by
          simp only [tubeRadius]; positivity
        have : 0 ≤ (1 - v) * k := mul_nonneg (by linarith) hk.le
        linarith
    positivity

/-- The chart of a tube with a mixture of the two frames across its axis. -/
def frameTube (v : ℝ) (j : Fin 10) : E → E :=
  axisChart (endCurve.axis j) (fun x => (1 - v) • endCurve.across j 1 x + v • endSpan j 1 x)
    (fun x => (1 - v) • endCurve.across j Complex.I x + v • endSpan j Complex.I x)

theorem contDiff_frameTube (j : Fin 10) : ContDiff ℝ ∞ fun q : ℝ × E => frameTube q.1 j q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × E => q.2 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 2 := by fun_prop
  have hw : ∀ w, ContDiff ℝ ∞ fun q : ℝ × E =>
      (1 - q.1) • endCurve.across j w (q.2 0) + q.1 • endSpan j w (q.2 0) := fun w =>
    ((contDiff_const.sub contDiff_fst).smul ((endCurve.contDiff_across j w).comp hx)).add
      (contDiff_fst.smul ((contDiff_endSpan j w).comp hx))
  exact (((endCurve.contDiff_axis j).comp hx).add (h1.smul (hw 1))).add (h2.smul (hw Complex.I))

theorem frameTube_eq_endNode (v : ℝ) (j : Fin 10) (e : Bool) {p : E} (hp : p 0 ≤ 1 / 4) :
    frameTube v j (fromEnd e p) = endNode (arcEnd true j e).1 (legPoint (endSlot j e) p) := by
  rw [← endCurve.tubeMap_eq_endNode j e hp]
  have h0 : fromEnd e p 0 = timeFrom e (p 0) := by simp [fromEnd, timeFrom, stageLength]
  have e0 : ∀ w, (1 - v) • endCurve.across j w (timeFrom e (p 0)) +
      v • endSpan j w (timeFrom e (p 0)) = endCurve.across j w (timeFrom e (p 0)) := fun w => by
    rw [timeFrom, endCurve.across_end j e w hp, ← timeFrom, endSpan_end_node j e w hp, ← add_smul]
    simp
  simp only [frameTube, EndCore.tubeMap, axisChart, h0, e0]

/-- The stage with a mixture of the two frames. -/
def frameStage (v : ℝ) : BlockStage where
  node := endNode
  tube := frameTube v
  contDiffOn_node := endStage.contDiffOn_node
  contDiffOn_tube j :=
    ((contDiff_frameTube j).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  tube_eq_node j e :=
    (((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).mono fun _ hp =>
        frameTube_eq_endNode v j e hp

theorem fderiv_frameTube_injective {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (j : Fin 10) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) : Function.Injective (fderiv ℝ (frameTube v j) (tubeAxis x)) := by
  have hd : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x := fun {f} hf =>
    (hf.differentiable (by simp)).differentiableAt
  have hw : ∀ w, ContDiff ℝ ∞ fun x => (1 - v) • endCurve.across j w x + v • endSpan j w x :=
    fun w => ((contDiff_const (c := 1 - v)).smul (endCurve.contDiff_across j w)).add
      ((contDiff_const (c := v)).smul (contDiff_endSpan j w))
  exact fderiv_axisChart_injective (hd (endCurve.contDiff_axis j)) (hd (hw 1))
    (hd (hw Complex.I)) (tripleVolume_endSpan_pos j hv hx).ne'

theorem frameStage_zero : frameStage 0 = endCurve.stage := by
  simp only [frameStage, EndCore.stage]
  congr 1
  funext j
  simp [frameTube, EndCore.tubeMap]

theorem frameStage_one : frameStage 1 = endStage := by
  simp only [frameStage, endStage]
  congr 1
  funext j p
  simp only [frameTube, axisChart, sub_self, zero_smul, zero_add, one_smul, endSpan, endCurve]
  rw [endTube_linear j (endParam (p 0)) (tubeAcross p)]
  rfl

theorem frameStage_axis (v : ℝ) (l : Fin 10) (z : ℝ) :
    (frameStage v).tube l (tubeAxis z) = stapleAxis l (axisTime l z) := by
  show frameTube v l (tubeAxis z) = _
  rw [frameTube, tubeAxis, axisChart_axis]
  exact endTube_axis l z

theorem frameStage_germ (j : Fin 10) (e : Bool) : ∀ᶠ p in 𝓝 (0 : E), ∀ v ∈ Icc (0 : ℝ) 1,
    (frameStage v).tube j (fromEnd e p) =
      (frameStage v).node (arcEnd true j e).1 (legPoint (endSlot j e) p) :=
  (((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).mono fun _ hp v _ =>
      frameTube_eq_endNode v j e hp

/-- **The frames**: the stage of the axes with the frames of the eye is carried to the last
stage. -/
theorem endCurve_carried : endCurve.stage.Carried endStage := by
  rw [← frameStage_zero, ← frameStage_one]
  have hn : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × E => (frameStage q.1).node k q.2)
      (univ ×ˢ Metric.ball 0 1) := fun k =>
    (endStage.contDiffOn_node k).comp (f := Prod.snd) contDiffOn_snd fun q hq => hq.2
  refine BlockStage.carried_of_family frameStage hn (fun j => (contDiff_frameTube j).contDiffOn)
    frameStage_germ (fun _ _ k => EndCore.fderiv_endNode_injective k) (fun v hv j x hx => ?_)
    fun v _ i j x hx y hy he => ?_
  · exact fderiv_frameTube_injective hv j (by simpa [stageLength] using hx)
  simp only [stageLength] at hx hy
  rw [frameStage_axis, frameStage_axis] at he
  rcases stapleAxis_comp_meet (fun l => (strictMono_axisTime l).strictMonoOn _) axisTime_zero
    axisTime_sixteen i j hx hy he with h | ⟨e, e', hk, rfl, rfl⟩
  · exact .inl h
  · refine .inr ⟨e, e', hk, ?_, ?_⟩ <;> rw [fromEnd_zero] <;> congr 1 <;>
      simp [endIndex, stageLength]

end Canon.CraneYetter

end
