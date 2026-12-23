import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndStage
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.LegFrames
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypoint

/-!
# Stages with the nodes of the last stage

Ten curves that leave and reach the centres of the last nodes straight along their legs give a
stage with the charts of these nodes, the frame of each tube fading from that of the node into that
of the eye turned by `i`. Smooth families of such curves with regular shadows that meet only at
nodes give carried stages.

## Main definitions

* `Canon.CraneYetter.EndCore`: the curves;
* `Canon.CraneYetter.EndCore.stage`: their stage.

## Main results

* `Canon.CraneYetter.EndCore.carried`: the criterion for a family.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The frames at the ends in the coordinates of upward nodes -/

/-- The direction of a tube seen from one of its ends. -/
def endRev (e : Bool) : ℝ := if e then -1 else 1

/-- A vector across a tube at an end of the last stage. -/
def endCross (j : Fin 10) (e : Bool) (w : ℂ) : E :=
  endSide (arcEnd true j e).1 (legCross (endSlot j e) w)

theorem endSide_add (k : Fin 5) (a b : E) : endSide k (a + b) = endSide k a + endSide k b := by
  ext i; fin_cases i <;> cases h : fingerSign true k <;> simp [endSide, h]; ring

theorem endSide_smul (k : Fin 5) (r : ℝ) (a : E) : endSide k (r • a) = r • endSide k a := by
  ext i; fin_cases i <;> cases h : fingerSign true k <;> simp [endSide, h]

theorem endLinear_smul (r : ℝ) (a : E) : endLinear (r • a) = r • endLinear a := by
  ext i; fin_cases i <;> simp [endLinear] <;> ring

theorem endLinear_add (a b : E) : endLinear (a + b) = endLinear a + endLinear b := by
  ext i; fin_cases i <;> simp [endLinear] <;> ring

/-- The sign of an end is that of its side and its direction. -/
theorem endRev_mul_side (j : Fin 10) (e : Bool) :
    endRev e * (if fingerSign true (arcEnd true j e).1 then (1 : ℝ) else -1) =
      legSign (endSlot j e) := by
  have key : ∀ j e, (endSlot j e < 2) =
      ((e != fingerSign true (arcEnd true j e).1) = true) := by decide
  have := key j e
  cases e <;> cases h : fingerSign true (arcEnd true j _).1 <;>
    simp [h] at this <;> simp [endRev, legSign, this]

/-- Volumes at an end are volumes at an upward node, signed by the leg. -/
theorem tripleVolume_end (j : Fin 10) (e : Bool) (a b c : E) :
    let S := endSide (arcEnd true j e).1
    tripleVolume (endRev e • S a) (S b) (S c) = legSign (endSlot j e) * tripleVolume a b c := by
  rw [← endRev_mul_side]
  cases h : fingerSign true (arcEnd true j e).1 <;> simp [tripleVolume, endSide, h] <;> ring

/-- The frame of the eye at an end in the coordinates of an upward node. -/
theorem eyeFrame_end (j : Fin 10) (e : Bool) (c : E) :
    let S := endSide (arcEnd true j e).1
    eyeFrame (Complex.I * 1) (endRev e • S c) = S (legEye (endSlot j e) c).1 ∧
      eyeFrame (Complex.I * Complex.I) (endRev e • S c) = S (legEye (endSlot j e) c).2 := by
  have hs := endRev_mul_side j e
  cases h : fingerSign true (arcEnd true j e).1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    at hs <;> refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [eyeFrame, legEye, shadowLeft, endSide, h, ← hs]

/-! ### The stages -/

/-- Ten smooth curves, straight along their legs within `3/4` of their ends. -/
structure EndCore where
  /-- The curve of a tube. -/
  axis : Fin 10 → ℝ → E
  contDiff_axis : ∀ j, ContDiff ℝ ∞ (axis j)
  axis_end : ∀ j e x, x ≤ 3 / 4 →
    axis j (if e then 16 - x else x) = endNode (arcEnd true j e).1 (x • legDir (endSlot j e))

namespace EndCore

variable (C : EndCore)

/-- A vector across a tube. -/
def across (j : Fin 10) (w : ℂ) (x : ℝ) : E :=
  (1 - endFade x) • endCross j false w + (1 - endFade (16 - x)) • endCross j true w +
    (endFade x + endFade (16 - x) - 1) • eyeFrame (Complex.I * w) (deriv (C.axis j) x)

/-- The chart of a tube. -/
def tubeMap (j : Fin 10) : E → E :=
  axisChart (C.axis j) (C.across j 1) (C.across j Complex.I)

theorem contDiff_across (j : Fin 10) (w : ℂ) : ContDiff ℝ ∞ (C.across j w) := by
  have hd := (contDiff_piLp 2).1 (contDiff_infty_iff_deriv.1 (C.contDiff_axis j)).2
  have h0 := hd 0
  have h1 := hd 1
  have hf := contDiff_endFade
  have hf' : ContDiff ℝ ∞ fun x => endFade (16 - x) := hf.comp (by fun_prop)
  have he : ContDiff ℝ ∞ fun x => eyeFrame (Complex.I * w) (deriv (C.axis j) x) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [eyeFrame, shadowLeft] <;> fun_prop
  exact (((contDiff_const.sub hf).smul contDiff_const).add
    ((contDiff_const.sub hf').smul contDiff_const)).add (((hf.add hf').sub contDiff_const).smul he)

/-- Near an end the velocity is that of the leg. -/
theorem deriv_axis_end (j : Fin 10) (e : Bool) {x : ℝ} (h : x < 3 / 4) :
    deriv (C.axis j) (if e then 16 - x else x) =
      endRev e • endSide (arcEnd true j e).1 (endLinear (legDir (endSlot j e))) := by
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun y => endNode (arcEnd true j e).1
    ((if e then 16 - y else y) • legDir (endSlot j e))) ?_ ?_).deriv
  · simp only [endNode, endLinear_smul, endSide_smul]
    refine HasDerivAt.const_add _ ?_
    cases e
    · simpa [endRev] using (hasDerivAt_id x).smul_const _
    · simpa [endRev] using ((hasDerivAt_id (16 - x)).const_sub 16).smul_const _
  · cases e
    · exact Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun y hy => C.axis_end j false y hy.le
    · refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show 16 - 3 / 4 < 16 - x by linarith))
        fun y hy => ?_
      simp only [mem_Ioi] at hy
      simpa using C.axis_end j true (16 - y) (by linarith)

theorem across_end (j : Fin 10) (e : Bool) (w : ℂ) {x : ℝ} (h : x ≤ 1 / 4) :
    C.across j w (if e then 16 - x else x) = endCross j e w := by
  cases e <;>
    simp [across, endFade_of_le h, endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]

/-- Within a quarter of a unit of time of an end the tube is linear in the chart of the node. -/
theorem tubeMap_eq_endNode (j : Fin 10) (e : Bool) {p : E} (hp : p 0 ≤ 1 / 4) :
    C.tubeMap j (fromEnd e p) = endNode (arcEnd true j e).1 (legPoint (endSlot j e) p) := by
  have h0 : fromEnd e p 0 = if e then 16 - p 0 else p 0 := by simp [fromEnd, stageLength]
  have h1 : fromEnd e p 1 = p 1 ∧ fromEnd e p 2 = p 2 := by simp [fromEnd]
  rw [tubeMap, axisChart, h0, h1.1, h1.2, C.axis_end j e _ (by linarith), C.across_end j e _ hp,
    C.across_end j e _ hp, legPoint, legSection_eq _ (tubeAcross p)]
  simp only [endNode, endCross, legCross, endLinear_add, endLinear_smul, endSide_add, endSide_smul,
    tubeAcross]
  abel

/-- The stage of the curves. -/
def stage : BlockStage where
  node := endNode
  tube := C.tubeMap
  contDiffOn_node := endStage.contDiffOn_node
  contDiffOn_tube j := (contDiff_axisChart (C.contDiff_axis j) (C.contDiff_across j _)
    (C.contDiff_across j _)).contDiffOn
  tube_eq_node j e := by
    have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    exact h.mono fun p hp => C.tubeMap_eq_endNode j e hp

/-- Where the shadow is regular the frame is positive. -/
theorem tripleVolume_across_pos (j : Fin 10) {x : ℝ}
    (hc : deriv (C.axis j) x 0 ≠ 0 ∨ deriv (C.axis j) x 1 ≠ 0) :
    0 < tripleVolume (deriv (C.axis j) x) (C.across j 1 x) (C.across j Complex.I x) := by
  have blend : ∀ (e : Bool) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → deriv (C.axis j) x =
      endRev e • endSide (arcEnd true j e).1 (endLinear (legDir (endSlot j e))) →
      (∀ w, C.across j w x =
        (1 - τ) • endCross j e w + τ • eyeFrame (Complex.I * w) (deriv (C.axis j) x)) →
      0 < tripleVolume (deriv (C.axis j) x) (C.across j 1 x) (C.across j Complex.I x) := by
    intro e τ hτ hd hac
    obtain ⟨hD, hM⟩ := tripleVolume_legNode (endSlot j e)
    obtain ⟨e1, e2⟩ := eyeFrame_end j e (endLinear (legDir (endSlot j e)))
    rw [hac, hac, mul_one, show Complex.I * Complex.I = Complex.I * Complex.I from rfl]
    refine tripleVolume_blend_pos hτ ?_ ?_ Complex.I_ne_zero hc
    · rw [hd]
      simp only [endCross]
      rw [tripleVolume_end]
      exact hD
    · rw [mixedVolume, hd]
      rw [mul_one] at e1
      simp only [e1, e2, endCross]
      rw [tripleVolume_end, tripleVolume_end, ← mul_add]
      exact hM
  rcases le_or_gt x (1 / 2) with h | h
  · refine blend false (endFade x) (endFade_mem x) ?_ fun w => ?_
    · simpa using C.deriv_axis_end j false (show x < 3 / 4 by linarith)
    · simp [across, endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
  rcases le_or_gt x (15 + 1 / 2) with h' | h'
  · have e : ∀ w, C.across j w x = eyeFrame (Complex.I * w) (deriv (C.axis j) x) := fun w => by
      simp [across, endFade_of_ge h.le, endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
    rw [e, e, mul_one, tripleVolume_eye]
    refine mul_pos (mul_pos (Complex.normSq_pos.2 Complex.I_ne_zero) ?_) (by norm_num [eyeHeight])
    rcases hc with h | h <;> positivity
  · refine blend true (endFade (16 - x)) (endFade_mem _) ?_ fun w => ?_
    · simpa using C.deriv_axis_end j true (show 16 - x < 3 / 4 by linarith)
    · simp [across, endFade_of_ge h.le]

/-- The charts of the nodes are immersed. -/
theorem fderiv_endNode_injective (k : Fin 5) : Function.Injective (fderiv ℝ (endNode k) 0) := by
  set N : Fin 3 → E := fun i => endSide k (endLinear (EuclideanSpace.single i 1))
  have e : endNode k = fun x => endCentre k + (x 0 • N 0 + x 1 • N 1 + x 2 • N 2) :=
      funext fun x => by
    ext i
    fin_cases i <;> cases h : fingerSign true k <;> simp [endNode, N, endSide, endLinear, h] <;>
      ring
  have hF : HasFDerivAt (fun x : E => endCentre k + (x 0 • N 0 + x 1 • N 1 + x 2 • N 2))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (N 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (N 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (N 2)) 0 :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.smul_const _).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.smul_const _)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const _)).const_add _
  rw [e, hF.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hv : tripleVolume (N 0) (N 1) (N 2) ≠ 0 := by
    cases h : fingerSign true k <;> simp [tripleVolume, N, endSide, endLinear, h]
  obtain ⟨a, b, c⟩ := eq_zero_of_tripleVolume_ne_zero hv (by simpa using hz)
  ext i; fin_cases i <;> simp [a, b, c]

/-- Smooth families of curves with regular shadows that meet only at nodes give carried
stages. -/
theorem carried (D : ℝ → EndCore) (c : ℝ → Fin 10 → ℝ → E)
    (hd : ∀ v j x, HasDerivAt ((D v).axis j) (c v j x) x)
    (hsa : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (D q.1).axis j q.2)
    (hsc : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 j q.2)
    (hshadow : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ x ∈ Icc (0 : ℝ) 16, c v j x 0 ≠ 0 ∨ c v j x 1 ≠ 0)
    (hmeet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ Icc (0 : ℝ) 16, ∀ y ∈ Icc (0 : ℝ) 16,
      (D v).axis i x = (D v).axis j y → i = j ∧ x = y ∨ ∃ e e',
        (arcEnd true i e).1 = (arcEnd true j e').1 ∧ x = endIndex e ∧ y = endIndex e') :
    (D 0).stage.Carried (D 1).stage := by
  refine BlockStage.carried_of_family (fun v => (D v).stage) (fun k => ?_) (fun j => ?_)
    (fun j e => ?_) (fun v _ k => fderiv_endNode_injective k) (fun v hv j x hx => ?_)
    fun v hv i j x hx y hy he => ?_
  · exact (endStage.contDiffOn_node k).comp contDiffOn_snd fun q hq => hq.2
  · refine ContDiff.contDiffOn ?_
    have hq : ContDiff ℝ ∞ fun q : ℝ × E => (q.1, q.2 0) := contDiff_fst.prodMk (by fun_prop)
    have h1 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 1 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 2 := by fun_prop
    have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => c q.1 j (q.2 0) i := fun i =>
      ((contDiff_piLp 2).1 (hsc j) i).comp hq
    have hf : ContDiff ℝ ∞ fun q : ℝ × E => endFade (q.2 0) := contDiff_endFade.comp (by fun_prop)
    have hf' : ContDiff ℝ ∞ fun q : ℝ × E => endFade (16 - q.2 0) :=
      contDiff_endFade.comp (by fun_prop)
    have hac : ∀ w, ContDiff ℝ ∞ fun q : ℝ × E => (D q.1).across j w (q.2 0) := fun w => by
      have c0 := hc 0
      have c1 := hc 1
      have he : ContDiff ℝ ∞ fun q : ℝ × E =>
          eyeFrame (Complex.I * w) (c q.1 j (q.2 0)) := by
        refine contDiff_piLp' 2 fun i => ?_
        fin_cases i <;> simp [eyeFrame, shadowLeft] <;> fun_prop
      simp only [across, (hd _ j _).deriv]
      exact (((contDiff_const.sub hf).smul contDiff_const).add
        ((contDiff_const.sub hf').smul contDiff_const)).add
        (((hf.add hf').sub contDiff_const).smul he)
    exact (((hsa j).comp hq).add (h1.smul (hac 1))).add (h2.smul (hac Complex.I))
  · have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    exact h.mono fun p hp v _ => (D v).tubeMap_eq_endNode j e hp
  · simp only [stageLength] at hx
    have hd' : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x := fun {f} hf =>
      (hf.differentiable (by simp)).differentiableAt
    refine fderiv_axisChart_injective (hd' ((D v).contDiff_axis j))
      (hd' ((D v).contDiff_across j _)) (hd' ((D v).contDiff_across j _))
      (ne_of_gt ((D v).tripleVolume_across_pos j ?_))
    rw [(hd v j x).deriv]
    exact hshadow v hv j x hx
  · simp only [stageLength] at hx hy
    have e0 : ∀ U : EndCore, ∀ j x, U.stage.tube j (tubeAxis x) = U.axis j x := fun U j x =>
      axisChart_axis _ _ _ x
    rw [e0, e0] at he
    rcases hmeet v hv i j x hx y hy he with h | ⟨e, e', hk, rfl, rfl⟩
    · exact .inl h
    · refine .inr ⟨e, e', hk, ?_, ?_⟩ <;> rw [fromEnd_zero] <;> congr 1 <;>
        simp [endIndex, stageLength]

end EndCore

end Canon.CraneYetter

end
