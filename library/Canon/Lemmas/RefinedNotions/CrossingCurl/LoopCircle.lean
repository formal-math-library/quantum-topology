/-
The loop that is cut off a curl is a small circle beside the strand.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.StrandLoop
import Canon.Lemmas.RefinedNotions.CrossingCurl.ChartRing
import Canon.Lemmas.RefinedNotions.CrossingCurl.Strips

/-!
# The loop beside the bump

Smoothing the crossing of a curl leaves a strand with a bump and a loop beside it. The loop may be
replaced by the circle of any ball beside the strand.

## Main results

* `RefinedNotions.CrossingCurl.IsAxisCube.mk_layLoop_first`: the loop may be drawn round.
* `RefinedNotions.CrossingCurl.IsAxisCube.mk_layLoop_last`: **the round loop is a small circle**.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open BareCurves Function Homfly Metric Set Skein.Curl
open FurtherTheory.CrossingCurl (circle_core coreField_circle coreVel fibre_congr hasDerivAt_core
  image_fibre mem_framedPointsOn)
open Skein (standardBall)
open Skein.StripSurgery (IsStripOn)
open SkeinStructure.BandBridge (IsCubeChart)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L : FramedCurves} {J ψ : R3 → R3}

/-- The vertical turned about the flat circle. -/
def turnedField (u t : ℝ) : R3 :=
  Real.cos (Real.pi * u) • vertical + Real.sin (Real.pi * u) • ring t

theorem contDiff_turnedField : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnedField p.1 p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi * p.1 := contDiff_const.mul contDiff_fst
  exact ((Real.contDiff_cos.comp hu).smul contDiff_const).add
    ((Real.contDiff_sin.comp hu).smul (contDiff_ring.comp contDiff_snd))

/-- The image of the circle with a turned field lies beside the tangle. -/
theorem IsBallBeside.isBeside_turnedField {h : R3 → R3} (hh : IsBallBeside F L h) (u : ℝ) :
    IsBeside F L (h ∘ ring) fun t => fderiv ℝ h (ring t) (turnedField u t) :=
  isBeside_comp (ν := turnedField u) hh.contDiff hh.injOn hh.injective_fderiv contDiff_ring
    (contDiff_const.add (contDiff_ring.const_smul _)) periodic_ring
    (fun t => by simp only [turnedField, periodic_ring t]) (fun _ ht _ ht' => ring_inj ht ht')
    (fun t => indep_ring t _) ring_mem fun t => hh.mem _ (ring_mem t)

theorem turnedField_one : turnedField 1 = fun _ => -vertical :=
  funext fun t => by simp [turnedField]

/-- The field of a small circle may be turned over. -/
theorem mk_addCurve_neg (hL : IsSurfaceTangle F Qin Qout L) {h : R3 → R3}
    (hh : IsBallBeside F L h)
    (h0 : IsSurfaceTangle F Qin Qout
      (addCurve L (h ∘ ring) fun t => fderiv ℝ h (ring t) (turnedField 1 t)))
    (h1 : IsSurfaceTangle F Qin Qout (addRing L h)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ h (ring p.2) (turnedField p.1 p.2) :=
    ((hh.contDiff.fderiv_right (by simp)).comp (contDiff_ring.comp contDiff_snd)).clm_apply
      contDiff_turnedField
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => (h ∘ ring) p.2 :=
    (hh.contDiff.comp contDiff_ring).comp contDiff_snd
  have h2 := mk_addCurve_eq hL (C := fun _ => h ∘ ring)
    (W := fun u t => fderiv ℝ h (ring t) (turnedField u t)) hC hW
    (fun u _ => hh.isBeside_turnedField u)
    (isSurfaceTangle_addCurve hL (hh.isBeside_turnedField 0)) h0
  have e : addRing L h = addCurve L (h ∘ ring) fun t => fderiv ℝ h (ring t) (turnedField 0 t) := by
    simp [addRing, turnedField]
  exact h2.symm.trans (congrArg (Quot.mk _) (Subtype.ext e.symm))

/-! ### The last loop -/

/-- The ball of the last loop. -/
def loopBall (x : R3) : R3 :=
  circleChart ((3 / 2 : ℝ) • x)

theorem loopBall_ring (t : ℝ) : loopBall (ring t) = squareLoop 0 0 1 (t, 0) := by
  rw [circle_core]
  ext k
  fin_cases k <;> simp [loopBall, circleChart, ring] <;> ring

theorem hasFDerivAt_loopBall (x : R3) :
    HasFDerivAt loopBall ((3 / 2 : ℝ) • circleLin) x := by
  have h : loopBall = fun x => !₂[-(1 / 4), -(1 / 4), 0] + ((3 / 2 : ℝ) • circleLin) x := by
    funext x
    rw [loopBall, circleChart_eq]
    simp
  rw [h]
  exact ((3 / 2 : ℝ) • circleLin).hasFDerivAt.const_add _

theorem contDiff_loopBall : ContDiff ℝ ∞ loopBall := by
  have h : loopBall = fun x => !₂[-(1 / 4), -(1 / 4), 0] + ((3 / 2 : ℝ) • circleLin) x := by
    funext x
    rw [loopBall, circleChart_eq]
    simp
  rw [h]
  exact contDiff_const.add ((3 / 2 : ℝ) • circleLin).contDiff

theorem smul_mem_standardBall {x : R3} (hx : x ∈ closedBall (0 : R3) 1) :
    (3 / 2 : ℝ) • x ∈ standardBall := fun k => by
  have h := (PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.1 hx)
  rw [Real.norm_eq_abs] at h
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  norm_num
  linarith

/-- The ball of the last loop misses the bump. -/
theorem loopBall_ne_bump {x : R3} (hx : x ∈ closedBall (0 : R3) 1) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) : loopBall x ≠ bump (t, 0) := fun e =>
  disjoint_left.1 (disjoint_circleChart Fin.elim0)
    (mem_image_of_mem _ (smul_mem_standardBall hx)) (Or.inl ⟨(t, 0), ⟨ht, by norm_num⟩, e.symm⟩)

theorem injective_fderiv_loopBall (x : R3) : Injective (fderiv ℝ loopBall x) := by
  rw [(hasFDerivAt_loopBall x).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw' : (3 / 2 : ℝ) • circleLin w = 0 := hw
  have h : circleLin w = 0 := (smul_eq_zero.1 hw').resolve_left (by norm_num)
  have h1 : circleChart w = circleChart 0 := by simp only [circleChart_eq, h, map_zero]
  ext k
  have h2 := congrArg (fun p : R3 => p k) h1
  fin_cases k <;> simpa [circleChart] using h2

theorem det_fderiv_loopBall_pos (x : R3) : 0 < (fderiv ℝ loopBall x).det := by
  rw [(hasFDerivAt_loopBall x).fderiv]
  show 0 < LinearMap.det ((3 / 2 : ℝ) • (circleLin : R3 →ₗ[ℝ] R3))
  rw [LinearMap.det_smul, circleLin, LinearMap.coe_toContinuousLinearMap,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  simp

namespace IsAxisCube

variable (hA : IsAxisCube F Qin Qout L J ψ)
include hA

theorem det_fderiv_comp_loopBall_pos (x : R3) : 0 < (fderiv ℝ (ψ ∘ loopBall) x).det := by
  rw [fderiv_comp x (hA.isCubeChart.contDiff.differentiable (by simp) _)
    (contDiff_loopBall.differentiable (by simp) _)]
  refine (mul_pos (det_fderiv_pos hA.isChartIn (loopBall x))
    (det_fderiv_loopBall_pos x)).trans_eq (LinearMap.det_comp _ _).symm

/-- The ball of the last loop lies beside the strand with the bump. -/
theorem isBallBeside_loopBall : IsBallBeside F (layStrip J ψ bump L) (ψ ∘ loopBall) := by
  have hC := hA.isCubeChart
  have hm : ∀ x ∈ closedBall (0 : R3) 1, loopBall x ∈ standardBall := fun x hx =>
    (circleChart_image (mem_image_of_mem _ (smul_mem_standardBall hx))).2
  refine ⟨hC.contDiff.comp contDiff_loopBall, fun x hx y hy e => ?_, fun x hx => ?_, fun x hx =>
    ⟨hA.isChartIn.2 (mem_image_of_mem _ (hm x hx)), fun h => ?_⟩⟩
  · exact smul_right_injective R3 (show (3 / 2 : ℝ) ≠ 0 by norm_num)
      (isOrientedBall_circleChart.2.2 (smul_mem_standardBall hx) (smul_mem_standardBall hy)
        (hC.injOn (hm x hx) (hm y hy) e))
  · rw [fderiv_comp x (hC.contDiff.differentiable (by simp) _)
      (contDiff_loopBall.differentiable (by simp) _)]
    have h : Injective (fderiv ℝ ψ (loopBall x)) := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [← hC.fderiv_left_inv _ (hm x hx) v, hv, map_zero]
    exact h.comp (injective_fderiv_loopBall x)
  · obtain ⟨t, ht, e⟩ := hA.exists_of_mem_curveSet (isStripOn_bump_squareLoop_last.mono zero_le_one)
      (hm x hx) h
    exact loopBall_ne_bump hx ht e

/-- **The last loop is a small circle.** -/
theorem mk_layLoop_last (h0 : IsSurfaceTangle F Qin Qout (layLoop J ψ bump (squareLoop 0 0 1) L))
    (h1 : IsSurfaceTangle F Qin Qout (addRing (layStrip J ψ bump L) (ψ ∘ loopBall))) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have hψ := hA.isCubeChart.contDiff
  have hM := hA.isSurfaceTangle_layStrip (isStripOn_bump_squareLoop_last.mono zero_le_one)
  have hb : ContDiff ℝ ∞ (squareLoop 0 0 1) := isStripOn_bump_squareLoop_last.contDiff_loop 0
  refine (IsSurfaceTangle.mk_eq_of_points_eq ⟨_, h0⟩
    ⟨_, isSurfaceTangle_addCurve hM (hA.isBallBeside_loopBall.isBeside_turnedField 1)⟩ ?_).trans
      (mk_addCurve_neg hM hA.isBallBeside_loopBall _ h1)
  have e1 : (ψ ∘ loopBall) ∘ ring = ψ ∘ fun t => squareLoop 0 0 1 (t, 0) := funext fun t => by
    simp only [comp_apply, loopBall_ring]
  have e2 : ∀ t, fderiv ℝ (ψ ∘ loopBall) (ring t) (-vertical) =
      (3 / 32 : ℝ) • fderiv ℝ ψ (squareLoop 0 0 1 (t, 0)) vertical := fun t => by
    have h : ((3 / 2 : ℝ) • circleLin) (-vertical) = (3 / 32 : ℝ) • vertical := by
      ext k
      fin_cases k <;>
        simp [circleLin, vertical, Matrix.toLpLin_apply]
      norm_num
    rw [fderiv_comp _ (hψ.differentiable (by simp) _)
      (contDiff_loopBall.differentiable (by simp) _), (hasFDerivAt_loopBall _).fderiv,
      loopBall_ring, ← map_smul, ← h]
    rfl
  have e3 : ∀ t, deriv (ψ ∘ fun t => squareLoop 0 0 1 (t, 0)) t =
      fderiv ℝ ψ (squareLoop 0 0 1 (t, 0)) (coreVel (squareLoop 0 0 1) t) := fun t =>
    ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_core hb t)).deriv
  show (layLoop J ψ bump (squareLoop 0 0 1) L).points = (addCurve _ _ _).points
  rw [layLoop, points_addCurve, points_addCurve, e1, turnedField_one]
  refine congrArg _ (ext fun q => ?_)
  simp only [mem_framedPointsOn, mem_univ, true_and]
  refine exists_congr fun t => ?_
  have h3 := image_fibre (φ := ψ) (L := fderiv ℝ ψ (squareLoop 0 0 1 (t, 0))) (map_add _)
    (map_smul _) (squareLoop 0 0 1 (t, 0)) (coreVel (squareLoop 0 0 1) t)
  have h4 := fibre_congr (ψ (squareLoop 0 0 1 (t, 0)))
    (fderiv ℝ ψ (squareLoop 0 0 1 (t, 0)) (coreVel (squareLoop 0 0 1) t))
    (fderiv ℝ ψ (squareLoop 0 0 1 (t, 0)) vertical) 0 one_pos (show (0 : ℝ) < 3 / 32 by norm_num)
  rw [one_smul, zero_smul, add_zero] at h4
  rw [e2, e3, comp_apply, h4, ← h3, ← h3, coreField_circle]

/-- The loop that is cut off a curl becomes the last loop. -/
theorem mk_layLoop_first
    (h0 : IsSurfaceTangle F Qin Qout (layLoop J ψ bump (squareLoop 1 0 0) L))
    (h1 : IsSurfaceTangle F Qin Qout (layLoop J ψ bump (squareLoop 0 0 1) L)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have hgerm : ∀ {a b c : ℝ}, IsLoopWeight a b c →
      IsStripOn 0 bump (fun _ : Fin 1 => squareLoop a b c) := fun h =>
    isStripOn_bump_squareLoop h zero_le_one fun s hs =>
      ⟨hs.trans zero_le_one, Or.inl (abs_nonpos_iff.1 hs)⟩
  have h2 := hA.isSurfaceTangle_layLoop (hgerm (a := 0) (b := 1) (c := 0)
    ⟨le_rfl, zero_le_one, le_rfl, by norm_num, Or.inl rfl⟩)
  have h3 := hA.mk_layLoop_eq (b := fun u => squareLoop (1 - u) u 0)
    (contDiff_squareLoop (α := fun u => 1 - u) (β := fun u => u) (γ := fun _ => 0)
      (contDiff_const.sub contDiff_id) contDiff_id contDiff_const)
    (fun u hu => hgerm ⟨by linarith [hu.2], hu.1, le_rfl, by ring, Or.inr rfl⟩)
    (by simpa using h0) (by simpa using h2)
  have h4 := hA.mk_layLoop_eq (b := fun u => squareLoop 0 (1 - u) u)
    (contDiff_squareLoop (α := fun _ => 0) (β := fun u => 1 - u) (γ := fun u => u)
      contDiff_const (contDiff_const.sub contDiff_id) contDiff_id)
    (fun u hu => hgerm ⟨le_rfl, by linarith [hu.2], hu.1, by ring, Or.inl rfl⟩)
    (by simpa using h2) (by simpa using h1)
  simp only [sub_zero, sub_self] at h3 h4
  exact h3.trans h4

end IsAxisCube

end RefinedNotions.CrossingCurl
