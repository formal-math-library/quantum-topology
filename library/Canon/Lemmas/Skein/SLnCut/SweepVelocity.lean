import Canon.Lemmas.Skein.SLnCut.SweepBend

/-!
# The levels of a window and velocities there

The points of a compact set on the levels `|x| ≤ d` of a window stay away from the rim of the
window for small `d`.  Velocities of framed curves are read in the coordinates of the window, and
a small shift along a field changes them by the differential of the field.

## Main definitions

* `Skein.SLnCut.InLevels ψ U d p`: the point `p` lies in the window at a level `|x| ≤ d`.
* `Skein.SLnCut.curveCoord ψ F s t`: the velocity in coordinates.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_margin`: the margin.
* `Skein.SLnCut.IsSweepWindow.eventually_inLevels`, `Skein.SLnCut.IsSweepWindow.curveCoord_moved`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The point `p` lies in the window `U` at a level `|x| ≤ d`. -/
def InLevels (ψ : Coords → S × ℝ) (U : Set Coords) (d : ℝ) (p : S × ℝ) : Prop :=
  p ∈ ψ '' U ∧ |fibreInv ψ p 0| ≤ d

omit [TopologicalSpace S] in
/-- Lower levels are among the higher ones. -/
theorem InLevels.mono {ψ : Coords → S × ℝ} {U : Set Coords} {d d' : ℝ} {p : S × ℝ}
    (h : InLevels ψ U d p) (hd : d ≤ d') : InLevels ψ U d' p :=
  ⟨h.1, h.2.trans hd⟩

/-- The velocity of a framed curve in the coordinates of the chart `ψ`. -/
def curveCoord (ψ : Coords → S × ℝ) (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ)
    (t : ℝ) : Coords :=
  fibreCoord ψ (F t).proj (curveVelocity F s t)

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ech ψ χ U K)
include hw

/-- **The margin.**  For small `d` the points of `K` at the levels `|x| ≤ d` over the support of
the damping lie in the window. -/
theorem exists_margin [T2Space S] :
    ∃ d > 0, ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U := by
  have hF := hw.isWallChart.isFibreChart
  set M : Set Coords := (tsupport χ ∩ ψ ⁻¹' K) \ U
  have hM : IsCompact M := (hw.hasCompactSupport.isCompact.inter_right
    (hw.isCompact.isClosed.preimage hF.contMDiff.continuous)).diff hw.isOpen
  have h0 : (0 : ℝ) ∉ (fun q : Coords => |q 0|) '' M := by
    rintro ⟨q, ⟨⟨-, hqK⟩, hqU⟩, hq⟩
    have hA : (ψ q).1 ∈ A := by
      rw [hw.isWallChart.mem_wall_iff _ (hF.proj_mem_source _), hF.chart_proj]
      simpa using abs_eq_zero.1 hq
    obtain ⟨q', hq', hqq⟩ := hw.mem_image _ hqK hA
    exact hqU (hF.injective hqq ▸ hq')
  have hcl : IsClosed ((fun q : Coords => |q 0|) '' M) :=
    (hM.image ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs)).isClosed
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds h0)
  refine ⟨d / 2, half_pos hd, fun q hq hqK hq0 => by_contra fun hqU => ?_⟩
  exact hball (show |q 0| ∈ Metric.ball (0 : ℝ) d by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]; linarith) ⟨q, ⟨⟨hq, hqK⟩, hqU⟩, rfl⟩

/-- For small `v` the shifted points of `K` at the levels `|x| ≤ d'` come from points at the
levels `|x| ≤ d` by adding `v • G` in coordinates. -/
theorem eventually_inLevels {G : Coords → Coords} (hG : ContDiff ℝ ∞ G) {d d' : ℝ} (hd : d' < d)
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ K, InLevels ψ U d' (sweepShift ψ χ G v p) →
      InLevels ψ U d p ∧
        fibreInv ψ (sweepShift ψ χ G v p) = fibreInv ψ p + v • G (fibreInv ψ p) := by
  have hF := hw.isWallChart.isFibreChart
  filter_upwards [hw.eventually_exists_preimage hG hd hmargin] with v hv p hp hp'
  obtain ⟨⟨q', hq', hqp⟩, h0⟩ := hp'
  rw [← hqp, hF.fibreInv_apply] at h0
  obtain ⟨q, hq, rfl, hq0, rfl⟩ := hv p hp q' hq' hqp.symm h0
  refine ⟨⟨⟨q, hq, rfl⟩, by rw [hF.fibreInv_apply]; exact hq0⟩, ?_⟩
  rw [← hqp, hF.fibreInv_apply, hF.fibreInv_apply]

variable {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ}

/-- The velocity in coordinates is the derivative of the coordinates. -/
theorem hasDerivWithinAt_curveCoord (hF : IsFramedCurve F s) (ht : t ∈ s)
    (hr : (F t).proj ∈ range ψ) :
    HasDerivWithinAt (fun r => fibreInv ψ (F r).proj) (curveCoord ψ F s t) s t :=
  hasDerivWithinAt_fibreInv hw.isWallChart.isFibreChart
    ((hF.1 t ht).mdifferentiableWithinAt (by simp)) hr

/-- The derivative of `x` along a framed curve is the first coordinate of the velocity. -/
theorem derivWithin_coordX (hF : IsFramedCurve F s) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hr : (F t).proj ∈ range ψ) : derivWithin (coordX ψ F) s t = curveCoord ψ F s t 0 :=
  (HasFDerivAt.comp_hasDerivWithinAt t
    ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt)
    (hw.hasDerivWithinAt_curveCoord hF ht hr)).derivWithin (hs t ht)

/-- The derivative of `x` at a time inside is the first coordinate of the velocity. -/
theorem deriv_coordX (hF : IsFramedCurve F s) (hs : s ∈ 𝓝 t) (hr : (F t).proj ∈ range ψ) :
    deriv (coordX ψ F) t = curveCoord ψ F s t 0 :=
  ((HasFDerivAt.comp_hasDerivWithinAt t
    ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt)
    (hw.hasDerivWithinAt_curveCoord hF (mem_of_mem_nhds hs) hr)).hasDerivAt hs).deriv

/-- A framed curve does not stop, in coordinates. -/
theorem curveCoord_ne_zero (hF : IsFramedCurve F s) (ht : t ∈ s) (hr : (F t).proj ∈ range ψ) :
    curveCoord ψ F s t ≠ 0 := fun h0 => by
  have h := (linearIndependent_fibreCoord_iff hw.isWallChart.isFibreChart hr).2 (hF.2.2 t ht)
  exact h.ne_zero 0 h0

/-- The velocity in coordinates is continuous along a framed curve. -/
theorem continuousWithinAt_curveCoord (hF : IsFramedCurve F s) (hs : UniqueDiffOn ℝ s)
    (ht : t ∈ s) (hr : (F t).proj ∈ range ψ) : ContinuousWithinAt (curveCoord ψ F s) s t :=
  continuousWithinAt_fibreCoord hw.isWallChart.isFibreChart (P := fun r => (F r).proj)
    (g := fun r => curveVelocity F s r)
    (((continuousOn_curveVelocity_family (F := fun _ => F) hs
      (hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hr =>
        ⟨mem_univ (0 : ℝ), hr⟩) t ht) hr

variable [T2Space S] {G : Coords → Coords}

omit [T2Space S] in
/-- Near a time at which a curve is in the window the coordinates of the shifted curve are those
of the curve plus the displacement. -/
theorem fibreInv_moved (v : ℝ) {κ : Type*} {F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {k : κ} (hF : IsFramedCurve (F k) s) (ht : t ∈ s) (hU : (F k t).proj ∈ ψ '' U) :
    (fun r => fibreInv ψ (moved (sweepShift ψ χ G v) F k r).proj) =ᶠ[𝓝[s] t]
      fun r => fibreInv ψ (F k r).proj + v • G (fibreInv ψ (F k r).proj) :=
  hw.fibreInv_sweepShift v (hF.1.continuousOn t ht) hU

/-- In the window a shift changes velocities by the differential of its field. -/
theorem curveCoord_moved (hG : ContDiff ℝ ∞ G) (v : ℝ) {κ : Type*}
    {F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {k : κ} (hF : IsFramedCurve (F k) s)
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (hU : (F k t).proj ∈ ψ '' U) :
    curveCoord ψ (moved (sweepShift ψ χ G v) F k) s t =
      curveCoord ψ (F k) s t +
        v • fderiv ℝ G (fibreInv ψ (F k t).proj) (curveCoord ψ (F k) s t) := by
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun r => (moved (sweepShift ψ χ G v) F k r).proj) s t :=
    ((contMDiffOn_moved_curve (hw.contMDiff_sweepShift hG) hF (r := fun _ => v)
      contDiff_const).1 t ht).mdifferentiableWithinAt (by simp)
  obtain ⟨q, hq, hqt⟩ := hU
  have hr : (moved (sweepShift ψ χ G v) F k t).proj ∈ range ψ := by
    refine ⟨q + (v * χ q) • G q, ?_⟩
    show _ = sweepShift ψ χ G v (F k t).proj
    rw [← hqt, hw.sweepShift_apply]
  refine (hs t ht).eq_deriv _
    (hasDerivWithinAt_fibreInv hw.isWallChart.isFibreChart hmd hr) ?_
  have hd := hw.hasDerivWithinAt_curveCoord hF ht (⟨q, hqt⟩ : (F k t).proj ∈ range ψ)
  exact (hd.add ((((hG.differentiable (by simp) _).hasFDerivAt).comp_hasDerivWithinAt t
    hd).const_smul v)).congr_of_eventuallyEq_of_mem (hw.fibreInv_moved v hF ht ⟨q, hq, hqt⟩) ht

/-- In the window a shift changes framings by the differential of its field. -/
theorem fibreCoord_moved (hG : ContDiff ℝ ∞ G) (v : ℝ) {κ : Type*}
    (F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (k : κ) (t : ℝ)
    (hU : (F k t).proj ∈ ψ '' U) :
    fibreCoord ψ (moved (sweepShift ψ χ G v) F k t).proj (moved (sweepShift ψ χ G v) F k t).2 =
      fibreCoord ψ (F k t).proj (F k t).2 +
        v • fderiv ℝ G (fibreInv ψ (F k t).proj) (fibreCoord ψ (F k t).proj (F k t).2) := by
  obtain ⟨q, hq, hqt⟩ := hU
  show fibreCoord ψ (sweepShift ψ χ G v (F k t).proj)
    (mfderiv _ _ (sweepShift ψ χ G v) (F k t).proj _) = _
  rw [← hqt, hw.isWallChart.isFibreChart.fibreInv_apply]
  exact hw.fibreCoord_tangentMap_sweepShift hG v hq _

end IsSweepWindow

end Skein.SLnCut
