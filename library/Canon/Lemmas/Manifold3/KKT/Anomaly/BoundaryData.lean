/-
The boundary data of a change of framing and its transgression.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.AlignedFrame
import Canon.Lemmas.Manifold3.KKT.Anomaly.TriangularSplit
import Canon.Lemmas.Manifold3.KKT.Families.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Family
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The boundary data of a change of framing

Let `r x` be the rows of a change of frame with positive determinant, standard near `e 0`.  In the
first third of the parameter the rotation factor is switched on through its connection, in the
last third the triangular factor through the segment to it.  The boundary data is the solid angle
of the direction plus the exterior derivative of a one-form built from the one-form of moving
frames; it is closed, odd and basic in the direction.

## Main definitions

* `Manifold3.KKT.framingPrimitive`: the one-form.
* `Manifold3.KKT.framingData`: the boundary data.

## Main results

* `Manifold3.KKT.framingData_eq`: the data as solid angle plus exterior derivative.
* `Manifold3.KKT.isBoundaryData_framingData`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The time of the rotation. -/
def turningTime (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u)

/-- The time of the triangular factor. -/
def triangularTime (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - 2)

theorem turningTime_of_le {u : ℝ} (hu : u ≤ 0) : turningTime u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem turningTime_of_ge {u : ℝ} (hu : 1 / 3 ≤ u) : turningTime u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem triangularTime_of_le {u : ℝ} (hu : u ≤ 2 / 3) : triangularTime u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem triangularTime_of_ge {u : ℝ} (hu : 1 ≤ u) : triangularTime u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_turningTime : ContDiff ℝ ∞ turningTime :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem contDiff_triangularTime : ContDiff ℝ ∞ triangularTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem triangularTime_mem (u : ℝ) : triangularTime u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable (r : M → Fin 3 → R3)

/-- The moved direction. -/
def movedDirection (q : ℝ × (M × R3)) : R3 :=
  segmentPreimage (r q.2.1) (triangularTime q.1) q.2.2

/-- The place in the space of frames for the rotation. -/
def turningPoint (q : ℝ × (M × R3)) : FrameSpace :=
  (turningTime q.1, movedDirection r q, rowFrame (r q.2.1))

/-- The place in the space of frames for the rotation from the direction to the moved one. -/
def alignPoint (q : ℝ × (M × R3)) : FrameSpace :=
  (1, q.2.2, alignedFrame q.2.2 (movedDirection r q))

/-- The primitive. -/
def framingPrimitive : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (turningPoint r) rotationForm +
    Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (alignPoint r) rotationForm

/-- The boundary data. -/
def framingData : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  directionForm +
    (Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (turningPoint r)
        (Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm) +
      Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (alignPoint r)
        (Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem movedDirection_of_le {u : ℝ} (hu : u ≤ 2 / 3) (x : M) (d : R3) :
    movedDirection r (u, x, d) = d := by
  rw [movedDirection, triangularTime_of_le hu, segmentPreimage_zero]

variable {r} (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))

include hdet

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem movedDirection_ne_zero {q : ℝ × (M × R3)} (hq : q.2.2 ≠ 0) : movedDirection r q ≠ 0 :=
  segmentPreimage_ne_zero (hdet _) (triangularTime_mem _) hq

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem midVector_movedDirection_ne_zero {q : ℝ × (M × R3)} (hq : q.2.2 ≠ 0) :
    midVector q.2.2 (movedDirection r q) ≠ 0 :=
  midVector_ne_zero hq (movedDirection_ne_zero hdet hq)
    fun c hc => segmentPreimage_ne_neg (hdet _) (triangularTime_mem _) hq c hc

variable (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hr

/-- The three maps are smooth at the directions that do not vanish. -/
theorem contMDiffAt_points {q : ℝ × (M × R3)} (hq : q ∈ directionsSet) :
    ContMDiffAt familyModel 𝓘(ℝ, R3) ∞ (movedDirection r) q ∧
      ContMDiffAt familyModel 𝓘(ℝ, FrameSpace) ∞ (turningPoint r) q ∧
      ContMDiffAt familyModel 𝓘(ℝ, FrameSpace) ∞ (alignPoint r) q := by
  have hw : ContMDiffAt familyModel 𝓘(ℝ, ℝ × R3 × (Fin 3 → R3)) ∞
      (fun z : ℝ × (M × R3) => (z.1, z.2.2, r z.2.1)) q :=
    (contMDiff_fst.prodMk_space ((contMDiff_snd.comp contMDiff_snd).prodMk_space
      (hr.comp (contMDiff_fst.comp contMDiff_snd)))) q
  have hz := movedDirection_ne_zero hdet hq
  have hm := midVector_movedDirection_ne_zero hdet hq
  set w₀ : ℝ × R3 × (Fin 3 → R3) := (q.1, q.2.2, r q.2.1)
  obtain ⟨hrow, hseg⟩ := contDiffAt_rowFrame_segmentPreimage (x := w₀)
    (ρ := fun w => w.2.2) (t := fun w => triangularTime w.1) (D := fun w => w.2.1)
    (contDiff_snd.comp contDiff_snd).contDiffAt
    (contDiff_triangularTime.comp contDiff_fst).contDiffAt
    (contDiff_fst.comp contDiff_snd).contDiffAt (hdet _) (triangularTime_mem _)
  refine ⟨ContDiffAt.comp_contMDiffAt
    (g := fun w : ℝ × R3 × (Fin 3 → R3) => segmentPreimage w.2.2 (triangularTime w.1) w.2.1)
    (x := q) hseg hw, ?_, ?_⟩
  · exact (((contDiff_turningTime.comp contDiff_fst).contDiffAt (x := w₀)).prodMk
      (hseg.prodMk hrow)).comp_contMDiffAt (x := q) hw
  · have hd : ContDiffAt ℝ ∞ (fun w : ℝ × R3 × (Fin 3 → R3) => w.2.1) w₀ :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    exact ContDiffAt.comp_contMDiffAt
      (g := fun w : ℝ × R3 × (Fin 3 → R3) => (((1 : ℝ), w.2.1,
        alignedFrame w.2.1 (segmentPreimage w.2.2 (triangularTime w.1) w.2.1)) : FrameSpace))
      (x := q) ((contDiffAt_const (c := (1 : ℝ))).prodMk (hd.prodMk
        (contDiffAt_alignedFrame hd hseg hq hz hm))) hw

omit hr [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The maps keep the direction away from zero. -/
theorem mapsTo_points :
    MapsTo (turningPoint r) directionsSet {z | z.2.1 ≠ 0} ∧
      MapsTo (alignPoint r) (directionsSet : Set (ℝ × (M × R3))) {z | z.2.1 ≠ 0} :=
  ⟨fun _ hq => movedDirection_ne_zero hdet hq, fun _ hq => hq⟩

omit hdet hr

theorem isSmoothFormOn_rotationForm :
    IsSmoothFormOn 𝓘(ℝ, FrameSpace) {z : FrameSpace | z.2.1 ≠ 0} rotationForm := by
  intro z hz
  erw [formInChart_modelSpace]
  show ContDiffWithinAt ℝ ∞ (fun w => rotationForm w) _ _
  rw [extChartAt_modelSpace_apply]
  exact (contDiffOn_rotationForm.contDiffAt ((isOpen_ne.preimage
      (continuous_fst.comp continuous_snd)).mem_nhds hz)).contDiffWithinAt

variable [IsManifold (𝓡 3) ∞ M]

include hdet hr

theorem isSmoothFormOn_framingPrimitive :
    IsSmoothFormOn familyModel directionsSet (framingPrimitive r) := by
  obtain ⟨h1, h2⟩ := mapsTo_points hdet
  exact (isSmoothFormOn_rotationForm.pullback isOpen_directionsSet
    (fun q hq => (contMDiffAt_points hdet hr hq).2.1) h1).add
    (isSmoothFormOn_rotationForm.pullback isOpen_directionsSet
      (fun q hq => (contMDiffAt_points hdet hr hq).2.2) h2)

/-- The data is the solid angle of the direction plus the exterior derivative of the primitive. -/
theorem framingData_eq {q : ℝ × (M × R3)} (hq : q ∈ directionsSet) :
    framingData r q = directionForm q + Manifold.extDeriv familyModel (framingPrimitive r) q := by
  obtain ⟨h1, h2⟩ := mapsTo_points hdet
  have e1 := fun x hx => (contMDiffAt_points hdet hr (q := x) hx).2.1
  have e2 := fun x hx => (contMDiffAt_points hdet hr (q := x) hx).2.2
  rw [framingPrimitive, IsSmoothFormOn.extDeriv_add
    (isSmoothFormOn_rotationForm.pullback isOpen_directionsSet e1 h1)
    (isSmoothFormOn_rotationForm.pullback isOpen_directionsSet e2 h2) hq,
    isSmoothFormOn_rotationForm.extDeriv_pullback isOpen_directionsSet e1 h1 hq,
    isSmoothFormOn_rotationForm.extDeriv_pullback isOpen_directionsSet e2 h2 hq]
  rfl


theorem isSmoothFormOn_framingData :
    IsSmoothFormOn familyModel directionsSet (framingData r) :=
  (isSmoothFormOn_directionForm.add
    ((isSmoothFormOn_framingPrimitive hdet hr).extDeriv isOpen_directionsSet)).congr
      isOpen_directionsSet fun _ hq => framingData_eq hdet hr hq

/-- The data is closed. -/
theorem extDeriv_framingData {q : ℝ × (M × R3)} (hq : q ∈ directionsSet) :
    Manifold.extDeriv familyModel (framingData r) q = 0 := by
  have hd := isSmoothFormOn_framingPrimitive hdet hr
  rw [extDeriv_congr_of_eqOn isOpen_directionsSet
    (η' := directionForm + Manifold.extDeriv familyModel (framingPrimitive r))
    (fun y hy => framingData_eq hdet hr hy) hq,
    isSmoothFormOn_directionForm.extDeriv_add (hd.extDeriv isOpen_directionsSet) hq,
    extDeriv_extDeriv_apply isOpen_directionsSet hd hq, add_zero, extDeriv_directionForm hq]

/-- Near a point with standard rows the data is the solid angle of the direction and the
primitive vanishes. -/
theorem framingData_eq_directionForm {q : ℝ × (M × R3)} (hq : q ∈ directionsSet)
    (hstd : ∀ᶠ y in 𝓝 q.2.1, r y = fun i => EuclideanSpace.single i 1) :
    framingPrimitive r q = 0 ∧ framingData r q = directionForm q := by
  have hev : ∀ᶠ z in 𝓝 q, z ∈ directionsSet ∧ r z.2.1 = fun i => EuclideanSpace.single i 1 :=
    Filter.Eventually.and (p := fun z => z ∈ directionsSet) (isOpen_directionsSet.mem_nhds hq)
      ((continuous_fst.comp continuous_snd).continuousAt.eventually hstd)
  have hzero : ∀ z : ℝ × (M × R3), (∀ᶠ w in 𝓝 z, w ∈ directionsSet ∧
      r w.2.1 = fun i => EuclideanSpace.single i 1) → framingPrimitive r z = 0 := by
    intro z hz
    have hconst : ∀ (f : ℝ × (M × R3) → FrameSpace), ContMDiffAt familyModel 𝓘(ℝ, FrameSpace) ∞ f z →
        (∀ᶠ w in 𝓝 z, (f w).2.2 = fun i => EuclideanSpace.single i 1) → ∀ V,
          Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) f rotationForm z V = 0 := by
      intro f hf hev V
      have hcomp : mfderiv familyModel 𝓘(ℝ, Fin 3 → R3) (fun w => (f w).2.2) z =
          frameVelocity.comp (mfderiv familyModel 𝓘(ℝ, FrameSpace) f z) :=
        ((frameVelocity.hasFDerivAt (x := f z)).hasMFDerivAt.comp z
          (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have h0 : mfderiv familyModel 𝓘(ℝ, Fin 3 → R3) (fun w => (f w).2.2) z = 0 := by
        rw [Filter.EventuallyEq.mfderiv_eq (f₁ := fun w => (f w).2.2)
          (f := fun _ => fun i => EuclideanSpace.single i (1 : ℝ)) hev]
        exact mfderiv_const
      show rotationForm (f z) (fun i => mfderiv familyModel 𝓘(ℝ, FrameSpace) f z (V i)) = 0
      refine (rotationForm_apply (f z) _).trans ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (mfderiv familyModel 𝓘(ℝ, FrameSpace) f z (V 0) : FrameSpace).2.2 = 0 :=
        (DFunLike.congr_fun (hcomp.symm.trans h0) (V 0) :)
      rw [h1]
      simp
    obtain ⟨-, ht, ha⟩ := contMDiffAt_points hdet hr hz.self_of_nhds.1
    refine ContinuousAlternatingMap.ext fun V => ?_
    show Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (turningPoint r) rotationForm z V +
      Manifold.pullback familyModel 𝓘(ℝ, FrameSpace) (alignPoint r) rotationForm z V = 0
    rw [hconst _ ht ?_, hconst _ ha ?_, add_zero]
    · filter_upwards [hz] with w hw
      show alignedFrame w.2.2 (segmentPreimage (r w.2.1) _ w.2.2) = _
      rw [hw.2, segmentPreimage_standard]
      exact funext (alignedFrame_self hw.1)
    · filter_upwards [hz] with w hw
      show rowFrame (r w.2.1) = _
      rw [hw.2, rowFrame_standard]
  refine ⟨hzero q hev, ?_⟩
  rw [framingData_eq hdet hr hq,
    extDeriv_congr_of_eventuallyEq (η' := 0) (hev.eventually_nhds.mono hzero)]
  have : Manifold.extDeriv familyModel
      (0 : (z : ℝ × (M × R3)) → TangentSpace familyModel z [⋀^Fin 1]→L[ℝ] ℝ) q = 0 := by
    simpa using congrFun (Manifold.extDeriv_smul (I := familyModel) 0
      (0 : (z : ℝ × (M × R3)) → TangentSpace familyModel z [⋀^Fin 1]→L[ℝ] ℝ)) q
  rw [this, add_zero]

end Manifold3.KKT

end
