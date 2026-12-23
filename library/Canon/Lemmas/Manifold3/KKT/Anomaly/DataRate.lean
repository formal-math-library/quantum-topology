/-
The rate of the boundary data of a change of framing while the rotation is switched on.
-/
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Canon.Lemmas.Manifold.WedgeAt
import Canon.Lemmas.Manifold3.KKT.Anomaly.AxisCube
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.EndValue

/-!
# The rate while the rotation is switched on

In the first two thirds of the parameter the triangular factor is not yet switched on, so the data
of an edge is the transgressed form of the connection `φ a`, for the time `φ` of the rotation and
the axial vector `a` of the rotation factor.  Its curvature is `φ' du ∧ a + (φ² - φ) a × a`, so the
integral over the screens is a function of the parameter, of integral `-4`, times the coefficient
of the graph times the determinant of `a`.

## Main definitions

* `Manifold3.KKT.turningRate`: the function of the parameter.

## Main results

* `Manifold3.KKT.diagonalValue_framingData_turning`: the rate.
* `Manifold3.KKT.integral_turningRate`: the function has integral `-4`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The function of the parameter. -/
def turningRate (t : ℝ) : ℝ :=
  24 * deriv turningTime t * (turningTime t ^ 2 - turningTime t)

theorem turningRate_of_ge {t : ℝ} (ht : 1 / 3 ≤ t) : turningRate t = 0 := by
  simp [turningRate, turningTime_of_ge ht]

theorem continuous_turningRate : Continuous turningRate :=
  (continuous_const.mul (contDiff_turningTime.continuous_deriv (by simp))).mul
    ((contDiff_turningTime.continuous.pow 2).sub contDiff_turningTime.continuous)

theorem integral_turningRate : ∫ t in (0 : ℝ)..1, turningRate t = -4 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => 8 * turningTime t ^ 3 - 12 * turningTime t ^ 2) (turningRate t) t := by
    intro t _
    have h := ((contDiff_turningTime.differentiable (by simp)) t).hasDerivAt
    refine (((h.fun_pow 3).const_mul 8).sub ((h.fun_pow 2).const_mul 12)).congr_deriv ?_
    simp only [turningRate]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_turningRate.intervalIntegrable 0 1), turningTime_of_le le_rfl,
    turningTime_of_ge (by norm_num : (1 : ℝ) / 3 ≤ 1)]
  norm_num

/-- The velocities of a map to the frames. -/
def mapVelocity (h : M → Fin 3 → R3) (x : M) : R3 →L[ℝ] Fin 3 → R3 :=
  mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x

/-- The axial vector of a map to the frames. -/
def mapAxis (h : M → Fin 3 → R3) (x : M) : R3 →L[ℝ] R3 :=
  (frameAxis (h x)).comp (mapVelocity h x)

variable (r : M → Fin 3 → R3)

/-- The connection of the data while the rotation is switched on. -/
def turningConnection (t : ℝ) (x : M) : ℝ × R3 →ₗ[ℝ] R3 :=
  turningTime t • (mapAxis (fun y => rowFrame (r y)) x).toLinearMap.comp (LinearMap.snd ℝ ℝ R3)

/-- The exterior derivative of the connection. -/
def turningDifferential (t : ℝ) (x : M) (i : Fin 3) : ℝ × R3 →ₗ[ℝ] ℝ × R3 →ₗ[ℝ] ℝ :=
  let a : ℝ × R3 →ₗ[ℝ] R3 :=
    (mapAxis (fun y => rowFrame (r y)) x).toLinearMap.comp (LinearMap.snd ℝ ℝ R3)
  let π : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  deriv turningTime t •
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ R3) (π.comp a) -
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ R3) (π.comp a)).flip) -
    turningTime t • (cross.compl₁₂ a a).compr₂ π

theorem turningDifferential_apply (t : ℝ) (x : M) (i : Fin 3) (X Z : ℝ × R3) :
    turningDifferential r t x i X Z =
      deriv turningTime t * (X.1 * mapAxis (fun y => rowFrame (r y)) x Z.2 i -
          Z.1 * mapAxis (fun y => rowFrame (r y)) x X.2 i) -
        turningTime t * cross (mapAxis (fun y => rowFrame (r y)) x X.2)
          (mapAxis (fun y => rowFrame (r y)) x Z.2) i := by
  simp [turningDifferential]

/-- The curvature is `φ' du ∧ a + (φ² - φ) a × a`. -/
theorem curvature_turning (t : ℝ) (x : M) (i : Fin 3) (X Z : ℝ × R3) :
    curvature (turningConnection r t x) (turningDifferential r t x) i X Z =
      deriv turningTime t * (X.1 * mapAxis (fun y => rowFrame (r y)) x Z.2 i -
          Z.1 * mapAxis (fun y => rowFrame (r y)) x X.2 i) +
        (turningTime t ^ 2 - turningTime t) * cross (mapAxis (fun y => rowFrame (r y)) x X.2)
          (mapAxis (fun y => rowFrame (r y)) x Z.2) i := by
  rw [curvature_apply, turningDifferential_apply]
  simp [turningConnection]
  ring

/-- The sum of the squares of the curvature on the parameter and three directions. -/
theorem sum_fourValue_turning (t : ℝ) (x : M) (v : Fin 3 → R3) :
    ∑ i, fourValue (curvature (turningConnection r t x) (turningDifferential r t x) i)
        (curvature (turningConnection r t x) (turningDifferential r t x) i) (rateDirections v) =
      turningRate t * tripleDet (mapAxis (fun y => rowFrame (r y)) x (v 0))
        (mapAxis (fun y => rowFrame (r y)) x (v 1)) (mapAxis (fun y => rowFrame (r y)) x (v 2)) := by
  have key : ∀ α : ℝ × R3 →ₗ[ℝ] ℝ × R3 →ₗ[ℝ] ℝ, (∀ X Z, α Z X = -α X Z) → ∀ Y : Fin 4 → ℝ × R3,
      fourValue α α Y = 8 * (α (Y 0) (Y 1) * α (Y 2) (Y 3) - α (Y 0) (Y 2) * α (Y 1) (Y 3) +
        α (Y 0) (Y 3) * α (Y 1) (Y 2)) := by
    intro α h Y
    have key := Manifold.sum_perm_four fun p : Fin 4 → Fin 4 =>
      ((α (Y (p 0)) (Y (p 1)) * α (Y (p 2)) (Y (p 3)) : ℝ) : ℂ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons, h (Y 0) (Y 1), h (Y 0) (Y 2), h (Y 0) (Y 3),
      h (Y 1) (Y 2), h (Y 1) (Y 3), h (Y 2) (Y 3)] at key
    norm_cast at key
    rw [fourValue, key]
    ring
  rw [Finset.sum_congr rfl fun i _ => key _ (fun X Z => by
    rw [curvature_turning, curvature_turning]
    fin_cases i <;> simp [cross_apply] <;> ring) (rateDirections v)]
  simp only [curvature_turning, Fin.sum_univ_three, turningRate,
    show rateDirections v 0 = (1, 0) from rfl, show rateDirections v 1 = (0, v 0) from rfl,
    show rateDirections v 2 = (0, v 1) from rfl, show rateDirections v 3 = (0, v 2) from rfl]
  simp [cross_apply, tripleDet]
  ring

variable {r} (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hdet hr

theorem mdifferentiableAt_rowFrame (x : M) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → R3) (fun y => rowFrame (r y)) x :=
  ((contDiffAt_rowFrame_segmentPreimage (x := r x) (ρ := id) (t := fun _ => 0) (D := fun _ => 0)
    contDiffAt_id contDiffAt_const contDiffAt_const (hdet x)
      (left_mem_Icc.2 zero_le_one)).1.comp_contMDiffAt (x := x) (hr x)).mdifferentiableAt (by simp)

/-- The motion of the two maps before the triangular factor is switched on. -/
theorem frameMotion_of_lt {t : ℝ} (ht : t < 2 / 3) {x : M} {d : R3} (hd : d ≠ 0)
    (X : ℝ × (R3 × R3)) :
    frameMotion (turningPoint r) (t, x, d) X =
        (deriv turningTime t * X.1, X.2.2, mapVelocity (fun y => rowFrame (r y)) x X.2.1) ∧
      (frameMotion (alignPoint r) (t, x, d) X).2.2 = 0 := by
  set q : ℝ × (M × R3) := (t, x, d)
  obtain ⟨-, hT, hA⟩ := contMDiffAt_points hdet hr (q := q) hd
  have hT' := hT.mdifferentiableAt (by simp)
  have hev : ∀ᶠ w in 𝓝 q, w.1 < 2 / 3 ∧ w ∈ directionsSet :=
    Filter.Eventually.and ((isOpen_Iio.preimage continuous_fst).mem_nhds ht)
      (isOpen_directionsSet.mem_nhds hd)
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h := frameMotion_comp (φ := fun z : FrameSpace => z.1) differentiableAt_fst hT' X
      rw [fderiv_fst] at h
      refine h.symm.trans ?_
      have hc : HasMFDerivAt familyModel 𝓘(ℝ, ℝ) (turningTime ∘ Prod.fst) q
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv turningTime t)).comp
            (ContinuousLinearMap.fst ℝ ℝ (R3 × R3))) :=
        ((contDiff_turningTime.differentiable (by simp) t).hasDerivAt.hasFDerivAt).hasMFDerivAt.comp
          q (hasMFDerivAt_fst q)
      refine (congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] ℝ => L X) hc.mfderiv).trans ?_
      show X.1 • deriv turningTime t = _
      rw [smul_eq_mul, mul_comm]
    · have h := frameMotion_comp framePoint.differentiableAt hT' X
      rw [framePoint.fderiv] at h
      refine h.symm.trans ?_
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := framePoint ∘ turningPoint r)
        (f := fun w : ℝ × (M × R3) => w.2.2)
        (hev.mono fun w hw => movedDirection_of_le r hw.1.le w.2.1 w.2.2)]
      exact congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] R3 => L X) (mfderiv_direction q)
    · have h := frameMotion_comp frameVelocity.differentiableAt hT' X
      rw [frameVelocity.fderiv] at h
      refine h.symm.trans ?_
      have hp : HasMFDerivAt familyModel (𝓡 3) (fun w : ℝ × (M × R3) => w.2.1) q
          ((ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.snd ℝ ℝ (R3 × R3))) :=
        (hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)
      exact congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] Fin 3 → R3 => L X)
        (((mdifferentiableAt_rowFrame hdet hr x).hasMFDerivAt).comp q hp).mfderiv
  · have h := frameMotion_comp frameVelocity.differentiableAt (hA.mdifferentiableAt (by simp)) X
    rw [frameVelocity.fderiv, Filter.EventuallyEq.mfderiv_eq (f₁ := frameVelocity ∘ alignPoint r)
      (f := fun _ => fun i => EuclideanSpace.single i (1 : ℝ)) (hev.mono fun w hw => by
        show alignedFrame w.2.2 (movedDirection r w) = _
        rw [show movedDirection r w = w.2.2 from movedDirection_of_le r hw.1.le w.2.1 w.2.2]
        exact funext (alignedFrame_self hw.2)), mfderiv_const] at h
    exact h.symm

/-- The data before the triangular factor is switched on. -/
theorem framingData_of_lt {t : ℝ} (ht : t < 2 / 3) {x : M} {d : R3} (hd : d ≠ 0)
    (X Z : ℝ × (R3 × R3)) :
    framingData r (t, x, d) ![X, Z] = solidAngleForm d ![X.2.2, Z.2.2] +
      anomalyConstant * ((∑ i, d i / ‖d‖ * turningDifferential r t x i (X.1, X.2.1) (Z.1, Z.2.1)) +
        (⟪directionDeriv d X.2.2, turningConnection r t x (Z.1, Z.2.1)⟫ -
          ⟪turningConnection r t x (X.1, X.2.1), directionDeriv d Z.2.2⟫)) := by
  obtain ⟨hX, hX'⟩ := frameMotion_of_lt hdet hr ht (x := x) hd X
  obtain ⟨hZ, hZ'⟩ := frameMotion_of_lt hdet hr ht (x := x) hd Z
  have hframe : ∀ Y : ℝ × (R3 × R3),
      IsFrameVelocity (rowFrame (r x)) (mapVelocity (fun y => rowFrame (r y)) x Y.2.1) := fun Y =>
    isFrameVelocity_mfderiv (h := fun y => rowFrame (r y)) (fun y => isFrame_rowFrame (hdet y))
      (mdifferentiableAt_rowFrame hdet hr x) Y.2.1
  have hT : turningPoint r (t, x, d) = (turningTime t, d, rowFrame (r x)) := by
    rw [turningPoint, movedDirection_of_le r ht.le]
  have hzero : Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm (alignPoint r (t, x, d))
      ![frameMotion (alignPoint r) (t, x, d) X, frameMotion (alignPoint r) (t, x, d) Z] = 0 := by
    rw [extDeriv_rotationForm_apply ((mapsTo_points hdet).2 (show (t, x, d) ∈ directionsSet from hd))]
    simp only [hX', hZ', Pi.zero_apply, inner_zero_right, mul_zero, sub_self, add_zero,
      Finset.sum_const_zero]
  have hdiff : ∀ i, axisDifferential (turningTime t, d, rowFrame (r x)) i
      (deriv turningTime t * X.1, X.2.2, mapVelocity (fun y => rowFrame (r y)) x X.2.1)
      (deriv turningTime t * Z.1, Z.2.2, mapVelocity (fun y => rowFrame (r y)) x Z.2.1) =
        turningDifferential r t x i (X.1, X.2.1) (Z.1, Z.2.1) := fun i => by
    rw [turningDifferential_apply]
    simp only [axisDifferential, mapAxis, ContinuousLinearMap.comp_apply]
    ring
  rw [framingData_apply, hzero, add_zero, hX, hZ, hT,
    extDeriv_rotationForm (z := ((turningTime t, d, rowFrame (r x)) : FrameSpace))
      (X := ((deriv turningTime t * X.1, X.2.2, mapVelocity (fun y => rowFrame (r y)) x X.2.1) :
        FrameSpace))
      (Z := ((deriv turningTime t * Z.1, Z.2.2, mapVelocity (fun y => rowFrame (r y)) x Z.2.1) :
        FrameSpace)) hd (isFrame_rowFrame (hdet x)) (hframe X) (hframe Z)]
  simp only [hdiff]
  rfl

/-- **The rate** before the triangular factor is switched on. -/
theorem diagonalValue_framingData_turning {t : ℝ} (ht : t < 2 / 3) {k : ℕ}
    {D : Jacobi.Diagram (Fin k) Empty} (hD : D.HasNoLoop) (x : M) (v : Fin 3 → R3) :
    diagonalValue (framingData r) D t x v = turningRate t * graphCoefficient D *
      tripleDet (mapAxis (fun y => rowFrame (r y)) x (v 0))
        (mapAxis (fun y => rowFrame (r y)) x (v 1))
        (mapAxis (fun y => rowFrame (r y)) x (v 2)) := by
  cases k with
  | zero => simp [diagonalValue, graphCoefficient]
  | succ k =>
    have hloop : ∀ h ∈ D.tailSlots, (D.slotPair h).1 ≠ h.1 := fun h _ =>
      (Jacobi.PointClusters.slot_ends_ne hD h).symm
    have hint : ∫ y in screenWindow (0 : Fin (k + 1)),
        screenValue 0 (Jacobi.PointClusters.slotPair_involutive D)
          (Jacobi.PointClusters.mem_tailSlots_iff D)
          (dataEdgeForm (framingData r) t x D.slotPair (screenOf 0 y))
          (gaugeSlope (screenOf 0 y)) (rateDirections v) =
        ∫ y in screenWindow (0 : Fin (k + 1)),
          screenValue 0 (Jacobi.PointClusters.slotPair_involutive D)
            (Jacobi.PointClusters.mem_tailSlots_iff D)
            (transgressedForm anomalyConstant D.slotPair (screenOf 0 y) (turningConnection r t x)
              (turningDifferential r t x))
            (gaugeSlope (screenOf 0 y)) (rateDirections v) := by
      refine setIntegral_congr_fun (measurableSet_screenWindow 0) fun y hy => ?_
      refine edgeForm_congr _ _ fun h hh a b => ?_
      have hne : edgeDifference D.slotPair h (screenOf 0 y) ≠ 0 := fun e =>
        hloop h hh (hy.1 (sub_eq_zero.1 e))
      rw [dataEdgeForm_apply, framingData_of_lt hdet hr ht hne]
      simp [transgressedForm, flatEdgeForm_apply]
      ring
    simp only [diagonalValue, graphCoefficient]
    rw [hint, setIntegral_screenValue_transgressed _ _ hloop, sum_fourValue_turning]
    ring

end Manifold3.KKT

end
