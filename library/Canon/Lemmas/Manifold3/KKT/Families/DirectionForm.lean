/-
The solid angle of the direction as boundary data.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold3.KKT.Family
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# The solid angle of the direction

On `ℝ × (M × ℝ³)`, the last factor holding directions, the solid angle of the direction is the
boundary data of the families with one framing.

## Main definitions

* `Manifold3.KKT.directionForm`: the solid angle of the direction.

## Main results

* `Manifold3.KKT.isBoundaryData_directionForm`: it is boundary data.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The solid angle of the direction on the parameter, the places and the directions. -/
def directionForm : (q : ℝ × (M × E₃)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback familyModel (𝓡 3) (fun q => q.2.2) solidAngleForm

/-- The set of the directions that do not vanish. -/
def directionsSet : Set (ℝ × (M × E₃)) :=
  {q | q.2.2 ≠ 0}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isOpen_directionsSet : IsOpen (directionsSet : Set (ℝ × (M × E₃))) :=
  isOpen_ne.preimage (continuous_snd.comp continuous_snd)

theorem contMDiff_direction :
    ContMDiff familyModel (𝓡 3) ∞ (fun q : ℝ × (M × E₃) => q.2.2) :=
  contMDiff_snd.comp contMDiff_snd

/-- The derivative of the projection to the direction. -/
theorem mfderiv_direction (q : ℝ × (M × E₃)) :
    (mfderiv familyModel (𝓡 3) (fun q : ℝ × (M × E₃) => q.2.2) q : ℝ × (E₃ × E₃) →L[ℝ] E₃) =
      (ContinuousLinearMap.snd ℝ E₃ E₃).comp (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)) :=
  ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) q.2).comp q (hasMFDerivAt_snd q)).mfderiv

/-- The value of the solid angle of the direction. -/
theorem directionForm_apply (q : ℝ × (M × E₃)) (v w : ℝ × (E₃ × E₃)) :
    directionForm q ![v, w] = solidAngleForm q.2.2 ![v.2.2, w.2.2] := by
  show solidAngleForm q.2.2
    (fun i => mfderiv familyModel (𝓡 3) (fun q : ℝ × (M × E₃) => q.2.2) q (![v, w] i)) = _
  refine congrArg (solidAngleForm q.2.2) (funext fun i => ?_)
  refine (congrArg (fun L : ℝ × (E₃ × E₃) →L[ℝ] E₃ => L (![v, w] i)) (mfderiv_direction q)).trans ?_
  fin_cases i <;> rfl

/-- The solid angle form is smooth away from the origin. -/
theorem isSmoothFormOn_solidAngle :
    IsSmoothFormOn (𝓡 3) {y : E₃ | y ≠ 0} solidAngleForm := by
  intro y hy
  have h : ContDiffAt ℝ ∞ (fun y : E₃ => solidAngleForm y) y :=
    ((contDiffAt_const.mul ((contDiffAt_norm ℝ hy).pow 3)).inv
      (by have := norm_ne_zero_iff.2 hy; positivity)).smul spaceVolume.curryLeft.contDiff.contDiffAt
  erw [formInChart_modelSpace]
  show ContDiffWithinAt ℝ ∞ (fun y : E₃ => solidAngleForm y) _ _
  rw [extChartAt_modelSpace_apply]
  exact h.contDiffWithinAt

variable [IsManifold (𝓡 3) ∞ M]

theorem isSmoothFormOn_directionForm :
    IsSmoothFormOn familyModel (directionsSet : Set (ℝ × (M × E₃))) directionForm :=
  isSmoothFormOn_solidAngle.pullback isOpen_directionsSet (fun q _ => contMDiff_direction q)
    fun _ hq => hq

/-- The solid angle of the direction is closed. -/
theorem extDeriv_directionForm {q : ℝ × (M × E₃)} (hq : q ∈ directionsSet) :
    Manifold.extDeriv familyModel directionForm q = 0 := by
  rw [directionForm, isSmoothFormOn_solidAngle.extDeriv_pullback isOpen_directionsSet
    (fun y _ => contMDiff_direction y) (fun _ hy => hy) hq]
  have h0 : Manifold.extDeriv (𝓡 3) solidAngleForm q.2.2 = 0 := by
    rw [show Manifold.extDeriv (𝓡 3) solidAngleForm = _root_.extDeriv solidAngleForm from
      extDeriv_self _]
    exact SolidAngle.extDeriv_eq_zero _ hq
  ext v
  rw [Manifold.pullback_apply, h0]
  rfl

/-- **The solid angle of the direction is boundary data.** -/
theorem isBoundaryData_directionForm (e : E₃ → M) : IsBoundaryData e (directionForm (M := M)) := by
  refine ⟨fun p₀ => ?_, fun q _ hq => extDeriv_directionForm hq, ?_, ?_, ?_,
    ⟨1, one_pos, fun u w d _ _ _ s s' a a' v v' => directionForm_apply (u, e w, d) _ _⟩⟩
  · exact (contDiffOn_formInChartB_of_forall isSmoothFormOn_directionForm p₀).mono
      (inter_subset_inter_right _ (preimage_mono fun q hq => hq.2))
  · intro u x d _ _ s s' a a' v v'
    refine (directionForm_apply _ _ _).trans ?_
    rw [directionForm_apply]
    exact SolidAngle.apply_neg d v v'
  · intro u x d _ _ s a v
    refine (directionForm_apply _ _ _).trans ?_
    have h := SolidAngle.apply_add_radial d 0 v 1 0
    rw [zero_add, one_smul, zero_smul, add_zero] at h
    exact h.trans ((solidAngleForm d).map_coord_zero 0 rfl)
  · intro u x d c _ _ hc s s' a a' v v'
    refine (directionForm_apply _ _ _).trans ?_
    rw [directionForm_apply]
    exact SolidAngle.apply_smul d v v' hc

end Manifold3.KKT

end
