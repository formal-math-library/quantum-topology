import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Velocity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Deforming a representation of a free group in `SU(2)`

Multiplying each generator by the point near one above three coordinates gives a smooth family of
representations. Its velocities at the centre take every value in `su(2)` on the generators.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

/-- The conjugate transpose, as a continuous real linear map. -/
def starCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun c X => by simp [star_smul] }

@[simp]
theorem starCLM_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : starCLM X = star X := rfl

/-- The coordinate map of `su(2)`, as a continuous linear map. -/
def ofCoordsCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := ofCoords, map_add' := ofCoords_add, map_smul' := ofCoords_smul }

@[simp]
theorem ofCoordsCLM_apply (s : Fin 3 → ℝ) : ofCoordsCLM s = ofCoords s := rfl

/-- The square of the norm of three coordinates, subtracted from one, is smooth. -/
theorem contDiff_one_sub_sum_sq : ContDiff ℝ ∞ fun s : Fin 3 → ℝ => 1 - ∑ i, s i ^ 2 :=
  contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

theorem contDiffAt_nearOne {s : Fin 3 → ℝ} (h : ∑ i, s i ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) s := by
  have he : (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 s] nearOneMatrix := by
    have hc : Continuous fun t : Fin 3 → ℝ => ∑ i, t i ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with t ht using coe_nearOne ht.le
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact ((contDiff_one_sub_sum_sq.contDiffAt.sqrt (by linarith)).smul contDiffAt_const).add
    ofCoordsCLM.contDiff.contDiffAt

theorem fderiv_nearOne_zero (e : Fin 3 → ℝ) :
    fderiv ℝ (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) 0 e = ofCoords e := by
  have he : (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 0] nearOneMatrix := by
    have hc : Continuous fun t : Fin 3 → ℝ => ∑ i, t i ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (by simp : ∑ i, (0 : Fin 3 → ℝ) i ^ 2 < 1))] with t ht using coe_nearOne ht.le
  rw [he.fderiv_eq]
  have hsq : ∀ i : Fin 3, HasFDerivAt (fun t : Fin 3 → ℝ => t i ^ 2)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := fun i => by
    simpa using ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := 0)).pow 2
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq i).const_sub (1 : ℝ)
  have hw : HasFDerivAt nearOneRe (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have := hsum.sqrt (by simp)
    simp at this
    exact this
  have : HasFDerivAt nearOneMatrix ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + ofCoordsCLM) 0 :=
    (hw.smul_const 1).add ofCoordsCLM.hasFDerivAt
  rw [this.fderiv]
  simp

variable {ι : Type*} [Fintype ι]

/-- The family of representations of a free group which moves each generator by the point near
one above its three coordinates. -/
def deformation (A : ι → specialUnitaryGroup (Fin 2) ℂ) (s : ι → Fin 3 → ℝ) :
    FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift fun i => nearOne (s i) * A i

/-- The parameters in which the deformation is smooth. -/
def coordBall (ι : Type*) : Set (ι → Fin 3 → ℝ) :=
  {s | ∀ i, ∑ j, s i j ^ 2 < 1}

theorem isOpen_coordBall : IsOpen (coordBall ι) := by
  simp only [coordBall, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp (continuous_apply i)).pow 2)
    continuous_const

omit [Fintype ι] in
theorem zero_mem_coordBall : (0 : ι → Fin 3 → ℝ) ∈ coordBall ι := fun i => by simp

omit [Fintype ι] in
theorem deformation_zero (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    deformation A 0 = FreeGroup.lift A := by
  simp [deformation, nearOne_zero]

/-- Each value of the deformation is smooth. -/
theorem contDiffAt_deformation (A : ι → specialUnitaryGroup (Fin 2) ℂ) {s : ι → Fin 3 → ℝ}
    (hs : s ∈ coordBall ι) (z : FreeGroup ι) :
    ContDiffAt ℝ ∞ (fun t => (deformation A t z : Matrix (Fin 2) (Fin 2) ℂ)) s := by
  induction z using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one, Submonoid.coe_one]
    exact contDiffAt_const
  | of i =>
    simp only [deformation, FreeGroup.lift_apply_of, Submonoid.coe_mul]
    exact ((contDiffAt_nearOne (hs i)).comp s (contDiff_apply ℝ (Fin 3 → ℝ) i).contDiffAt).mul
      contDiffAt_const
  | inv_of i ih =>
    have e : ∀ t, (deformation A t (FreeGroup.of i)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
        starCLM (deformation A t (FreeGroup.of i) : Matrix (Fin 2) (Fin 2) ℂ) := fun t => by
      rw [map_inv]; rfl
    simp only [e]
    exact starCLM.contDiff.contDiffAt.comp s ih
  | mul p q hp hq =>
    simp only [map_mul, Submonoid.coe_mul]
    exact hp.mul hq

theorem differentiableAt_deformation (A : ι → specialUnitaryGroup (Fin 2) ℂ) (z : FreeGroup ι) :
    DifferentiableAt ℝ (fun t => (deformation A t z : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
  (contDiffAt_deformation A zero_mem_coordBall z).differentiableAt (by simp)

/-- At the centre the velocity in the direction `e` has value `e i` at the `i`th generator. -/
theorem velocityAt_deformation_of (A : ι → specialUnitaryGroup (Fin 2) ℂ) (e : ι → Fin 3 → ℝ)
    (i : ι) : velocityAt (deformation A) 0 e (FreeGroup.of i) = ofCoords (e i) := by
  have hn : DifferentiableAt ℝ (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    (contDiffAt_nearOne (by simp)).differentiableAt (by simp)
  have hd := ((hn.hasFDerivAt.comp (0 : ι → Fin 3 → ℝ)
    (hasFDerivAt_apply (𝕜 := ℝ) i 0)).mul_const' (A i : Matrix (Fin 2) (Fin 2) ℂ)).fderiv
  rw [velocityAt, deformation_zero, FreeGroup.lift_apply_of,
    show fderiv ℝ (fun t => (deformation A t (FreeGroup.of i) : Matrix (Fin 2) (Fin 2) ℂ)) 0 e =
      fderiv ℝ (fun t => (nearOne t : Matrix (Fin 2) (Fin 2) ℂ)) 0 (e i) *
        (A i : Matrix (Fin 2) (Fin 2) ℂ) from ?_,
    fderiv_nearOne_zero, mul_assoc, self_mul_star_suTwo, mul_one]
  simp only [deformation, FreeGroup.lift_apply_of, Submonoid.coe_mul]
  exact DFunLike.congr_fun hd e

/-- Every tuple in `su(2)` is the values on the generators of a cocycle with values in `su(2)`. -/
theorem exists_cocycle (A : ι → specialUnitaryGroup (Fin 2) ℂ)
    {p : ι → Matrix (Fin 2) (Fin 2) ℂ} (hp : ∀ i, IsSUTwoMatrix (p i)) :
    ∃ w, IsAdjointCocycle (FreeGroup.lift A) w ∧ (∀ z, IsSUTwoMatrix (w z)) ∧
      ∀ i, w (FreeGroup.of i) = p i := by
  refine ⟨velocityAt (deformation A) 0 fun i => toCoords (p i), ?_, fun z => ?_, fun i => ?_⟩
  · rw [← deformation_zero A]
    exact isAdjointCocycle_velocityAt (differentiableAt_deformation A) _
  · exact isSUTwoMatrix_velocityAt (differentiableAt_deformation A) _ z
  · rw [velocityAt_deformation_of, (hp i).ofCoords_toCoords]

end Canon.CharacterVariety

end
