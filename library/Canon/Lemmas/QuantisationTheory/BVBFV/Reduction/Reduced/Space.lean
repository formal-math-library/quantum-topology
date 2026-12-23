/-
The space of residual fields reduced along a reduction.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Forms

/-!
# The reduced space of residual fields

A reduction `M` from a space `W` to a smaller space `W'` and a kernel of it give a space with the
coordinates and the differential of `W'`, the combinations of the representatives of `W` as
representatives and the shifted propagator.  The reduction goes from `W` to it as well.

## Main definitions

* `QuantisationTheory.BVBFV.reducedSpace`: the space.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_reducedSpace`
* `QuantisationTheory.BVBFV.isReducedKernel_reducedSpace`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- The reduction sends homogeneous vectors to homogeneous vectors of the same degree. -/
theorem isHomogeneous_image (hM : IsResidualReduction W W' M) (k : Bool) {q : ℕ} {a : W'.Res → ℝ}
    (ha : ∀ t, W'.deg t ≠ q → a t = 0) :
    IsHomogeneous W q fun r => ∑ t, a t * M k t r := fun r hr =>
  Finset.sum_eq_zero fun t _ => by
    by_cases ht : W'.deg t = q
    · rw [hM.1 k t r fun e => hr (e.trans ht), mul_zero]
    · rw [ha t ht, zero_mul]

/-- The differential commutes with the reduction on coefficient vectors. -/
theorem differentialA_image (hM : IsResidualReduction W W' M) (a : W'.Res → ℝ) :
    differentialA W (fun r => ∑ t, a t * M true t r) =
      fun s => ∑ u, (∑ t, a t * W'.differential t u) * M true u s := by
  funext s
  rw [differentialA_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, hM.2.2.1 t s]

/-- The differential of the image of a coordinate. -/
theorem differentialA_image_single (hM : IsResidualReduction W W' M) (t : W'.Res) :
    differentialA W (M true t) = ∑ u, W'.differential t u • M true u := by
  funext s
  simp only [differentialA_apply, hM.2.2.1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The transposed differential of the image of a coordinate. -/
theorem differentialB_image_single (hM : IsResidualReduction W W' M) (s : W'.Res) :
    differentialB W (M false s) = fun r => ∑ t, W'.differential t s * M false t r := by
  funext r
  rw [differentialB_apply, ← hM.2.2.2.1]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The combinations of the image have the values of the image vectors. -/
theorem sum_wedgeValue_formA (hM : IsResidualReduction W W' M) (a : W'.Res → ℝ) (x : P.M) {q : ℕ}
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ t, a t * wedgeValue [⟨W'.deg t, (formA W (W'.deg t) (M true t)).1 x⟩] w =
      ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w := by
  simp only [wedgeValue_formA W (hM.1 true _), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The combinations of the dual image have the values of the image vectors. -/
theorem sum_wedgeValue_formB (hM : IsResidualReduction W W' M) (a : W'.Res → ℝ) (x : P.M) {q : ℕ}
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ t, a t * wedgeValue [⟨n + 1 - W'.deg t, (formB W (n + 1 - W'.deg t) (M false t)).1 x⟩] w =
      ∑ r, (∑ t, a t * M false t r) *
        wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w := by
  have h : ∀ t r, n + 1 - W.deg r ≠ n + 1 - W'.deg t → M false t r = 0 :=
    fun t r hr => hM.1 false t r fun e => hr (by rw [e])
  simp only [wedgeValue_formB W (h _), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)

/-- **The reduced space.** -/
@[reducible]
def reducedSpace : ResidualSpace P where
  Res := W'.Res
  fintypeRes := W'.fintypeRes
  deg := W'.deg
  deg_le := W'.deg_le
  chi t := formA W (W'.deg t) (M true t)
  chiDual t := formB W (n + 1 - W'.deg t) (M false t)
  duality t s h := by
    have key : P.wedgeIntegral (formB W (n + 1 - W'.deg t) (M false t)).1
        (formA W (W'.deg s) (M true s)).1 = if s = t then 1 else 0 := by
      rw [h]
      refine (wedgeIntegral_form W (W'.deg_le s) (M true s) (M false t) (hM.1 true s)).trans ?_
      rw [← hM.2.1 s t]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact ⟨fun e => key.trans (if_pos e.symm), fun e => key.trans (if_neg (Ne.symm e))⟩
  differential := W'.differential
  differential_eq_zero := W'.differential_eq_zero
  extDeriv_chi t x w := by
    refine (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (W'.deg t + 1)]→L[ℝ]
      ℝ => f x w) (extDeriv_formA W (W'.deg t) (M true t) (hM.1 true t))).trans ?_
    rw [differentialA_image_single hM]
    refine (formA_apply W _ _ x w).trans ?_
    rw [sum_wedgeValue_formA hM]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  extDeriv_chiDual s x w := by
    refine (congrArg (fun f : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y
      [⋀^Fin (n + 1 - W'.deg s + 1)]→L[ℝ] ℝ => f x w)
      (extDeriv_formB W (n + 1 - W'.deg s) (b := M false s)
        fun r hr => hM.1 false s r fun e => hr (by rw [e]))).trans ?_
    rw [differentialB_image_single hM]
    refine (formB_apply W _ _ x w).trans ?_
    rw [sum_wedgeValue_formB hM]
    refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : W.deg r = W'.deg t
    · rw [ht]; ring
    · simp [hM.1 false t r ht]
  exists_cycle q α := by
    obtain ⟨a, ha, hcyc, β', hβ', hval⟩ := W'.exists_cycle q α
    have hv : (fun r => ∑ t, a t * M true t r) ∈ cycles W q :=
      ⟨isHomogeneous_image hM true ha, (differentialA_image hM a).trans
        (funext fun s => by simp [hcyc])⟩
    refine ⟨a, ha, hcyc, cycleForm W q ⟨_, hv⟩, ?_, fun x w => ?_⟩
    · rw [← hβ']
      exact hM.2.2.2.2.1 q a β' _ ha fun x w => ⟨hval x w, formA_apply W q _ x w⟩
    · exact (formA_apply W q _ x w).trans (sum_wedgeValue_formA hM a x w).symm
  exists_primitive q a β ha hval hzero := by
    have hv : IsHomogeneous W q fun r => ∑ t, a t * M true t r := isHomogeneous_image hM true ha
    have hform : formA W q (fun r => ∑ t, a t * M true t r) = β.1 :=
      Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun w =>
        (formA_apply W q _ x w).trans ((sum_wedgeValue_formA hM a x w).symm.trans (hval x w).symm)
    have hd : differentialA W (fun r => ∑ t, a t * M true t r) = 0 := by
      refine eq_zero_of_formA_eq_zero W (isHomogeneous_differentialA W hv) (Subtype.ext ?_)
      rw [← extDeriv_formA W q _ hv, hform]
      exact β.2
    have hcyc : ∀ u, ∑ t, a t * W'.differential t u = 0 := fun u => by
      calc ∑ t, a t * W'.differential t u
          = ∑ v, (∑ t, a t * W'.differential t v) * if v = u then (1 : ℝ) else 0 := by simp
        _ = ∑ s, differentialA W (fun r => ∑ t, a t * M true t r) s * M false u s := by
          simp only [← hM.2.1, differentialA_image hM, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
        _ = 0 := by simp [hd]
    have ha' : a ∈ cycles W' q := ⟨ha, funext fun u => (differentialA_apply W' a u).trans (hcyc u)⟩
    refine W'.exists_primitive q a (cycleForm W' q ⟨a, ha'⟩) ha
      (fun x w => formA_apply W' q a x w) ?_
    rw [← hM.2.2.2.2.1 q a (cycleForm W' q ⟨a, ha'⟩) β ha fun x w =>
      ⟨formA_apply W' q a x w, (hval x w).trans (sum_wedgeValue_formA hM a x w)⟩, hzero]
  propagator := W.propagator + kernelShift W K
  smooth_propagator := by
    have h := W.smooth_propagator.sub
      (isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_kernelShift W K).neg)
    rwa [sub_neg_eq_add] at h
  propagator_aPart z hz y hne u w :=
    (congrArg₂ (· + ·) (W.propagator_aPart z hz y hne u w)
      (kernelShift_aPart W K z hz y u w)).trans (add_zero _)
  propagator_bPart z hz x hne u w :=
    (congrArg₂ (· + ·) (W.propagator_bPart z hz x hne u w)
      (kernelShift_bPart W K z hz x u w)).trans (add_zero _)
  extDeriv_propagator x hx w := by
    rw [Manifold.extDeriv_add_apply
        ((W.smooth_propagator.contDiffWithinAt x hx).differentiableWithinAt (by simp))
        (((isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_kernelShift W K)).contDiffWithinAt x
          hx).differentiableWithinAt (by simp))]
    refine Eq.trans ?_ (extDeriv_kernelShift hM hK x w)
    exact congrArg (· + _) (W.extDeriv_propagator x hx w)
  propagator_sphere y hy := by
    have h := tendsto_integral_spherePair_sub W.smooth_propagator (isSmoothForm_kernelShift W K).neg
      hy (W.propagator_sphere y hy)
    rwa [sub_neg_eq_add] at h

/-- **The reduction goes to the reduced space.** -/
theorem isResidualReduction_reducedSpace :
    IsResidualReduction W (reducedSpace hM hK) M := by
  refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, fun q a β' β ha hval => ?_,
    fun q a β' β ha hval => ?_⟩
  · exact congrArg _ (closed_ext fun x w =>
      ((hval x w).2.trans (sum_wedgeValue_formA hM a x w).symm).trans (hval x w).1.symm)
  · exact congrArg _ (closed_ext fun x w =>
      ((hval x w).2.trans (sum_wedgeValue_formB hM a x w).symm).trans (hval x w).1.symm)

/-- The kernel is one of the reduction to the reduced space. -/
theorem isReducedKernel_reducedSpace :
    IsReducedKernel W (reducedSpace hM hK) M K :=
  ⟨hK.deg_eq, hK.homotopy, hK.image_true, hK.image_false⟩

end QuantisationTheory.BVBFV
