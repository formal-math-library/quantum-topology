import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.SplitEquivOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# The linking numbers of the disc circles of tubes

The circle of a disc of a positive tube, run with the argument, links the core of its tube once
and the other cores not at all; for a negative tube it links its core `-1` times.

## Main results

* `Canon.Link.IsOpenTubeFamily.linkingNumber_tubeMeridian_of_positive`
* `Canon.Link.IsOpenTubeFamily.linkingNumber_tubeMeridian_of_negative`
-/

noncomputable section

open Set Function Topology Module ComplexConjugate
open scoped Manifold ContDiff Real

namespace Canon.Link.IsOpenTubeFamily

open SolidTorus (coverManifoldOrientation)

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {i j : Fin L.numComponents}

/-- The circles of the discs of tubes miss the link. -/
theorem areDisjointLoops_tubeMeridian (h : L.IsOpenTubeFamily τ) (i j : Fin L.numComponents) :
    AreDisjointLoops (fun t => τ i (0, unitPoint t)) (L.curve j) where
  contDiff_left := ((h.smooth i).comp (contDiff_const.prodMk contDiff_unitPoint)).of_le (by simp)
  contDiff_right := (L.smooth j).of_le (by simp)
  periodic_left t := by simp [unitPoint_add_one]
  periodic_right := L.periodic j
  apply_ne s t e := Circle.coe_ne_zero _
    (h.eq_imp i j _ _ (e.trans (h.core j t).symm)).2.1

/-- The longitudes of tubes miss the link. -/
theorem areDisjointLoops_longitude (h : L.IsOpenTubeFamily τ) (i j : Fin L.numComponents) :
    AreDisjointLoops (fun t => τ i (t, 1)) (L.curve j) where
  contDiff_left := ((h.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  contDiff_right := (L.smooth j).of_le (by simp)
  periodic_left t := h.periodic i t 1
  periodic_right := L.periodic j
  apply_ne s t e := one_ne_zero (h.eq_imp i j _ _ (e.trans (h.core j t).symm)).2.1

/-- The circle of a disc of a positive tube links its core once and no other core. -/
theorem linkingNumber_tubeMeridian_of_positive (h : L.IsOpenTubeFamily τ)
    (hp : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) 0)
    (hd : AreDisjointLoops (fun t => τ i (0, unitPoint t)) (L.curve j)) :
    Canon.linkingNumber hd = if j = i then 1 else 0 := by
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(2 * π)⁻¹ • EuclideanSpace.proj 2, EuclideanSpace.proj 0,
        EuclideanSpace.proj 1])
  set c : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun x =>
    (Real.arctan (x 2) / (2 * π), ⟨x 0, (1 : ℝ) * x 1⟩)
  set S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
    ↑(UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ)
  have hc : HasFDerivAt c (S.comp R) 0 := by
    have hk : ∀ k : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    refine (((hk 2).arctan.mul_const (2 * π)⁻¹).prodMk (((hk 0).smul_const (1 : ℂ)).fun_add
      (((hk 1).const_mul (1 : ℝ)).smul_const Complex.I))).congr_fderiv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Prod.ext
        (div_eq_mul_inv _ _) (Complex.ext (by simp [c]) (by simp [c])))
    ext v <;> simp [S, R, UnknotTube.splitEquiv, mul_comm, Complex.ext_iff]
  have hR : 0 < LinearMap.det R.toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R]
    positivity
  have h0 : c 0 = 0 := by simp [c, Complex.ext_iff]
  have hD : HasFDerivAt (τ i ∘ c) (((fderiv ℝ (τ i) 0).comp S).comp R) 0 := by
    refine HasFDerivAt.comp 0 ?_ hc
    rw [h0]
    exact ((h.smooth i).differentiable (by simp) _).hasFDerivAt
  have hdet : 0 < LinearMap.det (((fderiv ℝ (τ i) 0).comp S).comp R).toLinearMap := by
    show 0 < LinearMap.det (((fderiv ℝ (τ i) 0).toLinearMap ∘ₗ S.toLinearMap) ∘ₗ R.toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos ((preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).1 ?_) hR
    refine SolidTorus.preservesOrientation_splitEquiv.comp ?_
    unfold PreservesOrientationAt at hp
    rwa [differential, mfderiv_eq_fderiv] at hp
  obtain ⟨γ, hγ, hw⟩ := h.isMeridianLoop_tube i one_ne_zero
    (show 0 < LinearMap.det (fderiv ℝ (τ i ∘ c) 0).toLinearMap by rwa [hD.fderiv])
  have e : (fun t => (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))) =
      fun t => τ i (0, unitPoint t) := funext fun t => by
    rw [hw]; simp [unitPoint]
  have h' := linkingNumber_isMeridianLoop hγ j (e ▸ hd)
  rwa [show Canon.linkingNumber (e ▸ hd : AreDisjointLoops _ (L.curve j)) =
    Canon.linkingNumber hd by simp only [Canon.linkingNumber, e]] at h'

/-- The circle of a disc of a negative tube links its core `-1` times and no other core. -/
theorem linkingNumber_tubeMeridian_of_negative (h : L.IsOpenTubeFamily τ)
    (hp : PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3) (τ i) 0)
    (hd : AreDisjointLoops (fun t => τ i (0, unitPoint t)) (L.curve j)) :
    Canon.linkingNumber hd = if j = i then -1 else 0 := by
  have h' : L.IsOpenTubeFamily fun k => τ k ∘ discReflection :=
    { smooth := fun k => (h.smooth k).comp
        (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).contDiff
      periodic := fun k t z => h.periodic k t _
      deriv_bijective := fun k p => by
        rw [fderiv_comp p ((h.smooth k).differentiable (by simp) _)
          discReflection.differentiableAt, ContinuousLinearEquiv.fderiv]
        exact (h.deriv_bijective k _).comp discReflection.bijective
      eq_imp := fun k l p q e => by
        obtain ⟨hkl, hz, hm⟩ := h.eq_imp k l _ _ e
        exact ⟨hkl, (starRingEnd ℂ).injective hz, hm⟩
      core := fun k t => by simpa using h.core k t }
  have hp' : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (τ i ∘ discReflection) 0 := by
    have h1 := preservesOrientationAt_neg_neg_iff.2 hp
    rw [neg_neg] at h1
    exact PreservesOrientationAt.comp (g := τ i) (f := discReflection)
      (by rw [map_zero]; exact h1) (preservesOrientationAt_neg_cover det_discReflection_neg 0)
      ((h.smooth i).differentiable (by simp) _).mdifferentiableAt
      (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have e : (fun t => (τ i ∘ discReflection) (0, unitPoint t)) =
      fun t => τ i (0, unitPoint (-t)) := funext fun t => by
    simp only [comp_apply, discReflection_apply, unitPoint]
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]
  have hd' : AreDisjointLoops (fun t => τ i (0, unitPoint (-t))) (L.curve j) :=
    hd.symm.comp_neg_right.symm
  have h1 := h'.linkingNumber_tubeMeridian_of_positive hp'
    (j := j) (show AreDisjointLoops _ _ from e.symm ▸ hd')
  rw [show Canon.linkingNumber (show AreDisjointLoops _ (L.curve j) from e.symm ▸ hd') =
      Canon.linkingNumber hd' by simp only [Canon.linkingNumber, e],
    linkingNumber_comm hd.symm.comp_neg_right, linkingNumber_comp_neg_right hd.symm,
    linkingNumber_comm hd] at h1
  split_ifs at h1 ⊢ <;> linarith

end Canon.Link.IsOpenTubeFamily
