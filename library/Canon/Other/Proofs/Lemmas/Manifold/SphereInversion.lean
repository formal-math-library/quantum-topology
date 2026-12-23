import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Mathlib.LinearAlgebra.Determinant

/-!
# The chart of the three-sphere at the pole at infinity

Inversion of space in a sphere about the origin extends to the three-sphere, exchanging the origin
and the pole at infinity and reversing orientation. Following the chart of the sphere it gives an
orientation-reversing chart about the pole.

## Main definitions

* `Canon.inversionDisc c`: the chart with `v ↦ (c / ‖v‖²) • v` off the origin.
-/

noncomputable section

open Set Function Metric Module
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev S := EuclideanSpace ℝ (Fin 4)

/-- The reflection in the last coordinate. -/
private def lastReflection : S ≃ₗᵢ[ℝ] S :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of a reflected point. -/
private lemma lastReflection_apply (v : S) : lastReflection v = !₂[v 0, v 1, v 2, -v 3] := by
  ext i
  fin_cases i <;> simp [lastReflection]

/-- The reflection reverses the orientation of four-space. -/
private lemma det_lastReflection : LinearMap.det lastReflection.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis lastReflection.toLinearEquiv.toLinearMap =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, lastReflection_apply]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The chart about the pole at infinity. -/
def inversionDisc (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  sphereIsometryMap (n := 3) lastReflection (toSphereThree (c⁻¹ • v))

variable {c : ℝ}

theorem inversionDisc_zero (c : ℝ) : inversionDisc c 0 = northPole := by
  refine (eq_northPole_iff _).2 ?_
  show lastReflection (toSphereThree (c⁻¹ • (0 : E))).1 3 = 1
  simp [lastReflection_apply, toSphereThree, SphereThree.mk', sqLength]

/-- Off the origin the chart is the inversion. -/
theorem inversionDisc_apply (hc : c ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    inversionDisc c v = toSphereThree ((c / ‖v‖ ^ 2) • v) := by
  set y : E := c⁻¹ • v with hy
  have hy0 : y ≠ 0 := smul_ne_zero (inv_ne_zero hc) hv
  have hsq : ∀ x : E, sqLength x = ‖x‖ ^ 2 := fun x => by
    simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hw : (c / ‖v‖ ^ 2) • v = (‖y‖ ^ 2)⁻¹ • y := by
    have := norm_ne_zero_iff.2 hv
    rw [hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul]
    congr 1
    field_simp
  rw [hw]
  have hs : sqLength y ≠ 0 := by
    rw [hsq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)
  have hs1 := (sqLength_add_one_pos y).ne'
  rw [← hsq]
  have h : sqLength ((sqLength y)⁻¹ • y) = (sqLength y)⁻¹ := by
    rw [hsq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq]
    have := norm_ne_zero_iff.2 hy0
    field_simp
  have h1 : (sqLength y)⁻¹ + 1 ≠ 0 := h ▸ (sqLength_add_one_pos _).ne'
  have hs1' : 1 + sqLength y ≠ 0 := by rwa [add_comm]
  refine Subtype.ext ?_
  show lastReflection (toSphereThree y).1 = _
  rw [lastReflection_apply]
  ext i
  fin_cases i <;>
    simp [toSphereThree, SphereThree.mk', h] <;> field_simp <;> ring_nf

theorem inversionDisc_injective (hc : c ≠ 0) : Injective (inversionDisc c) :=
  (sphereIsometryMap (n := 3) lastReflection).injective.comp
    (toSphereThree_injective.comp (smul_right_injective E (inv_ne_zero hc)))

theorem isLocalDiffeomorph_inversionDisc (hc : c ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (inversionDisc c) := by
  have : Fact (finrank ℝ S = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty SphereThree := ⟨northPole⟩
  intro v
  have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree (c⁻¹ • v) :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)
  have hs := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
    (Units.mk0 c⁻¹ (inv_ne_zero hc))).toDiffeomorph.isLocalDiffeomorph v
  exact (hs.comp (g := toSphereThree) (hg := hl)).comp (g := sphereIsometryMap lastReflection)
    (hg := isLocalDiffeomorphAt_of_injOn isOpen_univ
      (contMDiff_sphereIsometryMap lastReflection).contMDiffOn
      (sphereIsometryMap (n := 3) lastReflection).injective.injOn
      (fun q _ => (isOrientationReversing_sphereIsometryMap lastReflection det_lastReflection
        q).bijective) (mem_univ _))

/-- The chart about the pole reverses orientation. -/
theorem preservesOrientationAt_inversionDisc (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (-ManifoldOrientation.sphere 3)
      (inversionDisc c) v := by
  have : Fact (finrank ℝ S = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsd : HasFDerivAt (fun w : E => c⁻¹ • w) (c⁻¹ • ContinuousLinearMap.id ℝ E) v :=
    (hasFDerivAt_id v).const_smul c⁻¹
  have hso : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun w : E => c⁻¹ • w) v := by
    show PreservesOrientation _ _ _
    rw [show differential (𝓡 3) (𝓡 3) (fun w : E => c⁻¹ • w) v = c⁻¹ • ContinuousLinearMap.id ℝ E
      from mfderiv_eq_fderiv.trans hsd.fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    simp [LinearMap.det_smul, hc]
  have hT := (contMDiff_toSphereThree (c⁻¹ • v)).mdifferentiableAt (by simp)
  exact PreservesOrientationAt.comp (g := sphereIsometryMap lastReflection)
    (f := toSphereThree ∘ fun w : E => c⁻¹ • w)
    (isOrientationReversing_sphereIsometryMap lastReflection det_lastReflection _)
    (PreservesOrientationAt.comp (preservesOrientationAt_toSphereThree _) hso hT
      hsd.differentiableAt.mdifferentiableAt)
    (((contMDiff_sphereIsometryMap lastReflection) _).mdifferentiableAt (by simp))
    (hT.comp v hsd.differentiableAt.mdifferentiableAt)

theorem isOpenEmbedding_inversionDisc (hc : c ≠ 0) :
    Topology.IsOpenEmbedding (inversionDisc c) :=
  .of_continuous_injective_isOpenMap (isLocalDiffeomorph_inversionDisc hc).contMDiff.continuous
    (inversionDisc_injective hc) (isLocalDiffeomorph_inversionDisc hc).isOpenMap

end Canon

end
