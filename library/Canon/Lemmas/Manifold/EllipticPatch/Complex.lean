/-
Coordinates of a real or complex fibre in a complex Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complex coordinates of fibres

A finite-dimensional space over `𝕜 = ℝ` or `ℂ` is read in `EuclideanSpace ℂ (Fin r)` through a
basis, and a linear map becomes the matrix of its coordinates; this keeps injectivity, so real
elliptic symbols stay elliptic.

## Main definitions

* `EllipticPatch.toC`, `EllipticPatch.fromC`: the inclusion of `𝕜` and its left inverse.
* `EllipticPatch.cplx`, `EllipticPatch.uncplx`: coordinates and their left inverse.
* `EllipticPatch.cplxMap`: the matrix of a linear map.
-/

open Module

noncomputable section

namespace EllipticPatch

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The inclusion of `ℝ` or `ℂ` in `ℂ`. -/
def toC : 𝕜 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp RCLike.reCLM +
    Complex.I • Complex.ofRealCLM.comp RCLike.imCLM

/-- The left inverse of the inclusion: the real part for `ℝ`. -/
def fromC : ℂ →L[ℝ] 𝕜 :=
  (RCLike.ofRealCLM (K := 𝕜)).comp Complex.reCLM +
    (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).comp Complex.imCLM

variable {𝕜}

/-- The inclusion in coordinates. -/
theorem toC_apply (x : 𝕜) : toC 𝕜 x = (RCLike.re x : ℝ) + Complex.I * (RCLike.im x : ℝ) := by
  simp [toC]

/-- The left inverse undoes the inclusion. -/
@[simp]
theorem fromC_toC (x : 𝕜) : fromC 𝕜 (toC 𝕜 x) = x := by
  simp only [fromC, toC_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    RCLike.ofRealCLM_apply, smul_eq_mul]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, one_mul]
  rw [mul_comm]
  exact RCLike.re_add_im x

/-- The inclusion is injective. -/
theorem toC_injective : Function.Injective (toC 𝕜) := Function.LeftInverse.injective fromC_toC

/-- The inclusion is multiplicative. -/
theorem toC_mul (x y : 𝕜) : toC 𝕜 (x * y) = toC 𝕜 x * toC 𝕜 y := by
  simp only [toC_apply, RCLike.mul_re, RCLike.mul_im]
  apply Complex.ext <;> simp

/-- The inclusion of a real number. -/
theorem toC_ofReal (r : ℝ) : toC 𝕜 (r : 𝕜) = (r : ℂ) := by simp [toC_apply]

/-- The inclusion is isometric. -/
theorem norm_toC (x : 𝕜) : ‖toC 𝕜 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, RCLike.norm_sq_eq_def, toC_apply]
  simp

/-- The image of a sum of products. -/
theorem toC_sum_mul {ι : Type*} (s : Finset ι) (x y : ι → 𝕜) :
    toC 𝕜 (∑ i ∈ s, x i * y i) = ∑ i ∈ s, toC 𝕜 (x i) * toC 𝕜 (y i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => toC_mul _ _

variable (𝕜) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- The complex coordinate space of a fibre. -/
abbrev CoordSpace (F : Type*) [AddCommGroup F] [Module 𝕜 F] : Type :=
  EuclideanSpace ℂ (Fin (finrank 𝕜 F))

/-- The coordinate forms of a fibre. -/
def fibreCoord (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (j : Fin (finrank 𝕜 F)) : F →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap ((finBasis 𝕜 F).coord j)

variable (F) in
/-- The complex coordinates of a fibre vector. -/
def cplx : F →L[ℝ] CoordSpace 𝕜 F :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank 𝕜 F) => ℂ)).symm :
      (Fin (finrank 𝕜 F) → ℂ) →L[ℝ] CoordSpace 𝕜 F).comp
    (ContinuousLinearMap.pi fun j => (toC 𝕜).comp ((fibreCoord 𝕜 F j).restrictScalars ℝ))

variable (F) in
/-- The left inverse of the complex coordinates. -/
def uncplx : CoordSpace 𝕜 F →L[ℝ] F :=
  ∑ j : Fin (finrank 𝕜 F), ((ContinuousLinearMap.toSpanSingleton 𝕜 (finBasis 𝕜 F j)).restrictScalars ℝ).comp
    ((fromC 𝕜).comp ((EuclideanSpace.proj j).restrictScalars ℝ))

variable {𝕜}

/-- A complex coordinate. -/
theorem cplx_apply (v : F) (j : Fin (finrank 𝕜 F)) :
    cplx 𝕜 F v j = toC 𝕜 ((finBasis 𝕜 F).repr v j) := rfl

/-- The left inverse recovers the vector. -/
@[simp]
theorem uncplx_cplx (v : F) : uncplx 𝕜 F (cplx 𝕜 F v) = v := by
  simp only [uncplx, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    PiLp.proj_apply, cplx_apply, fromC_toC, ContinuousLinearMap.toSpanSingleton_apply]
  exact (finBasis 𝕜 F).sum_repr v

/-- The complex coordinates are injective. -/
theorem cplx_injective : Function.Injective (cplx 𝕜 F) :=
  Function.LeftInverse.injective uncplx_cplx

/-- Coordinates of a scalar multiple. -/
theorem cplx_smul (c : 𝕜) (v : F) : cplx 𝕜 F (c • v) = toC 𝕜 c • cplx 𝕜 F v := by
  ext j
  simp [cplx_apply, toC_mul]

variable (𝕜) in
/-- The matrix of a linear map between fibres, as a map of the coordinate spaces; it depends
linearly and continuously on the map. -/
def cplxMap : (F →L[𝕜] F') →L[ℝ] (CoordSpace 𝕜 F →L[ℂ] CoordSpace 𝕜 F') :=
  ∑ i : Fin (finrank 𝕜 F'), ∑ j : Fin (finrank 𝕜 F),
    ((ContinuousLinearMap.toSpanSingleton ℂ
      ((EuclideanSpace.proj j : CoordSpace 𝕜 F →L[ℂ] ℂ).smulRight
        (EuclideanSpace.single i (1 : ℂ)))).restrictScalars ℝ).comp
      ((toC 𝕜).comp (((fibreCoord 𝕜 F' i).comp
        (ContinuousLinearMap.apply 𝕜 F' (finBasis 𝕜 F j))).restrictScalars ℝ))

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- The matrix acts on coordinates as the map acts on vectors. -/
theorem cplxMap_apply (T : F →L[𝕜] F') (z : CoordSpace 𝕜 F) (i : Fin (finrank 𝕜 F')) :
    cplxMap 𝕜 T z i =
      ∑ j, toC 𝕜 ((finBasis 𝕜 F').repr (T (finBasis 𝕜 F j)) i) * z j := by
  simp [cplxMap, Finset.sum_apply, fibreCoord, Pi.single_apply, mul_comm]

/-- The matrix commutes with the coordinates. -/
theorem cplxMap_cplx (T : F →L[𝕜] F') (v : F) :
    cplxMap 𝕜 T (cplx 𝕜 F v) = cplx 𝕜 F' (T v) := by
  ext i
  rw [cplxMap_apply, cplx_apply]
  simp only [cplx_apply]
  rw [← toC_sum_mul]
  congr 1
  conv_rhs => rw [← (finBasis 𝕜 F).sum_repr v]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- An injective map has an injective matrix. -/
theorem cplxMap_injective {T : F →L[𝕜] F'} (hT : Function.Injective T) :
    Function.Injective (cplxMap 𝕜 T) := by
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective (T : F →ₗ[𝕜] F')
    (LinearMap.ker_eq_bot.2 hT)
  set S' : F' →L[𝕜] F := LinearMap.toContinuousLinearMap S
  have key : ∀ z : CoordSpace 𝕜 F, cplxMap 𝕜 S' (cplxMap 𝕜 T z) = z := fun z => by
    have hbasis : ∀ j, cplxMap 𝕜 S' (cplxMap 𝕜 T (EuclideanSpace.single j (1 : ℂ))) =
        EuclideanSpace.single j (1 : ℂ) := fun j => by
      have e : (EuclideanSpace.single j (1 : ℂ) : CoordSpace 𝕜 F) = cplx 𝕜 F (finBasis 𝕜 F j) := by
        ext i
        simp [cplx_apply, Finsupp.single_apply, PiLp.single_apply, eq_comm, apply_ite, toC_apply]
      rw [e, cplxMap_cplx, cplxMap_cplx]
      exact congrArg _ (DFunLike.congr_fun hS (finBasis 𝕜 F j))
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (finrank 𝕜 F)) ℂ).sum_repr z]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, hbasis]
    simpa using (EuclideanSpace.basisFun (Fin (finrank 𝕜 F)) ℂ).sum_repr z
  exact Function.LeftInverse.injective key

end EllipticPatch
