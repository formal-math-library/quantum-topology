import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Hom

open Bundle Manifold
open scoped ContDiff

noncomputable section

namespace Canon.Models.ConformalPlaneHn

/-- The plane `ℝ²` as a carrier for a conformal metric, a type synonym of
`EuclideanSpace ℝ (Fin 2)`. -/
def ConfPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The topology of `ConfPlane` is that of `ℝ²`. -/
scoped instance : TopologicalSpace ConfPlane :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 2)))

/-- `ConfPlane` has the single chart of `ℝ²`. -/
scoped instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ConfPlane :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))

/-- `ConfPlane` is a smooth manifold, modelled on `ℝ²` with its one chart. -/
scoped instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ConfPlane :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2)))

/-- A vector with `c ⟪v, v⟫ < 1` for `c = e^{2a}` has norm less than `e^{-a}`. -/
theorem norm_lt_of_exp_mul_inner_lt (a : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hv : Real.exp (2 * a) * inner ℝ v v < 1) : ‖v‖ < Real.exp (-a) := by
  rw [real_inner_self_eq_norm_sq] at hv
  refine lt_of_not_ge fun h ↦ ?_
  have h0 : 0 < Real.exp (-a) := Real.exp_pos _
  have h1 : Real.exp (-a) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h2 : Real.exp (2 * a) * Real.exp (-a) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h3 : 0 < Real.exp (2 * a) := Real.exp_pos _
  nlinarith

/-- The conformal metric `g_x(v, w) = e^{2 f(x)} ⟪v, w⟫` on the tangent spaces of `ConfPlane`,
pointwise (no regularity in `x` is claimed). -/
def conformalMetric (f : ConfPlane → ℝ) :
    RiemannianMetric (fun x : ConfPlane ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) where
  inner x := Real.exp (2 * f x) •
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  symm x v w := by
    change Real.exp (2 * f x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w =
      Real.exp (2 * f x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ w v
    exact congrArg (Real.exp (2 * f x) * ·)
      (real_inner_comm (F := EuclideanSpace ℝ (Fin 2)) w v)
  pos x v hv := by
    change 0 < Real.exp (2 * f x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v v
    exact mul_pos (Real.exp_pos _) (real_inner_self_pos.2 hv)
  continuousAt x := by
    change ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * f x) * inner ℝ v v) 0
    exact (continuous_const.mul (continuous_id.inner continuous_id)).continuousAt
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ
      {v : EuclideanSpace ℝ (Fin 2) | Real.exp (2 * f x) * inner ℝ v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 2))
      (Real.exp (-f x))).subset fun v hv ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_lt_of_exp_mul_inner_lt (f x) v hv

/-- The conformal metric reads `e^{2 f(x)} ⟪v, w⟫`. -/
theorem conformalMetric_inner (f : ConfPlane → ℝ) (x : ConfPlane)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (conformalMetric f).inner x v w =
      Real.exp (2 * f x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w :=
  rfl

/-- The inverse trivialization of the tangent bundle of `ConfPlane` is the identity, as on `ℝ²`. -/
theorem symmL_trivializationAt (x y : ConfPlane) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : ConfPlane → Type) x).symmL ℝ y =
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (Set.mem_univ y)]
  exact TangentBundle.coordChange_model_space (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 2)) x y y

/-- The conformal metric `g_x = e^{2 f(x)} ⟪·, ·⟫` is smooth in `x` when `2f` is smooth. -/
def conformalSmoothMetric (f : ConfPlane → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ fun x ↦ 2 * f x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : ConfPlane ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) where
  inner := (conformalMetric f).inner
  symm := (conformalMetric f).symm
  pos := (conformalMetric f).pos
  isVonNBounded := (conformalMetric f).isVonNBounded
  contMDiff x := by
    rw [contMDiffAt_section]
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∞
        (fun y ↦ Real.exp (2 * f y) • B) x :=
      ((Real.contDiff_exp.contMDiff.comp hf) x).smul contMDiffAt_const
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply, smul_apply,
      smul_eq_mul, symmL_trivializationAt]
    rw [Trivialization.linearMapAt_apply, if_pos ⟨Set.mem_univ y, Set.mem_univ y⟩]
    simp only [conformalMetric, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      symmL_trivializationAt, ContinuousLinearMap.id_comp, B]
    rfl

/-- The conformal factor `f(x) = x₀² / 2`: the metric `e^{x₀²}(dx² + dy²)` has Gaussian curvature
`-e^{-x₀²} Δf = -e^{-x₀²} ≠ 0`, so it is not flat (the curvature is not computed here). -/
def bumpFactor (x : ConfPlane) : ℝ :=
  (show EuclideanSpace ℝ (Fin 2) from x) 0 ^ 2 / 2

/-- `2f = x₀²` is smooth. -/
theorem contMDiff_two_bumpFactor :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ fun x : ConfPlane ↦ 2 * bumpFactor x := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦
      2 * ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x ^ 2 / 2) :=
    contDiff_const.mul ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).pow
      2).div_const (2 : ℝ))
  exact contMDiff_iff_contDiff.2 h

/-- The metric `e^{x₀²}(dx² + dy²)` on the tangent spaces of `ConfPlane`. -/
scoped instance riemannianBundle :
    RiemannianBundle (fun x : ConfPlane ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ⟨(conformalSmoothMetric bumpFactor contMDiff_two_bumpFactor).toRiemannianMetric⟩

/-- The metric `e^{x₀²}(dx² + dy²)` is smooth. -/
scoped instance isContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : ConfPlane ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ⟨⟨(conformalSmoothMetric bumpFactor contMDiff_two_bumpFactor).inner,
    (conformalSmoothMetric bumpFactor contMDiff_two_bumpFactor).contMDiff, fun _ _ _ ↦ rfl⟩⟩

/-- On `ConfPlane` the inner product of tangent vectors is `e^{x₀²} ⟪v, w⟫`. -/
theorem inner_tangentSpace (x : ConfPlane)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    inner ℝ v w = Real.exp (2 * bumpFactor x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w :=
  rfl

/-- The point `(1, 0)` of `ConfPlane`. -/
def onePoint : ConfPlane :=
  (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))

/-- Orthonormality bites on `ConfPlane`: at the point `(1, 0)` the coordinate vector `e₀` is not
a unit vector (its square length is `e ≠ 1`), so the standard frame of `ℝ²` is not orthonormal
there, unlike on the flat plane. -/
theorem inner_single_ne_one :
    @inner ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) onePoint) _
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ≠ (1 : ℝ) := by
  refine (inner_tangentSpace onePoint _ _).trans_ne ?_
  have h1 : bumpFactor onePoint = 1 / 2 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 / 2 = 1 / 2
    rw [PiLp.single_apply, if_pos rfl]
    norm_num
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 1 := by
    rw [EuclideanSpace.inner_single_right, PiLp.single_apply, if_pos rfl]
    norm_num
  rw [h1, h2, mul_one]
  norm_num

/-- A tangent vector of `ConfPlane` read as a vector of `ℝ²`. -/
def toE2 (x : ConfPlane) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    EuclideanSpace ℝ (Fin 2) :=
  v

/-- The isometry `T_x ConfPlane ≃ ℝ²`, `v ↦ e^{f(x)} v`, for the metric `e^{2f} ⟪·, ·⟫`. -/
def scaleIso (x : ConfPlane) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := Real.exp (bumpFactor x) • toE2 x v
  invFun v := Real.exp (-bumpFactor x) • v
  map_add' v w := smul_add _ (toE2 x v) (toE2 x w)
  map_smul' c v := smul_comm (Real.exp (bumpFactor x)) c (toE2 x v)
  left_inv v := by
    change Real.exp (-bumpFactor x) • Real.exp (bumpFactor x) • toE2 x v = v
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rfl
  right_inv v := by
    change Real.exp (bumpFactor x) • Real.exp (-bumpFactor x) • v = v
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  norm_map' v := by
    change ‖Real.exp (bumpFactor x) • toE2 x v‖ = ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eq_sqrt_real_inner v,
      inner_tangentSpace, norm_eq_sqrt_real_inner (toE2 x v),
      Real.sqrt_mul (Real.exp_pos _).le,
      show Real.exp (2 * bumpFactor x) = Real.exp (bumpFactor x) ^ 2 by
        rw [sq, ← Real.exp_add, two_mul],
      Real.sqrt_sq (Real.exp_pos _).le]
    rfl

end Canon.Models.ConformalPlaneHn
