import Canon.Geometry.Manifold.LieGroup.DressingAction
import Canon.Lemmas.Manifold.UnitsTranslation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Integral curves in the group of units of a real normed algebra

The group of units `Rˣ` of a complete normed algebra `R` over `ℝ` is a Lie group modelled on `R`,
with the inclusion into `R` as its only chart.

* `Units.hasMFDerivWithinAt_curve_iff`: a curve in `Rˣ` is differentiable as a map of manifolds
  exactly when it is continuous and differentiable when read in `R`.
* `Units.eq_of_isMIntegralCurveOn_of_eq_zero`: an integral curve along which the vector field
  vanishes is constant.
* `Units.pos_of_continuousOn`: a continuous curve in `ℝˣ` that starts at a positive number ends
  at a positive number.
* `Units.expCurve`: the curve `s ↦ exp (b s)` in `ℝˣ`.
* `LieGroup.rMatrixVectorField_dual_zero`: the vector field of the zero linear form vanishes.
* `LieGroup.rMatrixVectorField_real_units`: in `ℝˣ` with `r = a (1 ⊗ 1)` the dressing vector
  field of `ξ` is `g ↦ 2 a ξ(1) g`.
* `LieGroup.isMIntegralCurveOn_expCurve`: the curve `s ↦ exp (2 a ξ(1) s)` is an integral curve
  of that dressing vector field.
* `LieGroup.exists_isMIntegralCurveOn_of_pos`: for `a ≠ 0` every positive number is reached from
  `1` along such a curve.
-/

open scoped Manifold TensorProduct

namespace Units

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- A curve in the units has derivative `L` within `s` at `τ` as a map of manifolds exactly when it
is continuous there and, read in the algebra, has derivative `L`. -/
theorem hasMFDerivWithinAt_curve_iff {γ : ℝ → Rˣ} {s : Set ℝ} {τ : ℝ} {L : ℝ →L[ℝ] R} :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) γ s τ L ↔
      ContinuousWithinAt γ s τ ∧ HasFDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R)) L s τ := by
  simp only [HasMFDerivWithinAt, writtenInExtChartAt, extChartAt, Function.comp_def,
    chartAt_self_eq, and_congr_right_iff]
  intro _
  simp
  exact Iff.rfl

/-- An integral curve on `[0, T]` in the units along which the vector field vanishes ends where
it starts. -/
theorem eq_of_isMIntegralCurveOn_of_eq_zero {γ : ℝ → Rˣ}
    {v : (x : Rˣ) → TangentSpace 𝓘(ℝ, R) x} {T : ℝ} (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ v (Set.Icc 0 T)) (hv : ∀ s ∈ Set.Icc 0 T, (v (γ s) : R) = 0) :
    γ T = γ 0 := by
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R)) 0
      (Set.Icc 0 T) s := by
    intro s hs
    have h : HasFDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R))
        (ContinuousLinearMap.toSpanSingleton ℝ (v (γ s) : R)) (Set.Icc 0 T) s :=
      (hasMFDerivWithinAt_curve_iff.1 (hγ s hs)).2
    exact (congrArg (fun z : R => HasFDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R))
      (ContinuousLinearMap.toSpanSingleton ℝ z) (Set.Icc 0 T) s) (hv s hs)).mp h
  have hc : ContinuousOn (fun u : ℝ => ((γ u : Rˣ) : R)) (Set.Icc 0 T) := fun s hs =>
    (hd s hs).continuousWithinAt
  have key := constant_of_has_deriv_right_zero hc (fun s hs =>
    (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) T ⟨hT, le_rfl⟩
  exact Units.ext key

/-- A curve in `ℝˣ` that is continuous on `[0, T]` and starts at a positive number ends at a
positive number: it cannot pass through zero. -/
theorem pos_of_continuousOn {γ : ℝ → ℝˣ} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ContinuousOn γ (Set.Icc 0 T)) (h0 : 0 < ((γ 0 : ℝˣ) : ℝ)) : 0 < ((γ T : ℝˣ) : ℝ) := by
  by_contra hneg
  have hc : ContinuousOn (fun u : ℝ => ((γ u : ℝˣ) : ℝ)) (Set.Icc 0 T) :=
    Units.continuous_val.comp_continuousOn hγ
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hT hc ⟨not_lt.1 hneg, h0.le⟩
  exact (γ s).ne_zero hs

/-- The curve `s ↦ exp (b s)` in the multiplicative group of the real numbers. -/
noncomputable def expCurve (b : ℝ) (s : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp (b * s)) (Real.exp_ne_zero _)

theorem expCurve_zero (b : ℝ) : expCurve b 0 = 1 := by
  ext
  simp [expCurve]

theorem expCurve_log_one {g : ℝˣ} (hg : 0 < (g : ℝ)) : expCurve (Real.log g) 1 = g := by
  ext
  simp [expCurve, Real.exp_log hg]

theorem continuous_expCurve (b : ℝ) : Continuous (expCurve b) := by
  refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

end Units

namespace LieGroup

/-- The vector field of the zero linear form vanishes. -/
theorem rMatrixVectorField_dual_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (r : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G) (h : G) :
    rMatrixVectorField r (0 : Module.Dual 𝕜 (GroupLieAlgebra I G)) h = 0 := by
  have a1 : leftRightAdjointVectorFields.right (0 : GroupLieAlgebra I G) h = 0 := map_zero _
  have a2 : mulInvariantVectorField (-(0 : GroupLieAlgebra I G)) h = 0 :=
    (congrArg (fun w => mulInvariantVectorField w h) neg_zero).trans
      (map_zero (mfderiv I I (fun a : G => h * a) 1))
  simp only [rMatrixVectorField, LinearMap.rTensor_zero, LinearMap.lTensor_zero,
    LinearMap.zero_apply, map_zero, a1, a2, sub_zero]

/-- In `GL₁(ℝ) = ℝˣ` with `r = a (1 ⊗ 1)` the dressing vector field of `ξ` is `g ↦ 2 a ξ(1) g`. -/
theorem rMatrixVectorField_real_units (a : ℝ) (ξ : Module.Dual ℝ ℝ) (g : ℝˣ) :
    (rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) ξ g : ℝ) =
      2 * a * ξ 1 * (g : ℝ) := by
  have e1 : TensorProduct.lid ℝ ℝ (ξ.rTensor ℝ (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)))) = a * ξ 1 := by
    simp
  have e2 : TensorProduct.rid ℝ ℝ (ξ.lTensor ℝ (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)))) = a * ξ 1 := by
    simp
  have key : (a * ξ 1) * (g : ℝ) - (g : ℝ) * (-(a * ξ 1)) = 2 * a * ξ 1 * (g : ℝ) := by ring
  exact (congrArg₂ (fun u v : ℝ => u - v)
    ((congrArg (fun z : ℝ => (leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) z g : ℝ))
      e1).trans (Units.mfderiv_mul_right_apply g 1 (a * ξ 1)))
    ((congrArg (fun z : ℝ => (mulInvariantVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (-z) g : ℝ))
      e2).trans (Units.mfderiv_mul_left_apply g 1 (-(a * ξ 1))))).trans key

/-- In `GL₁(ℝ) = ℝˣ` with `r = a (1 ⊗ 1)` the curve `s ↦ exp (2 a ξ(1) s)` is an integral curve
of the dressing vector field of `ξ`. -/
theorem isMIntegralCurveOn_expCurve (a : ℝ) (ξ : Module.Dual ℝ ℝ) (s : Set ℝ) :
    IsMIntegralCurveOn (Units.expCurve (2 * a * ξ 1))
      (rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) ξ) s := by
  intro τ _
  refine Units.hasMFDerivWithinAt_curve_iff.2
    ⟨(Units.continuous_expCurve _).continuousWithinAt, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => Real.exp (2 * a * ξ 1 * u))
      (Real.exp (2 * a * ξ 1 * τ) * (2 * a * ξ 1 * 1)) τ :=
    (Real.hasDerivAt_exp (2 * a * ξ 1 * τ)).comp τ ((hasDerivAt_id τ).const_mul (2 * a * ξ 1))
  have key : 2 * a * ξ 1 * Real.exp (2 * a * ξ 1 * τ) =
      Real.exp (2 * a * ξ 1 * τ) * (2 * a * ξ 1 * 1) := by ring
  have e : (rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) ξ
      (Units.expCurve (2 * a * ξ 1) τ) : ℝ) =
      Real.exp (2 * a * ξ 1 * τ) * (2 * a * ξ 1 * 1) :=
    (rMatrixVectorField_real_units a ξ (Units.expCurve (2 * a * ξ 1) τ)).trans key
  have h : HasFDerivWithinAt (fun u : ℝ => Real.exp (2 * a * ξ 1 * u))
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (2 * a * ξ 1 * τ) * (2 * a * ξ 1 * 1)))
      s τ := hd.hasDerivWithinAt (s := s)
  exact (congrArg (fun z : ℝ => HasFDerivWithinAt (fun u : ℝ => Real.exp (2 * a * ξ 1 * u))
    (ContinuousLinearMap.toSpanSingleton ℝ z) s τ) e.symm).mp h

/-- In `GL₁(ℝ) = ℝˣ` with `r = a (1 ⊗ 1)`, where `a ≠ 0`, every positive number `g` is the value
at time `1` of an integral curve of a dressing vector field that starts at `1`. -/
theorem exists_isMIntegralCurveOn_of_pos {a : ℝ} (ha : a ≠ 0) {g : ℝˣ} (hg : 0 < (g : ℝ)) :
    ∃ (ξ : Module.Dual ℝ ℝ) (γ : ℝ → ℝˣ),
      IsMIntegralCurveOn γ
        (rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) ξ)
        (Set.Icc 0 1) ∧ γ 0 = 1 ∧ γ 1 = g := by
  have h : 2 * a * ((Real.log g / (2 * a)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 1 = Real.log g := by
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    field_simp
  refine ⟨(Real.log g / (2 * a)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ), _,
    isMIntegralCurveOn_expCurve a _ _, Units.expCurve_zero _, ?_⟩
  rw [h]
  exact Units.expCurve_log_one hg

end LieGroup
