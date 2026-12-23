/-
Velocity vectors of closed curves parametrised by the unit circle.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Velocity vectors of closed curves

A closed curve in a manifold `M` is given as a map `γ : Circle → M` from the unit circle of the
complex plane.  Its velocity at the point `z` is the derivative at `t = 0` of the curve
`t ↦ γ (z * exp (i t))`, for which the circle is run through counterclockwise at unit speed.
This file shows that the velocity vector, as a point of the tangent bundle, depends continuously
on `z` as soon as the periodic curve `t ↦ γ (exp (i t))` is continuously differentiable.

## Main results

* `Manifold.isQuotientMap_circleExp`: `Circle.exp` is a quotient map.
* `Manifold.circleVelocity_exp_eq_tangentMap`: the velocity at `exp (i s)` is the velocity at
  time `s` of the periodic curve.
* `Manifold.circleVelocity_ne_zero`: the velocity vanishes nowhere if the derivative of the
  periodic curve vanishes nowhere.
* `Manifold.continuous_circleVelocity_of_contMDiff`: continuity of the velocity vector.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The exponential map `t ↦ exp (i t)` from the real line onto the unit circle is a quotient
map. -/
theorem isQuotientMap_circleExp : Topology.IsQuotientMap Circle.exp := by
  have h : (Circle.exp : ℝ → Circle) =
      AddCircle.homeomorphCircle' ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) := by
    funext x
    rfl
  rw [h]
  exact AddCircle.homeomorphCircle'.isQuotientMap.comp isQuotientMap_quotient_mk'

/-- The section `t ↦ (t, 1)` of the tangent bundle of the real line is continuous. -/
theorem continuous_unitSection :
    Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  have h : (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm ∘
        fun t : ℝ => ((t, (1 : ℝ)) : ModelProd ℝ ℝ) := by
    funext t
    rfl
  rw [h]
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (by fun_prop)

/-- The velocity vector of the closed curve `γ` at the point `exp (i s)` of the circle is the
velocity at time `s` of the periodic curve `t ↦ γ (exp (i t))`. -/
theorem circleVelocity_exp_eq_tangentMap (γ : Circle → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ => γ (Circle.exp t)) (s : ℝ) :
    (⟨γ (Circle.exp s),
        mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) 0 (1 : ℝ)⟩ :
      TangentBundle I M) =
      tangentMap 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) ⟨s, (1 : ℝ)⟩ := by
  have h1 : (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) =
      (fun t : ℝ => γ (Circle.exp t)) ∘ (fun t : ℝ => t + s) := by
    funext t
    simp [Circle.exp_add, mul_comm]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (0 + s) :=
    (hγ.mdifferentiable (by simp)) _
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + s) 0
      (ContinuousLinearMap.id ℝ ℝ) := by
    have : HasFDerivAt (fun t : ℝ => t + s) (ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id 0).add_const s
    exact this.hasMFDerivAt
  have h2 := hd.hasMFDerivAt.comp 0 hs
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) 0 =
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (0 + s)).comp
        (ContinuousLinearMap.id ℝ ℝ) := by
    rw [h1]
    exact h2.mfderiv
  refine Bundle.TotalSpace.ext rfl ?_
  have h4 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) 0 (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (0 + s)) (1 : ℝ) := by
    rw [h3]
    rfl
  show HEq (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) 0 (1 : ℝ)) _
  rw [h4, zero_add]
  rfl

/-- The velocity vector at `exp (i s)` of a closed curve `γ` is the derivative at time `s` of the
periodic curve `t ↦ γ (exp (i t))`. -/
theorem mfderiv_circle_mul_exp (γ : Circle → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ => γ (Circle.exp t)) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp s * Circle.exp t)) 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) s (1 : ℝ) :=
  congrArg (fun v : TangentBundle I M => (v.2 : E)) (circleVelocity_exp_eq_tangentMap γ hγ s)

/-- A closed curve whose periodic parametrisation `t ↦ γ (exp (i t))` has nowhere vanishing
derivative has nonzero velocity at every point of the circle. -/
theorem circleVelocity_ne_zero (γ : Circle → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (z : Circle) : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (z * Circle.exp t)) 0 (1 : ℝ) ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  intro h0
  refine hreg s (ContinuousLinearMap.ext_ring ?_)
  exact (mfderiv_circle_mul_exp γ hγ s).symm.trans h0

/-- The velocity vector of a closed curve `γ`, as a point of the tangent bundle, depends
continuously on the point of the circle, if the periodic curve `t ↦ γ (exp (i t))` is
continuously differentiable. -/
theorem continuous_circleVelocity_of_contMDiff [IsManifold I 1 M] (γ : Circle → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t : ℝ => γ (Circle.exp t)) :
    Continuous fun z : Circle =>
      (⟨γ z, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (z * Circle.exp t)) 0 (1 : ℝ)⟩ :
        TangentBundle I M) := by
  rw [isQuotientMap_circleExp.continuous_iff]
  have h : (fun z : Circle =>
      (⟨γ z, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (z * Circle.exp t)) 0 (1 : ℝ)⟩ :
        TangentBundle I M)) ∘ Circle.exp =
      tangentMap 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) ∘
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
    funext s
    exact circleVelocity_exp_eq_tangentMap γ hγ s
  rw [h]
  exact (hγ.continuous_tangentMap le_rfl).comp continuous_unitSection

end Manifold
