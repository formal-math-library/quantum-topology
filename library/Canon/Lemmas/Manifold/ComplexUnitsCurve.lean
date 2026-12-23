import Canon.Lemmas.Manifold.UnitsCurve
import Canon.Lemmas.Manifold.UnitsTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The multiplicative group of the complex numbers as a real Lie group

The group `ℂˣ` is a connected real Lie group modelled on `ℂ`, a torus, whose Lie algebra `ℂ` is
abelian.

* `Units.isClassicalTwist_complex`: the zero tensor is a classical twist for `1 ⊗ 1 + i ⊗ i`.
* `LieGroup.rMatrixVectorField_complex_units`: in `ℂˣ` with `r = 1 ⊗ 1 + i ⊗ i` the dressing
  vector field of `ξ` is `g ↦ 2 (ξ(1) + ξ(i) i) g`.
* `Units.complexExpCurve`: the curve `s ↦ exp (s w)` in `ℂˣ`.
* `LieGroup.isMIntegralCurveOn_complexExpCurve`: the curve `s ↦ exp (2 (ξ(1) + ξ(i) i) s)` is an
  integral curve of that dressing vector field.
* `LieGroup.exists_isMIntegralCurveOn_complex_units`: every element of `ℂˣ` is reached from `1`
  along such a curve.
-/

open scoped Manifold TensorProduct

namespace Units

/-- On the Lie algebra of `ℂˣ` as a real Lie group, which is abelian: the element
`1 ⊗ 1 + i ⊗ i` is nondegenerate, invariant and symmetric, and the zero tensor is a classical
twist for it. -/
theorem isClassicalTwist_complex :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) ℝ
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) 0 := by
  have hval : ∀ ξ : Module.Dual ℝ ℂ, TensorProduct.lid ℝ ℂ (ξ.rTensor ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I)) =
      ξ 1 • (1 : ℂ) + ξ Complex.I • Complex.I := by
    intro ξ
    simp
  have hc : TensorProduct.comm ℝ ℂ ℂ ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) =
      (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I := by
    simp
  have hb : Function.Bijective fun ξ : Module.Dual ℝ ℂ =>
      TensorProduct.lid ℝ ℂ (ξ.rTensor ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I)) := by
    refine ⟨fun ξ η h => ?_, fun y => ?_⟩
    · have h' := ((hval ξ).symm.trans h).trans (hval η)
      have h1 : ξ 1 = η 1 := by simpa using congrArg Complex.re h'
      have h2 : ξ Complex.I = η Complex.I := by simpa using congrArg Complex.im h'
      refine LinearMap.ext fun x => ?_
      have hx : ∀ ζ : Module.Dual ℝ ℂ, ζ x = x.re * ζ 1 + x.im * ζ Complex.I := fun ζ => by
        have e : x = x.re • (1 : ℂ) + x.im • Complex.I := by
          apply Complex.ext <;> simp
        conv_lhs => rw [e]
        rw [map_add, map_smul, map_smul, _root_.smul_eq_mul, _root_.smul_eq_mul]
      rw [hx ξ, hx η, h1, h2]
    · refine ⟨y.re • Complex.reLm + y.im • Complex.imLm, (hval _).trans ?_⟩
      apply Complex.ext <;> simp
  exact LieAlgebra.isClassicalTwist_of_lie_eq_zero (lie_eq_zero_of_mul_comm mul_comm) hc hb
    (Submodule.zero_mem _)

/-- The curve `s ↦ exp (s w)` in the multiplicative group of the complex numbers. -/
noncomputable def complexExpCurve (w : ℂ) (s : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (s * w)) (Complex.exp_ne_zero _)

theorem complexExpCurve_zero (w : ℂ) : complexExpCurve w 0 = 1 := by
  ext
  simp [complexExpCurve]

theorem complexExpCurve_log_one (g : ℂˣ) : complexExpCurve (Complex.log g) 1 = g := by
  ext
  simp [complexExpCurve, Complex.exp_log g.ne_zero]

theorem continuous_complexExpCurve (w : ℂ) : Continuous (complexExpCurve w) := by
  refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)

end Units

namespace LieGroup

/-- In `ℂˣ` as a real Lie group with `r = 1 ⊗ 1 + i ⊗ i` the dressing vector field of `ξ` is
`g ↦ 2 (ξ(1) + ξ(i) i) g`. -/
theorem rMatrixVectorField_complex_units (ξ : Module.Dual ℝ ℂ) (g : ℂˣ) :
    (rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ξ g : ℂ) =
      2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I) * (g : ℂ) := by
  have e1 : TensorProduct.lid ℝ ℂ (ξ.rTensor ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I)) =
      (ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I := by
    simp
  have e2 : TensorProduct.rid ℝ ℂ (ξ.lTensor ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I)) =
      (ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I := by
    simp
  have key : ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I) * (g : ℂ) -
      (g : ℂ) * (-((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I)) =
      2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I) * (g : ℂ) := by ring
  exact (congrArg₂ (fun u v : ℂ => u - v)
    ((congrArg (fun z : ℂ => (leftRightAdjointVectorFields.right (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) z g : ℂ))
      e1).trans (Units.mfderiv_mul_right_apply g 1 _))
    ((congrArg (fun z : ℂ => (mulInvariantVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) (-z) g : ℂ))
      e2).trans (Units.mfderiv_mul_left_apply g 1 _))).trans key

/-- In `ℂˣ` as a real Lie group with `r = 1 ⊗ 1 + i ⊗ i` the curve
`s ↦ exp (2 (ξ(1) + ξ(i) i) s)` is an integral curve of the dressing vector field of `ξ`. -/
theorem isMIntegralCurveOn_complexExpCurve (ξ : Module.Dual ℝ ℂ) (s : Set ℝ) :
    IsMIntegralCurveOn
      (Units.complexExpCurve (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I)))
      (rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
        ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ξ) s := by
  intro τ _
  refine Units.hasMFDerivWithinAt_curve_iff.2
    ⟨(Units.continuous_complexExpCurve _).continuousWithinAt, ?_⟩
  have hd : HasDerivAt
      (fun u : ℝ => Complex.exp ((u : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))))
      (Complex.exp ((τ : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) *
        (1 * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I)))) τ :=
    (((hasDerivAt_id τ).ofReal_comp).mul_const _).cexp
  have key : 2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I) *
      Complex.exp ((τ : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) =
      Complex.exp ((τ : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) *
        (1 * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) := by ring
  have e : (rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ξ
      (Units.complexExpCurve (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I)) τ) : ℂ) =
      Complex.exp ((τ : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) *
        (1 * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) :=
    (rMatrixVectorField_complex_units ξ _).trans key
  have h : HasFDerivWithinAt
      (fun u : ℝ => Complex.exp ((u : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))))
      (ContinuousLinearMap.toSpanSingleton ℝ
        (Complex.exp ((τ : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))) *
          (1 * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I)))))
      s τ := hd.hasDerivWithinAt (s := s)
  exact (congrArg (fun z : ℂ => HasFDerivWithinAt
    (fun u : ℝ => Complex.exp ((u : ℂ) * (2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I))))
    (ContinuousLinearMap.toSpanSingleton ℝ z) s τ) e.symm).mp h

/-- In `ℂˣ` as a real Lie group with `r = 1 ⊗ 1 + i ⊗ i`, every element `g` is the value at
time `1` of an integral curve of a dressing vector field that starts at `1`. -/
theorem exists_isMIntegralCurveOn_complex_units (g : ℂˣ) :
    ∃ (ξ : Module.Dual ℝ ℂ) (γ : ℝ → ℂˣ),
      IsMIntegralCurveOn γ
        (rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
          ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ξ)
        (Set.Icc 0 1) ∧ γ 0 = 1 ∧ γ 1 = g := by
  have h : ∀ ξ : Module.Dual ℝ ℂ,
      ξ = ((Complex.log g).re / 2) • Complex.reLm + ((Complex.log g).im / 2) • Complex.imLm →
      2 * ((ξ 1 : ℂ) + (ξ Complex.I : ℂ) * Complex.I) = Complex.log g := by
    rintro ξ rfl
    apply Complex.ext <;> simp <;> ring
  refine ⟨((Complex.log g).re / 2) • Complex.reLm + ((Complex.log g).im / 2) • Complex.imLm, _,
    isMIntegralCurveOn_complexExpCurve _ _, Units.complexExpCurve_zero _, ?_⟩
  rw [h _ rfl]
  exact Units.complexExpCurve_log_one g

end LieGroup
