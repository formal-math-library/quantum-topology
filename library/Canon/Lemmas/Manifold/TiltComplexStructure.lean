import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-!
# A one-parameter family of real endomorphisms of `ℂ` squaring to `-1`

For a real number `a`, the real-linear endomorphism `Complex.tiltOp a` of `ℂ` has matrix
`!![a, -(1 + a ^ 2); 1, -a]` in the basis `1, i`. It squares to `-1` for every `a`, and at `a = 0`
it is multiplication by `i`. A field `x ↦ tiltOp (f x)` is as regular as the function `f`, which
gives fields of endomorphisms squaring to `-1` of any prescribed regularity.

## Main results

* `LinearMap.span_pair_eq_top_of_apply_apply_eq_neg`: on a real plane, a nonzero vector `v` and
  its image under an endomorphism squaring to `-1` span the plane.
* `Complex.tiltOp`, `Complex.tiltOp_apply`, `Complex.tiltOp_zero_apply`.
* `Complex.tiltOp_tiltOp`: `tiltOp a (tiltOp a v) = -v`.
* `Complex.contDiff_tiltOp_comp`, `Complex.differentiableAt_of_tiltOp_comp`,
  `Complex.continuousAt_of_tiltOp_comp`: the field `x ↦ tiltOp (f x)` is `C^n`, differentiable or
  continuous at a point exactly as `f` is.
* `Complex.not_differentiableAt_abs_re`, `Complex.not_continuousAt_ite_re`: the functions
  `x ↦ |re x|` and `x ↦ if re x < 0 then 0 else 1` at the origin.
-/

open scoped ContDiff Topology

/-- On a real vector space of dimension two, a nonzero vector `v` and its image `A v` under an
endomorphism `A` with `A ∘ A = -1` span the space. -/
theorem LinearMap.span_pair_eq_top_of_apply_apply_eq_neg {V : Type*} [AddCommGroup V]
    [Module ℝ V] (hV : Module.finrank ℝ V = 2) (A : V →ₗ[ℝ] V) (hA : ∀ w, A (A w) = -w) {v : V}
    (hv : v ≠ 0) : Submodule.span ℝ {v, A v} = ⊤ := by
  have hli : LinearIndependent ℝ ![v, A v] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a • A v - b • v = 0 := by
      have h := congrArg A hab
      rw [map_add, map_smul, map_smul, hA, map_zero, smul_neg] at h
      rw [sub_eq_add_neg]
      exact h
    have h2 : (a * a + b * b) • v = 0 := by
      have e1 : (a * a + b * b) • v = a • (a • v + b • A v) - b • (a • A v - b • v) := by module
      rw [e1, hab, h1, smul_zero, smul_zero, sub_zero]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    · exact absurd h3 hv
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hV])
  rw [Matrix.range_cons_cons_empty] at hspan
  exact hspan

namespace Complex

/-- The real-linear endomorphism of `ℂ` with matrix `!![a, -(1 + a ^ 2); 1, -a]` in the basis
`1, i`. -/
noncomputable def tiltOp (a : ℝ) : ℂ →L[ℝ] ℂ :=
  (a • reCLM - (1 + a ^ 2) • imCLM).smulRight (1 : ℂ) + (reCLM - a • imCLM).smulRight I

/-- The real part of `tiltOp a v` is `a * v.re - (1 + a ^ 2) * v.im`, and its imaginary part is
`v.re - a * v.im`. -/
theorem tiltOp_apply (a : ℝ) (v : ℂ) :
    tiltOp a v = ⟨a * v.re - (1 + a ^ 2) * v.im, v.re - a * v.im⟩ := by
  apply Complex.ext <;> simp [tiltOp, -ofReal_pow]

/-- At `a = 0` the operator is multiplication by `i`. -/
theorem tiltOp_zero_apply (v : ℂ) : tiltOp 0 v = I * v := by
  rw [tiltOp_apply]
  apply Complex.ext <;> simp

/-- The operator squares to `-1`. -/
theorem tiltOp_tiltOp (a : ℝ) (v : ℂ) : tiltOp a (tiltOp a v) = -v := by
  rw [tiltOp_apply, tiltOp_apply]
  apply Complex.ext
  · simp only [neg_re]; ring
  · simp only [neg_im]; ring

/-- The operator `tiltOp a` sends `1` to `a + i`. -/
theorem tiltOp_one (a : ℝ) : tiltOp a 1 = ⟨a, 1⟩ := by
  rw [tiltOp_apply]
  apply Complex.ext <;> simp

/-- The field `x ↦ tiltOp (f x)` is `C^n` when `f` is. -/
theorem contDiff_tiltOp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {f : E → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun x ↦ tiltOp (f x) := by
  unfold tiltOp
  fun_prop

/-- The parameter is recovered from the operator: `a = re (tiltOp a 1)`. -/
theorem re_tiltOp_one (a : ℝ) : (tiltOp a 1).re = a := by
  rw [tiltOp_one]

/-- If the field `x ↦ tiltOp (f x)` is differentiable at a point, so is `f`. -/
theorem differentiableAt_of_tiltOp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : DifferentiableAt ℝ (fun y ↦ tiltOp (f y)) x) :
    DifferentiableAt ℝ f x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ reCLM ((tiltOp (f y)) 1)) x :=
    reCLM.differentiableAt.comp x (h.clm_apply (differentiableAt_const _))
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (re_tiltOp_one (f y)).symm)

/-- If the field `x ↦ tiltOp (f x)` is continuous at a point, so is `f`. -/
theorem continuousAt_of_tiltOp_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} (h : ContinuousAt (fun y ↦ tiltOp (f y)) x) : ContinuousAt f x := by
  have h1 : ContinuousAt (fun y ↦ reCLM ((tiltOp (f y)) 1)) x :=
    reCLM.continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp h)
  exact h1.congr (Filter.Eventually.of_forall fun y ↦ re_tiltOp_one (f y))

/-- The function `x ↦ |re x|` on `ℂ` is not differentiable at the origin. -/
theorem not_differentiableAt_abs_re : ¬ DifferentiableAt ℝ (fun x : ℂ ↦ |x.re|) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ |(ofRealCLM t).re|) 0 :=
    DifferentiableAt.comp (f := ofRealCLM) (g := fun x : ℂ ↦ |x.re|) (0 : ℝ)
      (by simpa using h) ofRealCLM.differentiableAt
  exact not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp))

/-- The step function `x ↦ if re x < 0 then 0 else 1` on `ℂ` is not continuous at the origin. -/
theorem not_continuousAt_ite_re :
    ¬ ContinuousAt (fun x : ℂ ↦ if x.re < 0 then (0 : ℝ) else 1) 0 := by
  intro h
  have h1 : Filter.Tendsto (fun t : ℝ ↦ if ((t : ℂ)).re < 0 then (0 : ℝ) else 1) (𝓝[<] 0)
      (𝓝 (if (0 : ℂ).re < 0 then (0 : ℝ) else 1)) :=
    (h.tendsto.comp (continuous_ofReal.tendsto' 0 0 rfl)).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun t : ℝ ↦ if ((t : ℂ)).re < 0 then (0 : ℝ) else 1) (𝓝[<] 0)
      (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      simp only [ofReal_re]; rw [if_pos (Set.mem_Iio.1 ht)])
  have h3 := tendsto_nhds_unique h1 h2
  simp at h3

end Complex
