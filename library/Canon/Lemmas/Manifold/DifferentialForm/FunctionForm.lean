/-
Functions as forms of degree zero.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# Functions as forms of degree zero

* `Manifold.functionForm`, `Manifold.differential`: the form of a function and its differential.
* `Manifold.extDeriv_fun_smul`: the Leibniz rule for the multiple of a form by a function.
-/

open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The form of degree zero of a real function. -/
def functionForm (f : M → ℝ) : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- The differential `df` of a real function, as a form of degree one. -/
def differential (f : M → ℝ) : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv I (functionForm I f)

variable {I} {f : M → ℝ} {k : ℕ}

/-- The form of degree zero of a smooth function is smooth. -/
theorem isSmoothForm_functionForm (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothForm I (functionForm I f) :=
  (isSmoothForm_constOfIsEmpty_iff f).2 hf

/-- The differential of a smooth function is smooth. -/
theorem isSmoothForm_differential (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothForm I (differential I f) :=
  (isSmoothForm_functionForm hf).extDeriv

/-- The differential on a tangent vector is the derivative of the function. -/
theorem differential_apply {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (v : TangentSpace I x) :
    differential I f x ![v] = mfderiv I 𝓘(ℝ, ℝ) f x v :=
  extDeriv_constOfIsEmpty_apply f x hf v

/-- The product of a smooth function and a smooth form is smooth. -/
theorem IsSmoothForm.fun_smul (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    IsSmoothForm I (fun x => f x • a x) :=
  IsSmoothForm.bilinear_comp (ContinuousLinearMap.mul ℝ ℝ) hf ha

/-- **The Leibniz rule** `d (f a) = df ∧ a + f da`. -/
theorem extDeriv_fun_smul (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    extDeriv I (fun x => f x • a x) =
      wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) a +
        fun x => f x • extDeriv I a x := by
  funext x
  ext v
  have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiable (by simp) x
  refine (extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ) hfx
    (ha.differentiableWithinAt x) v).trans ?_
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedgeOne_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [differential_apply hfx]
  rfl

end Manifold
