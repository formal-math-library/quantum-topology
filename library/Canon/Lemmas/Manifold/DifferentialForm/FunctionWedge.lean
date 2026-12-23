/-
The calculus of a real function and a differential form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm

/-!
# Functions times forms, and wedges with differentials of functions

For real functions `f` and real forms `a` on a manifold, this file gives the rule
`d (df ∧ a) = -(df ∧ da)`, where `∧` is `Manifold.wedgeOne` for the product of real numbers.

## Main result

* `Manifold.extDeriv_differential_wedge`: `d (df ∧ a) = -(df ∧ da)`.
-/

open Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f g : M → ℝ} {k : ℕ}

/-- The wedge of the differential of a smooth function with a smooth form is smooth. -/
theorem IsSmoothForm.differential_wedge (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    IsSmoothForm I (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) a) :=
  IsSmoothForm.wedgeOne _ (isSmoothForm_differential hf) ha

/-- The differential of a product of functions. -/
theorem differential_mul (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hg : MDifferentiable I 𝓘(ℝ, ℝ) g):
    differential I (fun x => f x * g x) =
      (fun x => f x • differential I g x) + fun x => g x • differential I f x := by
  funext x
  ext v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have hfg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f y * g y) x := (hf x).mul (hg x)
  have hd := (hf x).hasMFDerivAt.mul (hg x).hasMFDerivAt
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, hv, differential_apply hfg, differential_apply (hf x),
    differential_apply (hg x)]
  exact congrArg (fun L : E →L[ℝ] ℝ => L (v 0)) hd.mfderiv

/-- `d (df ∧ a) = -(df ∧ da)`. -/
theorem extDeriv_differential_wedge (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I a) :
    extDeriv I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) a) =
      -wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) (extDeriv I a) := by
  have h1 := extDeriv_fun_smul hf ha.extDeriv
  have h2 := extDeriv_add (ha.differential_wedge hf) (ha.extDeriv.fun_smul hf)
  rw [← extDeriv_fun_smul hf ha, extDeriv_extDeriv (ha.fun_smul hf), h1, extDeriv_extDeriv ha] at h2
  have h3 : (fun x => f x • (0 : (y : M) → TangentSpace I y [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) x) = 0 :=
    funext fun x => smul_zero _
  rw [h3, add_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

end Manifold
