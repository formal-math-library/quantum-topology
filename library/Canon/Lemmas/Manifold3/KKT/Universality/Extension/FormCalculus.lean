/-
Further rules for forms smooth on a subset of a manifold.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge

/-!
# Products with functions of forms smooth on a subset

The product of a form smooth on a set with a function smooth at its points is smooth there, and
where the function is locally constant the derivative of the product is the multiple of the
derivative.

## Main results

* `Manifold.IsSmoothFormOn.smul_fun`: smoothness of the product.
* `Manifold.IsSmoothFormOn.extDeriv_smul_fun_of_eventually`: its derivative where the function
  is locally constant.
* `Manifold.IsSmoothFormOn.extDeriv_smul_fun_apply`: the Leibniz rule at a point.
* `Manifold.pullback_pullback_at`: pull-backs compose at a point.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {U : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {f : M → ℝ}

/-- The product of a form smooth on a set with a function smooth at its points is smooth there. -/
theorem IsSmoothFormOn.smul_fun_at (h : IsSmoothFormOn I U η)
    (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    IsSmoothFormOn I U fun x => f x • η x := fun x hx => by
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => f ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := (contMDiffAt_iff.1 (hf x hx)).2
  refine (h1.smul (h x hx)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) ?_ <;>
    exact ContinuousAlternatingMap.ext fun v => rfl

/-- The product of a form smooth on a set with a smooth function is smooth there. -/
theorem IsSmoothFormOn.smul_fun (h : IsSmoothFormOn I U η) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothFormOn I U fun x => f x • η x :=
  h.smul_fun_at fun x _ => hf x

/-- Where the function is locally constant, the derivative of the product is the multiple of
that of the form. -/
theorem extDeriv_smul_fun_of_eventually {x : M} {c : ℝ} (hc : ∀ᶠ y in 𝓝 x, f y = c) :
    Manifold.extDeriv I (fun y => f y • η y) x = c • Manifold.extDeriv I η x := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hc
  rw [extDeriv_congr_of_eqOn (η' := c • η) hWo (fun y hy => by
    ext v
    show f y * η y v = c * η y v
    rw [hW y hy]) hxW, Manifold.extDeriv_smul]
  rfl

/-- **The Leibniz rule at a point** of an open set on which the form is smooth. -/
theorem IsSmoothFormOn.extDeriv_smul_fun_apply (h : IsSmoothFormOn I U η) {x : M} (hx : x ∈ U)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    Manifold.extDeriv I (fun y => f y • η y) x =
      wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I f) η x +
        f x • Manifold.extDeriv I η x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ) hf
    ((h x hx).differentiableWithinAt (by simp)) v).trans ?_
  rw [ContinuousAlternatingMap.add_apply, wedgeOne_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [differential_apply hf]
  rfl

section Composition

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J' : ModelWithCorners ℝ E₂ H₂}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₂ P]

omit [IsManifold I ∞ M] in
/-- The composite of the pull-backs along maps differentiable at a point and at its image is
there the pull-back along the composite map. -/
theorem pullback_pullback_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → N} {h : N → P} {x : M} (hh : MDifferentiableAt J J' h (g x))
    (hg : MDifferentiableAt I J g x) (θ : (z : P) → TangentSpace J' z [⋀^Fin k]→L[ℝ] V) :
    pullback I J g (pullback J J' h θ) x = pullback I J' (fun y => h (g y)) θ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply, pullback_apply, show (fun y => h (g y)) = h ∘ g from rfl,
    mfderiv_comp x hh hg]
  rfl

end Composition

end Manifold
