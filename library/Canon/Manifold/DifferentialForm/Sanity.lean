import Canon.Manifold.DifferentialForm
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.ScaleLineForm
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.OneFormBracket

/-!
# Tests for differential forms on a manifold

General facts: forms of degree zero are functions, smooth ones are the smooth functions, and the
exterior derivative of a function is its derivative; the exterior derivative of a smooth form is
smooth and `d ∘ d = 0`; composing the values with a linear map commutes with the exterior
derivative; on a normed space smooth forms are smooth maps and the exterior derivative is
Mathlib's; the wedge product has the expected values on one, two and three vectors, is
alternating, linear in each form, smooth for smooth forms, and is Mathlib's exterior product
`AlternatingMap.domCoprod` followed by the bilinear map on the values; the Leibniz rule
`d (f η) = df ∧ η + f dη` holds for a smooth function `f`, and `d (f dg) = df ∧ dg`.

The preferred charts are harmless: a form is smooth exactly when, for every point, the form read
in the chart at that point is smooth near the coordinates of the point, and for a smooth form
`dη` read in any chart is the exterior derivative of `η` read in that chart. The exterior derivative
commutes with pull-backs, and on vector fields `dη (X, Y) = X (η Y) - Y (η X) - η [X, Y]`.

Examples and values: the form `x dy` on the plane is smooth, `d (x dy) = dx ∧ dy` is the
determinant; a smooth function that is not analytic gives a smooth form; the derivative of the
coordinate of the half line at its boundary point, and of the segment `[0, 1]` at every point,
end points included; on the segment `dt` is a smooth one-form; on the unit sphere of `ℝ⁴`, a
closed three-manifold, the forms `dx₁`, `dx₂`, `dx₃` are smooth, closed and not zero, and their
wedge product is a smooth three-form that is not zero.

Non-examples: the absolute value is not a smooth form of degree zero, nor is the continuously
differentiable function `x * |x|`, and the family of linear forms that reads `v ↦ v 0` in every
preferred chart of the segment `[0, 1]` is not smooth, because the preferred chart at the right
end point reverses the direction. On the line with a second chart `x ↦ 2 x`, the form `dx` reads
`v ↦ v / 2` where that chart is preferred, and no other factor gives a smooth form.
-/

namespace Manifold.DifferentialFormSanity

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The zero form is smooth. -/
theorem isSmoothForm_zero_form :
    IsSmoothForm I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :=
  isSmoothForm_zero

/-- Sums and real multiples of smooth forms are smooth. -/
theorem isSmoothForm_add_smul {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (h' : IsSmoothForm I η') (c : ℝ) :
    IsSmoothForm I (η + c • η') :=
  h.add (h'.const_smul c)

/-- A function is a smooth form of degree zero exactly when it is a smooth function. -/
theorem isSmoothForm_function_iff (f : M → V) :
    IsSmoothForm I
        (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) ↔
      ContMDiff I 𝓘(ℝ, V) ∞ f :=
  isSmoothForm_constOfIsEmpty_iff f

/-- The exterior derivative of a differentiable function is its derivative. -/
theorem extDeriv_function (f : M → V) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (v : TangentSpace I x) :
    extDeriv I
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        ![v] = mfderiv I 𝓘(ℝ, V) f x v :=
  extDeriv_constOfIsEmpty_apply f x hf v

/-- The exterior derivative is linear on smooth forms. -/
theorem extDeriv_add_smul {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (h' : IsSmoothForm I η') (c : ℝ) :
    extDeriv I (η + c • η') = extDeriv I η + c • extDeriv I η' := by
  rw [extDeriv_add h (h'.const_smul c), extDeriv_smul]

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form and a function: `(α ∧ f) u = B (α u) f`. -/
theorem wedgeOne_function_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁) (f : M → V₂) (x : M)
    (u : TangentSpace I x) :
    wedgeOne I B α
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        ![u] = B (α x ![u]) (f x) :=
  wedgeOne_apply_zero B α _ x u

omit [IsManifold I ∞ M] in
/-- The wedge product of two one-forms: `(α ∧ β) (u, w) = B (α u) (β w) - B (α w) (β u)`. -/
theorem wedgeOne_oneForm_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₂) (x : M) (u w : TangentSpace I x) :
    wedgeOne I B α β x ![u, w] = B (α x ![u]) (β x ![w]) - B (α x ![w]) (β x ![u]) :=
  wedgeOne_apply_one B α β x u w

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form and a two-form:
`(α ∧ β) (u, v, w) = B (α u) (β (v, w)) - B (α v) (β (u, w)) + B (α w) (β (u, v))`. -/
theorem wedgeOne_twoForm_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V₂) (x : M) (u v w : TangentSpace I x) :
    wedgeOne I B α β x ![u, v, w] =
      B (α x ![u]) (β x ![v, w]) - B (α x ![v]) (β x ![u, w]) + B (α x ![w]) (β x ![u, v]) :=
  wedgeOne_apply_two B α β x u v w

omit [IsManifold I ∞ M] in
/-- For real-valued one-forms the wedge product is antisymmetric: `α ∧ β = -(β ∧ α)` on every
pair of tangent vectors; in particular `α ∧ α` vanishes on every pair. -/
theorem wedgeOne_real_antisymm (α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (u w : TangentSpace I x) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β x ![u, w] =
      -wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) β α x ![u, w] := by
  rw [wedgeOne_apply_one, wedgeOne_apply_one]
  simp only [ContinuousLinearMap.mul_apply']
  ring

omit [IsManifold I ∞ M] in
/-- The wedge product with a one-form is linear in the second form. -/
theorem wedgeOne_add_smul_right (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β β' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (c : ℝ) :
    wedgeOne I B α (β + c • β') = wedgeOne I B α β + c • wedgeOne I B α β' := by
  rw [wedgeOne_add_right, wedgeOne_smul_right]

omit [IsManifold I ∞ M] in
/-- The wedge product is linear in the one-form. -/
theorem wedgeOne_add_smul_left (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α α' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (c : ℝ) :
    wedgeOne I B (α + c • α') β = wedgeOne I B α β + c • wedgeOne I B α' β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := wedgeOne_apply B (α + c • α') β x v
  have h2 := wedgeOne_apply B α β x v
  have h3 := wedgeOne_apply B α' β x v
  change wedgeOne I B (α + c • α') β x v = wedgeOne I B α β x v + c • wedgeOne I B α' β x v
  rw [h1, h2, h3, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℤ) ^ (i : ℕ) • B (α x ![v i] + c • α' x ![v i]) (β x (Fin.removeNth i v)) = _
  rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_add, smul_comm]

omit [IsManifold I ∞ M] in
/-- For complex-valued forms multiplied by the product of `ℂ`: `(i α) ∧ (i β) = -(α ∧ β)`. -/
theorem wedgeOne_I_smul_I_smul (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) (fun x => Complex.I • α x)
        (fun x => Complex.I • β x) = -wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) α β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := wedgeOne_apply (ContinuousLinearMap.mul ℝ ℂ) (fun x => Complex.I • α x)
    (fun x => Complex.I • β x) x v
  have h2 := wedgeOne_apply (ContinuousLinearMap.mul ℝ ℂ) α β x v
  change wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) (fun x => Complex.I • α x)
    (fun x => Complex.I • β x) x v = -wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) α β x v
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℤ) ^ (i : ℕ) • ((Complex.I * α x ![v i]) * (Complex.I * β x (Fin.removeNth i v))) =
    -((-1 : ℤ) ^ (i : ℕ) • (α x ![v i] * β x (Fin.removeNth i v)))
  rw [← smul_neg]
  congr 1
  linear_combination (α x ![v i] * β x (Fin.removeNth i v)) * Complex.I_mul_I

/-- The exterior derivative of a smooth form is smooth. -/
theorem isSmoothForm_extDeriv {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) : IsSmoothForm I (extDeriv I η) :=
  h.extDeriv

/-- On a manifold, the exterior derivative of the exterior derivative of a smooth form
vanishes. -/
theorem extDeriv_extDeriv_eq_zero {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) : extDeriv I (extDeriv I η) = 0 :=
  Manifold.extDeriv_extDeriv h

/-- Composing the values of a smooth form with a continuous linear map gives a smooth form. -/
theorem isSmoothForm_compContinuousAlternatingMap (L : V →L[ℝ] V₁)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm I η) :
    IsSmoothForm I (fun x => L.compContinuousAlternatingMap (η x)) := fun x₀ =>
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k))
    L).contDiff.comp_contDiffOn (h x₀)

/-- The exterior derivative commutes with composing the values of a smooth form with a
continuous linear map. -/
theorem extDeriv_compContinuousAlternatingMap (L : V →L[ℝ] V₁)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm I η) (x : M) :
    extDeriv I (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (extDeriv I η x) := by
  have hs : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have hd : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) :=
    h.differentiableWithinAt x
  have h1 : formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)) =
      fun z => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k) L
        (formInChartB I x η z) := by
    funext z
    ext v
    rfl
  have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k)
    L).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin hs
  change extDerivWithin (formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)))
      (range I) (extChartAt I x x) =
    L.compContinuousAlternatingMap (extDerivWithin (formInChartB I x η) (range I)
      (extChartAt I x x))
  rw [h1]
  ext v
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h3 := congrArg (fun T : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V₁ => T (v i) (Fin.removeNth i v)) h2
  exact h3

set_option maxSynthPendingDepth 3 in
/-- The wedge product of a smooth one-form and a smooth form is smooth. -/
theorem isSmoothForm_wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) : IsSmoothForm I (wedgeOne I B α β) := by
  intro x₀
  have h0 : ContDiffOn ℝ ∞ (fun z => wedgeOneCurried (E := E) (k := k) B (formInChartB I x₀ α z))
      (extChartAt I x₀).target :=
    (wedgeOneCurried (E := E) (k := k) B).contDiff.comp_contDiffOn (hα x₀)
  have h1 : ContDiffOn ℝ ∞ (fun z => wedgeOneCurried B (formInChartB I x₀ α z)
      (formInChartB I x₀ β z)) (extChartAt I x₀).target := h0.clm_apply (hβ x₀)
  have h2 : ContDiffOn ℝ ∞ (fun z => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V₃
      (wedgeOneCurried B (formInChartB I x₀ α z) (formInChartB I x₀ β z)))
      (extChartAt I x₀).target :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V₃).contDiff.comp_contDiffOn h1
  refine h2.congr fun z _ => ?_
  rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
  rfl

/-- The Leibniz rule for the product of a smooth function and a smooth form:
`d(f η) = df ∧ η + f dη`. -/
theorem extDeriv_smul_function {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm I η) (x : M) :
    extDeriv I (fun y => f y • η y) x =
      wedgeOne I (ContinuousLinearMap.lsmul ℝ ℝ)
          (extDeriv I fun y =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) η x +
        f x • extDeriv I η x := by
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have hω : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) :=
    h.differentiableWithinAt x
  have hg : DifferentiableWithinAt ℝ (fun z => f ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := hfx.differentiableWithinAt_writtenInExtChartAt
  have hm : mfderiv I 𝓘(ℝ, ℝ) f x =
      fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I) (extChartAt I x x) :=
    hfx.mfderiv
  have h1 : formInChartB I x (fun y => f y • η y) =
      fun z => f ((extChartAt I x).symm z) • formInChartB I x η z := by
    funext z
    ext v
    rfl
  have hd : fderivWithin ℝ (fun z => f ((extChartAt I x).symm z) • formInChartB I x η z) (range I)
      (extChartAt I x x) =
      f ((extChartAt I x).symm (extChartAt I x x)) •
          fderivWithin ℝ (formInChartB I x η) (range I) (extChartAt I x x) +
        (fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I)
          (extChartAt I x x)).smulRight (formInChartB I x η (extChartAt I x x)) :=
    (hg.hasFDerivWithinAt.smul hω.hasFDerivWithinAt).fderivWithin hu
  have hf0 : f ((extChartAt I x).symm (extChartAt I x x)) = f x := by rw [extChartAt_to_inv]
  have h2 : ∀ u : E, (show E [⋀^Fin 1]→L[ℝ] ℝ from extDeriv I (fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x) ![u] =
      fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I) (extChartAt I x x) u :=
    fun u => (extDeriv_constOfIsEmpty_apply f x hfx u).trans
      (congrArg (fun L : E →L[ℝ] ℝ => L u) hm)
  change extDerivWithin (formInChartB I x (fun y => f y • η y)) (range I) (extChartAt I x x) =
    wedgeOneAt (ContinuousLinearMap.lsmul ℝ ℝ) (show E [⋀^Fin 1]→L[ℝ] ℝ from extDeriv I (fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x)
        (show E [⋀^Fin k]→L[ℝ] V from η x) +
      f x • extDerivWithin (formInChartB I x η) (range I) (extChartAt I x x)
  generalize (show E [⋀^Fin 1]→L[ℝ] ℝ from extDeriv I (fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x) = a at h2 ⊢
  rw [← formInChart_extChartAt_self η x, h1, extDerivWithin, extDerivWithin, hd, hf0]
  ext v
  rw [ContinuousAlternatingMap.add_apply, wedgeOneAt_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.lsmul_apply, smul_add]
  rw [add_comm, smul_comm ((-1 : ℤ) ^ (i : ℕ)) (f x)]

/-- For smooth functions `f` and `g`: `d(f dg) = df ∧ dg`. -/
theorem extDeriv_smul_extDeriv_function {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {g : M → V}
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (x : M) :
    extDeriv I (fun y => f y • extDeriv I (fun y' =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y') (Fin 0) (g y')) y) x =
      wedgeOne I (ContinuousLinearMap.lsmul ℝ ℝ)
        (extDeriv I fun y =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y))
        (extDeriv I fun y =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)) x := by
  have hg' := (isSmoothForm_constOfIsEmpty_iff (I := I) g).2 hg
  rw [extDeriv_smul_function hf hg'.extDeriv x, Manifold.extDeriv_extDeriv hg']
  simp

/-- The alternatization of continuous multilinear maps is a continuous linear map. -/
theorem exists_alternatization (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    ∃ Alt : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →L[ℝ] E [⋀^Fin k]→L[ℝ] V,
      ∀ f v, Alt f v = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →ₗ[ℝ] E [⋀^Fin k]→L[ℝ] V :=
    { toFun := ContinuousMultilinearMap.alternatization
      map_add' := map_add _
      map_smul' := fun c f => by
        ext v
        simp only [ContinuousMultilinearMap.alternatization_apply_apply,
          ContinuousAlternatingMap.smul_apply, _root_.smul_apply,
          RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _ }
  have hL : ∀ f v, L f v = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ) :=
    fun f v => ContinuousMultilinearMap.alternatization_apply_apply f v
  refine ⟨L.mkContinuous (k.factorial) fun f => ?_, fun f v => hL f v⟩
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [hL]
  calc ‖∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • f (v ∘ σ)‖
      ≤ ∑ σ : Equiv.Perm (Fin k), ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ‖f‖ * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ = ‖f (v ∘ σ)‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1]
        refine (f.le_opNorm _).trans_eq ?_
        congr 1
        exact Equiv.prod_comp σ fun i => ‖v i‖
    _ = k.factorial * ‖f‖ * ∏ i, ‖v i‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, mul_assoc]

/-- The pull-back of an alternating map along a linear map is smooth as a function of both. -/
theorem contDiff_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] :
    ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
      p.1.compContinuousLinearMap p.2) := by
  obtain ⟨Alt, hAlt⟩ := exists_alternatization E' V k
  have h1 : ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
      (p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k => p.2)) := by
    have h2 : ContDiff ℝ ∞ (fun q : ((i : Fin k) → E' →L[ℝ] E) ×
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V => q.2.compContinuousLinearMap q.1) :=
      contDiff_iff_contDiffAt.2 fun q =>
        ContinuousMultilinearMap.cpolynomialAt_uncurry_compContinuousLinearMap.contDiffAt
    have h3 : ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) =>
        ((fun _ : Fin k => p.2, p.1.toContinuousMultilinearMap) : ((i : Fin k) → E' →L[ℝ] E) ×
          ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V)) := by
      refine ContDiff.prodMk (contDiff_pi.2 fun _ => contDiff_snd) ?_
      exact (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
        (ι := Fin k)).contDiff.comp contDiff_fst
    exact h2.comp h3
  have h4 : (fun p : (E [⋀^Fin k]→L[ℝ] V) × (E' →L[ℝ] E) => p.1.compContinuousLinearMap p.2) =
      fun p => ((k.factorial : ℝ)⁻¹) • Alt
        ((p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k => p.2)) := by
    funext p
    ext v
    have h5 : ∀ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        p.1 (fun i => p.2 ((v ∘ σ) i)) = p.1 (⇑p.2 ∘ v) := by
      intro σ
      have := p.1.toAlternatingMap.map_perm (⇑p.2 ∘ v) σ
      have h6 : p.1 (fun i => p.2 ((v ∘ σ) i)) = Equiv.Perm.sign σ • p.1 (⇑p.2 ∘ v) := this
      rw [h6, smul_smul, Int.units_mul_self, one_smul]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, hAlt,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap, h5, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h4]
  exact (Alt.contDiff.comp h1).const_smul _

/-- Smoothness of a form is a local property that does not depend on the chart in which it is
tested: a form is smooth exactly when, for every point `x`, the form read in the chart at `x` is
smooth near the coordinates of `x`. -/
theorem isSmoothForm_iff_contDiffWithinAt (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm I η ↔
      ∀ x : M, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) := by
  constructor
  · intro h x
    exact (h x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  · intro h x₀ z hz
    have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
    suffices hs : ContDiffWithinAt ℝ ∞ (formInChartB I x₀ η) (range I) z from
      hs.mono (extChartAt_target_subset_range x₀)
    have heq := formInChart_eventuallyEq_pullback η x₀ hz
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
    have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I ((extChartAt I x₀).symm z)).source := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨hz, mem_extChartAt_source _⟩
    have hφ : ContDiffWithinAt ℝ ∞
        (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z :=
      contDiffWithinAt_ext_coord_change _ x₀ hsrc
    have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I ((extChartAt I x₀).symm z) η
        ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')) (range I) z :=
      ContDiffWithinAt.comp (g := formInChartB I ((extChartAt I x₀).symm z) η) (t := range I) z
        (h ((extChartAt I x₀).symm z)) hφ fun _ _ => mem_range_self _
    have h2 : ContDiffWithinAt ℝ ∞ (fun z' => fderivWithin ℝ
        (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z')
        (range I) z := hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr
    exact contDiff_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- The exterior derivative does not depend on the chart: for a smooth form `η`, the form `dη`
read in the chart at any point `x₀` is, on the image of that chart, the exterior derivative of
`η` read in that chart. -/
theorem formInChart_extDeriv_eq {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (extDeriv I η) z = extDerivWithin (formInChartB I x₀ η) (range I) z :=
  formInChart_extDeriv h x₀ hz

/-- **The exterior derivative is natural**: it commutes with the pull-back of a smooth form along a
smooth map `f`, whose value at `x` is that of `η` at `f x` on the images of the tangent vectors. -/
theorem extDeriv_compContinuousLinearMap_mfderiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N}
    (hf : ContMDiff I J ∞ f) {η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm J η) (x : M) :
    extDeriv I (fun y => (η (f y)).compContinuousLinearMap (mfderiv I J f y)) x =
      (extDeriv J η (f x)).compContinuousLinearMap (mfderiv I J f x) :=
  congrFun (extDeriv_pullback h hf) x

/-- **The formula without charts**: for a one-form `η` and vector fields `X` and `Y`,
`dη (X, Y) = X (η Y) - Y (η X) - η [X, Y]`. -/
theorem extDeriv_apply_mlieBracket [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V} (h : IsSmoothForm I η)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle I M)) (x : M) :
    extDeriv I η x ![X x, Y x] =
      mvfderiv I (fun y => η y ![Y y]) x (X x) - mvfderiv I (fun y => η y ![X y]) x (Y x) -
        η x ![VectorField.mlieBracket I X Y x] :=
  extDeriv_apply_vectorFields (X := ![X, Y]) h (fun i => by fin_cases i; exacts [hX, hY]) 0 1 x

end General

/-! ### The wedge product and Mathlib's exterior product of alternating maps -/

section DomCoprod

open scoped TensorProduct

variable {k : ℕ}

/-- The identification of `Fin 1 ⊕ Fin k` with `Fin (k + 1)` sends the first summand to `0`. -/
theorem finCongr_finSumFinEquiv_inl (k : ℕ) (j : Fin 1) :
    finCongr (add_comm 1 k) (finSumFinEquiv (Sum.inl j)) = 0 := by
  ext
  simp

/-- The identification of `Fin 1 ⊕ Fin k` with `Fin (k + 1)` sends `j` in the second summand to
`j + 1`. -/
theorem finCongr_finSumFinEquiv_inr (k : ℕ) (j : Fin k) :
    finCongr (add_comm 1 k) (finSumFinEquiv (Sum.inr j : Fin 1 ⊕ Fin k)) = j.succ := by
  ext
  simp

/-- The classes of permutations of `Fin 1 ⊕ Fin k` modulo permutations of the summands are
represented by the `k + 1` shuffles: the `i`-th one sends the first summand to `i` and is
increasing on the second summand; its sign is `(-1) ^ i`. -/
theorem exists_shuffles (k : ℕ) :
    ∃ σ : Fin (k + 1) → Equiv.Perm (Fin 1 ⊕ Fin k),
      (∀ i j, finCongr (add_comm 1 k) (finSumFinEquiv (σ i (Sum.inl j))) = i) ∧
      (∀ i j, finCongr (add_comm 1 k) (finSumFinEquiv (σ i (Sum.inr j))) = i.succAbove j) ∧
      (∀ i, Equiv.Perm.sign (σ i) = (-1) ^ (i : ℕ)) ∧
      Function.Bijective (fun i => (QuotientGroup.mk (σ i) :
        Equiv.Perm.ModSumCongr (Fin 1) (Fin k))) := by
  set e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (add_comm 1 k)) with he
  have he0 : ∀ j : Fin 1, e (Sum.inl j) = 0 := finCongr_finSumFinEquiv_inl k
  have heS : ∀ j : Fin k, e (Sum.inr j) = j.succ := finCongr_finSumFinEquiv_inr k
  set σ : Fin (k + 1) → Equiv.Perm (Fin 1 ⊕ Fin k) := fun i =>
    e.symm.permCongr i.cycleRange.symm with hσ
  have hσapp : ∀ i s, e (σ i s) = i.cycleRange.symm (e s) := by
    intro i s
    simp [hσ, Equiv.permCongr_apply]
  have h1 : ∀ i j, e (σ i (Sum.inl j)) = i := by
    intro i j
    rw [hσapp, he0, Fin.cycleRange_symm_zero]
  have h2 : ∀ i j, e (σ i (Sum.inr j)) = i.succAbove j := by
    intro i j
    rw [hσapp, heS, Fin.cycleRange_symm_succ]
  have h3 : ∀ i, Equiv.Perm.sign (σ i) = (-1) ^ (i : ℕ) := by
    intro i
    rw [hσ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  refine ⟨σ, h1, h2, h3, ?_, ?_⟩
  · -- injective: the image of the first summand recovers `i`
    intro i i' h
    have h' : (σ i)⁻¹ * σ i' ∈ (Equiv.Perm.sumCongrHom (Fin 1) (Fin k)).range :=
      QuotientGroup.eq.1 h
    obtain ⟨⟨sl, sr⟩, hs⟩ := h'
    have h4 : σ i' (Sum.inl 0) = σ i (Sum.inl 0) := by
      have h5 := congrArg (fun τ : Equiv.Perm (Fin 1 ⊕ Fin k) => σ i (τ (Sum.inl 0))) hs
      simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply] at h5
      rw [← h5, Subsingleton.elim (sl 0) 0]
    have h6 := congrArg e h4
    rw [h1, h1] at h6
    exact h6.symm
  · -- surjective
    intro q
    induction q using QuotientGroup.induction_on with
    | H τ =>
      refine ⟨e (τ (Sum.inl 0)), ?_⟩
      refine QuotientGroup.eq.2 (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_)
      rintro _ ⟨j, rfl⟩
      refine ⟨0, ?_⟩
      have h7 : σ (e (τ (Sum.inl 0))) (Sum.inl 0) = τ (Sum.inl j) := by
        apply e.injective
        rw [h1, Subsingleton.elim j 0]
      rw [Equiv.Perm.coe_mul, Function.comp_apply, ← h7, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- On a vector space, the wedge product of a one-form and a `k`-form is Mathlib's exterior
product of alternating maps, `AlternatingMap.domCoprod`, followed by the bilinear map `B` on the
tensor product of the values, with `Fin 1 ⊕ Fin k` identified with `Fin (k + 1)`. -/
theorem wedgeOneAt_eq_lift_domCoprod (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (v : Fin (k + 1) → E) :
    wedgeOneAt B a b v =
      TensorProduct.lift (ContinuousLinearMap.toLinearMap₁₂ B)
        (a.toAlternatingMap.domCoprod b.toAlternatingMap
          fun s : Fin 1 ⊕ Fin k => v (finCongr (add_comm 1 k) (finSumFinEquiv s))) := by
  obtain ⟨σ, h1, h2, h3, hbij⟩ := exists_shuffles k
  rw [wedgeOneAt_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum,
    ← Fintype.sum_bijective _ hbij _ _ (fun i => rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap
      (QuotientGroup.mk (σ i) : Equiv.Perm.ModSumCongr (Fin 1) (Fin k)) =
      Equiv.Perm.sign (σ i) • (MultilinearMap.domCoprod (a.toAlternatingMap : MultilinearMap ℝ
        (fun _ : Fin 1 => E) V₁) (b.toAlternatingMap : MultilinearMap ℝ (fun _ : Fin k => E) V₂)
          : MultilinearMap ℝ (fun _ => E) (V₁ ⊗[ℝ] V₂)).domDomCongr (σ i) :=
    AlternatingMap.domCoprod.summand_mk'' _ _ _
  rw [hs, h3]
  simp only [_root_.smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, h1, h2]
  have hu : ((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) • ((a.toMultilinearMap fun _ : Fin 1 => v i) ⊗ₜ[ℝ]
      (b.toMultilinearMap fun j : Fin k => v (i.succAbove j))) =
      ((-1 : ℤ) ^ (i : ℕ)) • ((a.toMultilinearMap fun _ : Fin 1 => v i) ⊗ₜ[ℝ]
        (b.toMultilinearMap fun j : Fin k => v (i.succAbove j))) := by
    rw [Units.smul_def]
    simp
  rw [hu, map_zsmul, TensorProduct.lift.tmul]
  have hv : (fun _ : Fin 1 => v i) = ![v i] := by
    funext j
    simp
  rw [hv]
  rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The wedge product of a one-form and a `k`-form on a manifold is, at every point, Mathlib's
exterior product of alternating maps, `AlternatingMap.domCoprod`, followed by the bilinear map
`B` on the tensor product of the values, with `Fin 1 ⊕ Fin k` identified with `Fin (k + 1)`. -/
theorem wedgeOne_eq_lift_domCoprod (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    wedgeOne I B α β x v =
      TensorProduct.lift (ContinuousLinearMap.toLinearMap₁₂ B)
        ((α x).toAlternatingMap.domCoprod (β x).toAlternatingMap
          fun s : Fin 1 ⊕ Fin k => v (finCongr (add_comm 1 k) (finSumFinEquiv s))) :=
  wedgeOneAt_eq_lift_domCoprod (E := E) B (α x) (β x) v

end DomCoprod

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- On a normed space a form is smooth exactly when it is a smooth map to the space of
alternating maps. -/
theorem isSmoothForm_normedSpace_iff (η : E → E [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm 𝓘(ℝ, E) (M := E) η ↔ ContDiff ℝ ∞ η :=
  isSmoothForm_self_iff η

/-- On a normed space the exterior derivative is Mathlib's. -/
theorem extDeriv_normedSpace (η : E → E [⋀^Fin k]→L[ℝ] V) :
    extDeriv 𝓘(ℝ, E) (M := E) η = _root_.extDeriv η :=
  extDeriv_self η

/-- On a normed space the exterior derivative of the exterior derivative of a smooth form
vanishes. -/
theorem extDeriv_extDeriv_normedSpace (η : E → E [⋀^Fin k]→L[ℝ] V) (h : ContDiff ℝ ∞ η) :
    extDeriv 𝓘(ℝ, E) (M := E) (extDeriv 𝓘(ℝ, E) (M := E) η) = 0 := by
  have h1 : extDeriv 𝓘(ℝ, E) (M := E) η = _root_.extDeriv η := extDeriv_self η
  have h2 : extDeriv 𝓘(ℝ, E) (M := E) (extDeriv 𝓘(ℝ, E) (M := E) η) =
      _root_.extDeriv (_root_.extDeriv η) :=
    (extDeriv_self _).trans (congrArg _root_.extDeriv h1)
  refine h2.trans (_root_.extDeriv_extDeriv h ?_)
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

end NormedSpace

/-! ### Forms of degree zero on the line -/

/-- The smooth function `expNegInvGlue`, which is not analytic, gives a smooth form of degree
zero on the line. -/
theorem isSmoothForm_expNegInvGlue :
    IsSmoothForm 𝓘(ℝ, ℝ) (fun x : ℝ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin 0)
        (expNegInvGlue x)) :=
  (isSmoothForm_constOfIsEmpty_iff _).2 expNegInvGlue.contDiff.contMDiff

/-- The absolute value is not a smooth form of degree zero on the line. -/
theorem not_isSmoothForm_abs :
    ¬ IsSmoothForm 𝓘(ℝ, ℝ) (fun x : ℝ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin 0) |x|) := by
  intro h
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => |x| := (isSmoothForm_constOfIsEmpty_iff _).1 h
  have h2 : ContDiff ℝ ∞ fun x : ℝ => |x| := contMDiff_iff_contDiff.1 h1
  exact not_differentiableAt_abs_zero ((h2.differentiable (by simp)).differentiableAt)

/-- The function `x * |x|` is continuously differentiable, but it is not a smooth form of degree
zero on the line: its derivative `2 * |x|` is not differentiable at `0`. -/
theorem contDiff_one_and_not_isSmoothForm_mul_abs :
    ContDiff ℝ 1 (fun x : ℝ => x * |x|) ∧
      ¬ IsSmoothForm 𝓘(ℝ, ℝ) (fun x : ℝ =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin 0) (x * |x|)) := by
  refine ⟨Real.contDiff_one_mul_abs, fun h => ?_⟩
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => x * |x| :=
    (isSmoothForm_constOfIsEmpty_iff _).1 h
  have h2 : ContDiff ℝ ∞ fun x : ℝ => x * |x| := contMDiff_iff_contDiff.1 h1
  exact Real.not_contDiff_two_mul_abs (mod_cast contDiff_infty.1 h2 2)

/-! ### Forms on the plane -/

/-- The coordinate one-form `dx` on the plane `ℝ × ℝ`. -/
def dx : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The coordinate one-form `dy` on the plane `ℝ × ℝ`. -/
def dy : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The one-form `x dy` on the plane `ℝ × ℝ`. -/
def xdy : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ := fun p =>
  p.1 • ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The one-form `x dy` on the plane is smooth. -/
theorem isSmoothForm_xdy : IsSmoothForm 𝓘(ℝ, ℝ × ℝ) xdy :=
  (isSmoothForm_self_iff _).2 ContinuousAlternatingMap.contDiff_fst_smul_ofSubsingleton_snd

/-- On the plane, `d (x dy)` is the determinant: on `u`, `v` it is `u.1 * v.2 - v.1 * u.2`. -/
theorem extDeriv_xdy (p u v : ℝ × ℝ) :
    extDeriv 𝓘(ℝ, ℝ × ℝ) xdy p ![u, v] = u.1 * v.2 - v.1 * u.2 :=
  (congrArg (fun η : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
    (congrFun (extDeriv_self (E := ℝ × ℝ) (V := ℝ) (k := 1) xdy) p)).trans
    (ContinuousAlternatingMap.extDeriv_fst_smul_ofSubsingleton_snd p u v)

/-- On the plane, `d (x dy)` takes the value `1` on the standard basis. -/
theorem extDeriv_xdy_basis (p : ℝ × ℝ) :
    extDeriv 𝓘(ℝ, ℝ × ℝ) xdy p ![(1, 0), (0, 1)] = 1 := by
  refine (extDeriv_xdy p (1, 0) (0, 1)).trans ?_
  norm_num

/-- On the plane, `dx ∧ dy` is the determinant: on `u`, `v` it is `u.1 * v.2 - v.1 * u.2`. -/
theorem wedgeOne_dx_dy (p : ℝ × ℝ) (u v : ℝ × ℝ) :
    wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ) dx dy p ![u, v] =
      u.1 * v.2 - v.1 * u.2 :=
  wedgeOne_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) (ContinuousLinearMap.mul ℝ ℝ) dx dy p u v

/-- On the plane, `dx ∧ dy` takes the value `1` on the standard basis. -/
theorem wedgeOne_dx_dy_basis (p : ℝ × ℝ) :
    wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ) dx dy p ![(1, 0), (0, 1)] = 1 := by
  refine (wedgeOne_dx_dy p (1, 0) (0, 1)).trans ?_
  norm_num

/-- On the plane, `d (x dy) = dx ∧ dy` on every pair of vectors: the exterior derivative and the
wedge product are normalised alike. -/
theorem extDeriv_xdy_eq_wedgeOne (p u v : ℝ × ℝ) :
    extDeriv 𝓘(ℝ, ℝ × ℝ) xdy p ![u, v] =
      wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ) dx dy p ![u, v] :=
  (extDeriv_xdy p u v).trans (wedgeOne_dx_dy p u v).symm

/-! ### Manifolds with boundary -/

/-- On the closed half line, the exterior derivative of the coordinate function at the boundary
point is the coordinate of the vector: the derivative is one-sided. -/
theorem extDeriv_coord_halfLine_boundary (e : EuclideanSpace ℝ (Fin 1)) :
    extDeriv (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) x) (Fin 0) (x.1 0)) 0 ![e] =
      e 0 := by
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 1)) ((𝓡∂ 1) (0 : EuclideanHalfSpace 1)) :=
    (𝓡∂ 1).uniqueDiffOn _ (mem_range_self _)
  have h1 := extDeriv_modelSpace (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) x) (Fin 0) (x.1 0)) 0
  have h2 : (fun z : EuclideanSpace ℝ (Fin 1) =>
      (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ from
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) ((𝓡∂ 1).symm z)) (Fin 0)
          (((𝓡∂ 1).symm z).1 0))) =
      fun z : EuclideanSpace ℝ (Fin 1) =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0)
          (max (z 0) 0) := by
    funext z
    rw [EuclideanHalfSpace.modelWithCorners_symm_apply_zero]
    rfl
  rw [h2, extDerivWithin_constOfIsEmpty _ hu] at h1
  refine (congrArg (fun η : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ => η ![e]) h1).trans ?_
  exact EuclideanHalfSpace.fderivWithin_max_coord e

/-- On the segment `[0, 1]`, the exterior derivative of the coordinate function takes the value
`1` on the unit tangent vector at every point, end points included. -/
theorem extDeriv_coord_Icc_one (z : Icc (0 : ℝ) 1) :
    extDeriv (𝓡∂ 1) (fun w : Icc (0 : ℝ) 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ)) z ![1] =
      1 :=
  (extDeriv_constOfIsEmpty_apply (fun w : Icc (0 : ℝ) 1 => (w : ℝ)) z
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero) 1).trans
    (mfderiv_subtypeVal_Icc_one z)

/-- On the segment `[0, 1]`, a compact manifold with boundary that needs two charts, the
exterior derivative `dt` of the coordinate function is a smooth one-form. -/
theorem isSmoothForm_extDeriv_coord_Icc :
    IsSmoothForm (𝓡∂ 1) (extDeriv (𝓡∂ 1) (fun w : Icc (0 : ℝ) 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) w) (Fin 0) (w : ℝ))) :=
  IsSmoothForm.extDeriv ((isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_subtypeVal_Icc)

/-- The family of linear forms on the tangent spaces of the segment `[0, 1]` that reads
`v ↦ v 0` in the preferred chart at every point. -/
def chartConstant : (z : Icc (0 : ℝ) 1) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj (0 : Fin 1))

/-- The family that reads `v ↦ v 0` in every preferred chart of the segment `[0, 1]` is not a
smooth form: the preferred chart at the right end point reverses the direction, so in that chart
the family jumps from `-1` to `1` at the end point. -/
theorem not_isSmoothForm_chartConstant : ¬ IsSmoothForm (𝓡∂ 1) chartConstant := by
  intro hs
  set top : Icc (0 : ℝ) 1 := ⟨1, by simp⟩ with htop
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  -- the family read in the chart at the right end point, evaluated on the basis vector
  set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z => formInChartB (𝓡∂ 1) top chartConstant z ![e]
    with hψ
  have hcont : ContinuousWithinAt ψ (extChartAt (𝓡∂ 1) top).target (extChartAt (𝓡∂ 1) top top) :=
    ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ ![e]).continuous.continuousAt
      ).comp_continuousWithinAt ((hs top).continuousOn _ (mem_extChartAt_target top))
  have hform : ∀ z : EuclideanSpace ℝ (Fin 1), ψ z = (tangentCoordChange (𝓡∂ 1) top
      ((extChartAt (𝓡∂ 1) top).symm z) ((extChartAt (𝓡∂ 1) top).symm z) e) 0 := fun _ => rfl
  have htop1 : (1 : ℝ) ≤ (top : ℝ) := le_refl 1
  -- at the end point the value is `1`
  have h1 : ψ (extChartAt (𝓡∂ 1) top top) = 1 := by
    have hsymm : (extChartAt (𝓡∂ 1) top).symm (extChartAt (𝓡∂ 1) top top) = top :=
      (extChartAt (𝓡∂ 1) top).left_inv (mem_extChartAt_source top)
    rw [hform, hsymm, tangentCoordChange_self (mem_extChartAt_source top)]
    simp [he]
  -- at interior points the value is `-1`
  have h2 : ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → (s : ℝ) < 1 →
      ψ (extChartAt (𝓡∂ 1) top s) = -1 := by
    intro s hs0 hs1
    have hmem : s ∈ (extChartAt (𝓡∂ 1) top).source := by
      rw [extChartAt_source, Icc_chartedSpaceChartAt_of_top_le htop1]
      exact hs0
    have hsymm : (extChartAt (𝓡∂ 1) top).symm (extChartAt (𝓡∂ 1) top s) = s :=
      (extChartAt (𝓡∂ 1) top).left_inv hmem
    -- from the right chart to the left chart the change of coordinates has differential `-1`
    have hcc : ∀ v : EuclideanSpace ℝ (Fin 1), tangentCoordChange (𝓡∂ 1) top s s v = -v := by
      intro v
      have hmem' : s ∈ (extChartAt (𝓡∂ 1) s).source ∩ (extChartAt (𝓡∂ 1) top).source ∩
          (extChartAt (𝓡∂ 1) s).source :=
        ⟨⟨mem_extChartAt_source s, hmem⟩, mem_extChartAt_source s⟩
      have hcomp := tangentCoordChange_comp (I := 𝓡∂ 1) (v := -v) hmem'
      rw [tangentCoordChange_Icc_of_lt_of_top 0 1 hs1 hs0 htop1, neg_neg,
        tangentCoordChange_self (mem_extChartAt_source s)] at hcomp
      exact hcomp
    rw [hform, hsymm, hcc]
    simp [he]
  -- approach the end point from the interior
  have hproj : Tendsto (fun t : ℝ => extChartAt (𝓡∂ 1) top (projIcc 0 1 zero_le_one t))
      (𝓝[<] 1) (𝓝[(extChartAt (𝓡∂ 1) top).target] (extChartAt (𝓡∂ 1) top top)) := by
    have hp : projIcc (0 : ℝ) 1 zero_le_one 1 = top := by
      rw [projIcc_of_mem zero_le_one (by simp)]
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : ContinuousAt
          (fun t : ℝ => extChartAt (𝓡∂ 1) top (projIcc 0 1 zero_le_one t)) 1 := by
        have h3 : ContinuousAt (extChartAt (𝓡∂ 1) top) (projIcc (0 : ℝ) 1 zero_le_one 1) := by
          rw [hp]
          exact continuousAt_extChartAt top
        exact h3.comp continuous_projIcc.continuousAt
      have := hc.tendsto
      rw [hp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := by
        have : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), 0 < t := lt_mem_nhds zero_lt_one
        exact this.filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with t ht0 ht1
      apply (extChartAt (𝓡∂ 1) top).map_source
      rw [extChartAt_source, Icc_chartedSpaceChartAt_of_top_le htop1]
      change 0 < ((projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)
      rw [projIcc_of_mem zero_le_one ⟨ht0.le, (show t < 1 from ht1).le⟩]
      exact ht0
  have hlim : Tendsto (fun t : ℝ => ψ (extChartAt (𝓡∂ 1) top (projIcc 0 1 zero_le_one t)))
      (𝓝[<] 1) (𝓝 (ψ (extChartAt (𝓡∂ 1) top top))) := hcont.tendsto.comp hproj
  have hconst : (fun t : ℝ => ψ (extChartAt (𝓡∂ 1) top (projIcc 0 1 zero_le_one t)))
      =ᶠ[𝓝[<] 1] fun _ => (-1 : ℝ) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := by
      have : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), 0 < t := lt_mem_nhds zero_lt_one
      exact this.filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with t ht0 ht1
    apply h2
    · rw [projIcc_of_mem zero_le_one ⟨ht0.le, (show t < 1 from ht1).le⟩]
      exact ht0
    · rw [projIcc_of_mem zero_le_one ⟨ht0.le, (show t < 1 from ht1).le⟩]
      exact ht1
  have hlim' : Tendsto (fun _ : ℝ => (-1 : ℝ)) (𝓝[<] 1) (𝓝 (ψ (extChartAt (𝓡∂ 1) top top))) :=
    hlim.congr' hconst
  have := tendsto_nhds_unique hlim' tendsto_const_nhds
  rw [h1] at this
  norm_num at this

/-! ### The direction of the change of charts -/

/-- The smoothness of a form tells a change of tangent coordinates from its inverse: on the line
with a second chart `x ↦ 2 x`, preferred at the points `x < 0`, the family of covectors that reads
`v ↦ v` at the points `x ≥ 0` and `v ↦ c v` at the others is smooth exactly when `c = 1 / 2`, the
factor of `dx`. -/
theorem isSmoothForm_scaleLine_iff (c : ℝ) :
    IsSmoothForm 𝓘(ℝ) (fun x : ScaleLine ↦ (if 0 ≤ x.coord then (1 : ℝ) else c) •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)) ↔
        c = 2⁻¹ :=
  ScaleLine.isSmoothForm_scaledForm_iff c

/-! ### The three-sphere -/

section Sphere

/-- On the unit sphere of `ℝ⁴`, the one-forms `dx₁`, `dx₂`, `dx₃`, whose value on a tangent
vector is a coordinate of its image in `ℝ⁴`, are smooth, closed and not zero. -/
theorem exists_isSmoothForm_sphere_coord (j : Fin 3) :
    ∃ η : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ x v, η x ![v] = mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v j.succ) ∧
      IsSmoothForm (𝓡 3) η ∧ extDeriv (𝓡 3) η = 0 ∧ η ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (y : EuclideanSpace ℝ (Fin 4)) j.succ) :=
    (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp hι
  have hη : IsSmoothForm (𝓡 3) (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0)
        ((y : EuclideanSpace ℝ (Fin 4)) j.succ)) := (isSmoothForm_constOfIsEmpty_iff _).2 hf
  have hval : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
      extDeriv (𝓡 3) (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0)
          ((y : EuclideanSpace ℝ (Fin 4)) j.succ)) x ![v] =
      mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v j.succ := by
    intro x v
    rw [extDeriv_constOfIsEmpty_apply _ x ((hf x).mdifferentiableAt (by simp))]
    have h1 := mvfderiv_clm_comp (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      ((hι x).mdifferentiableAt (by simp))
    exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ => T v) h1
  refine ⟨_, hval, hη.extDeriv, Manifold.extDeriv_extDeriv hη, fun h0 => ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_mvfderiv_coe_sphere_eq_single 3
    ⟨EuclideanSpace.single 0 1, by simp⟩ rfl
  have h1 := hval ⟨EuclideanSpace.single 0 1, by simp⟩
    (b (finCongr finrank_euclideanSpace_fin.symm j))
  rw [h0, hb j] at h1
  simp at h1

/-- On the unit sphere of `ℝ⁴` the three-form `dx₁ ∧ (dx₂ ∧ dx₃)` is smooth and not zero; it does
not vanish at the point `(1, 0, 0, 0)`. -/
theorem exists_isSmoothForm_sphere_wedgeOne_ne_zero :
    ∃ η : Fin 3 → (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ j x v, η j x ![v] = mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v j.succ) ∧
      IsSmoothForm (𝓡 3) (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (η 0)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (η 1) (η 2))) ∧
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (η 0)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (η 1) (η 2)) ≠ 0 := by
  choose η hη using exists_isSmoothForm_sphere_coord
  refine ⟨η, fun j => (hη j).1, isSmoothForm_wedgeOne _ (hη 0).2.1
    (isSmoothForm_wedgeOne _ (hη 1).2.1 (hη 2).2.1), fun h0 => ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_mvfderiv_coe_sphere_eq_single 3
    ⟨EuclideanSpace.single 0 1, by simp⟩ rfl
  have h1 := congrArg (fun ζ : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ => ζ ⟨EuclideanSpace.single 0 1, by simp⟩
        ![b (finCongr finrank_euclideanSpace_fin.symm 0),
          b (finCongr finrank_euclideanSpace_fin.symm 1),
          b (finCongr finrank_euclideanSpace_fin.symm 2)]) h0
  simp only [wedgeOne_apply_two, wedgeOne_apply_one, (hη _).1, hb] at h1
  simp at h1

end Sphere

end

end Manifold.DifferentialFormSanity
