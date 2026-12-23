/-
Differential forms on a manifold: chart expressions, smoothness, values of the wedge product;
forms on a model space, forms of degree zero, one-forms with affine coefficients.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Differential forms on a manifold: basic lemmas

## Algebra

The expression of a form in a chart (`Manifold.formInChartB`) is linear in the form, so sums and
scalar multiples of smooth forms are smooth, and the zero form is smooth.  The values of the wedge
product of a one-form and a form are computed.

## Forms on a model space

On the model space `H` of a model with corners `I`, viewed as a manifold over itself, every
preferred chart is the identity.  A form read in a chart is therefore the form itself, transported
by `I`; smoothness is smoothness on the range of `I`, and the exterior derivative is the exterior
derivative within the range of `I`.  On a normed space these are Mathlib's `ContDiff` and
`extDeriv`.

## Forms of degree zero

A function `f : M → V` gives the form of degree zero
`fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)`.  This form is
smooth exactly when `f` is smooth, and its exterior derivative is the derivative of `f`.

## One-forms with affine coefficients on a normed space

A one-form `η` on a normed space `E` has affine coefficients when `η x v = L v + T x v` for a
linear map `L : E →L[ℝ] V` and a bilinear map `T : E →L[ℝ] E →L[ℝ] V`.  Such a form is smooth and
its exterior derivative is the constant two-form `(u, v) ↦ T u v - T v u`.  Constant forms are the
case `T = 0`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The value of the chart expression of a form on vectors of the model space. -/
theorem formInChart_apply (x₀ : M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (z : E)
    (v : Fin k → E) :
    formInChartB I x₀ η z v =
      η ((extChartAt I x₀).symm z) fun i =>
        tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) (v i) :=
  rfl

/-- The zero form reads as zero in every chart. -/
theorem formInChart_zero (x₀ : M) :
    formInChartB I x₀ (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) = 0 := by
  funext z
  ext v
  rfl

/-- The chart expression of a sum of forms is the sum of the chart expressions. -/
theorem formInChart_add (x₀ : M) (η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (η + η') = formInChartB I x₀ η + formInChartB I x₀ η' := by
  funext z
  ext v
  rfl

/-- The chart expression of a scalar multiple of a form. -/
theorem formInChart_smul (x₀ : M) (c : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (c • η) = c • formInChartB I x₀ η := by
  funext z
  ext v
  rfl

/-- The chart expression of the opposite of a form. -/
theorem formInChart_neg (x₀ : M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (-η) = -formInChartB I x₀ η := by
  funext z
  ext v
  rfl

/-- The chart expression of a difference of forms. -/
theorem formInChart_sub (x₀ : M) (η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (η - η') = formInChartB I x₀ η - formInChartB I x₀ η' := by
  funext z
  ext v
  rfl

/-- The zero form is smooth. -/
theorem isSmoothForm_zero :
    IsSmoothForm I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) := by
  intro x₀
  rw [formInChart_zero]
  exact contDiffOn_const

/-- The sum of two smooth forms is smooth. -/
theorem IsSmoothForm.add {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (h' : IsSmoothForm I η') : IsSmoothForm I (η + η') := by
  intro x₀
  rw [formInChart_add]
  exact (h x₀).add (h' x₀)

/-- A scalar multiple of a smooth form is smooth. -/
theorem IsSmoothForm.const_smul {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (c : ℝ) : IsSmoothForm I (c • η) := by
  intro x₀
  rw [formInChart_smul]
  exact (h x₀).const_smul c

/-- The opposite of a smooth form is smooth. -/
theorem IsSmoothForm.neg {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) : IsSmoothForm I (-η) := by
  intro x₀
  rw [formInChart_neg]
  exact (h x₀).neg

/-- The difference of two smooth forms is smooth. -/
theorem IsSmoothForm.sub {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (h' : IsSmoothForm I η') : IsSmoothForm I (η - η') := by
  intro x₀
  rw [formInChart_sub]
  exact (h x₀).sub (h' x₀)

/-- The value of the wedge product of a one-form and a `k`-form on `k + 1` vectors. -/
theorem wedgeOneAt_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (v : Fin (k + 1) → E) :
    wedgeOneAt B a b v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • B (a ![v i]) (b (Fin.removeNth i v)) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply B a b v

omit [IsManifold I ∞ M] in
/-- The value at a point of the wedge product of a one-form and a `k`-form on `k + 1` tangent
vectors. -/
theorem wedgeOne_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    wedgeOne I B α β x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • B (α x ![v i]) (β x (Fin.removeNth i v)) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply (E := E) B (α x) (β x) v

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form `α` and a function `β`, on a tangent vector `u`, is
`B (α u) β`. -/
theorem wedgeOne_apply_zero (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V₂) (x : M) (u : TangentSpace I x) :
    wedgeOne I B α β x ![u] = B (α x ![u]) (β x ![]) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_zero (E := E) B (α x) (β x) u

omit [IsManifold I ∞ M] in
/-- The wedge product of two one-forms `α` and `β`, on tangent vectors `u` and `w`, is
`B (α u) (β w) - B (α w) (β u)`. -/
theorem wedgeOne_apply_one (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₂) (x : M) (u w : TangentSpace I x) :
    wedgeOne I B α β x ![u, w] = B (α x ![u]) (β x ![w]) - B (α x ![w]) (β x ![u]) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one (E := E) B (α x) (β x) u w

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form `α` and a two-form `β`, on tangent vectors `u`, `v`, `w`, is
`B (α u) (β (v, w)) - B (α v) (β (u, w)) + B (α w) (β (u, v))`. -/
theorem wedgeOne_apply_two (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V₂) (x : M) (u v w : TangentSpace I x) :
    wedgeOne I B α β x ![u, v, w] =
      B (α x ![u]) (β x ![v, w]) - B (α x ![v]) (β x ![u, w]) + B (α x ![w]) (β x ![u, v]) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two (E := E) B (α x) (β x) u v w

end Algebra

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- On the model space, a form read in a preferred chart is the form itself, transported by the
model with corners. -/
theorem formInChart_modelSpace (x₀ : H) (η : (x : H) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ η = fun z => (show E [⋀^Fin k]→L[ℝ] V from η (I.symm z)) := by
  funext z
  ext v
  rw [formInChart_apply]
  have hz : (extChartAt I x₀).symm z = I.symm z := by simp [chartAt_self_eq]
  simp only [tangentCoordChange_modelSpace_eq_id, ContinuousLinearMap.id_apply]
  rw [hz]
  rfl

/-- On the model space, a form is smooth exactly when, transported by the model with corners, it
is a smooth map on the range of the model. -/
theorem isSmoothForm_modelSpace_iff (η : (x : H) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm I η ↔
      ContDiffOn ℝ ∞ (fun z => (show E [⋀^Fin k]→L[ℝ] V from η (I.symm z))) (range I) := by
  simp only [IsSmoothForm, formInChart_modelSpace]
  have h : ∀ x₀ : H, (extChartAt I x₀).target = range I := by
    intro x₀
    simp [chartAt_self_eq]
  simp only [h]
  constructor
  · intro hη
    by_cases hH : Nonempty H
    · exact hη hH.some
    · intro z hz
      obtain ⟨x, rfl⟩ := hz
      exact (hH ⟨x⟩).elim
  · intro hη _
    exact hη

/-- On the model space, the exterior derivative of a form is the exterior derivative, within the
range of the model with corners, of the transported form. -/
theorem extDeriv_modelSpace (η : (x : H) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : H) :
    extDeriv I η x =
      extDerivWithin (fun z => (show E [⋀^Fin k]→L[ℝ] V from η (I.symm z))) (range I) (I x) := by
  simp only [extDeriv, formInChart_modelSpace]
  have hx : extChartAt I x x = I x := by simp [chartAt_self_eq]
  rw [hx]

/-- On a normed space, viewed as a manifold over itself, a form is smooth exactly when it is a
smooth map to the space of alternating maps. -/
theorem isSmoothForm_self_iff (η : E → E [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm 𝓘(ℝ, E) (M := E) η ↔ ContDiff ℝ ∞ η := by
  refine (isSmoothForm_modelSpace_iff 𝓘(ℝ, E) (V := V) (k := k) η).trans ?_
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    contDiffOn_univ]

/-- On a normed space, viewed as a manifold over itself, the exterior derivative of a form is
the exterior derivative of Mathlib. -/
theorem extDeriv_self (η : E → E [⋀^Fin k]→L[ℝ] V) :
    extDeriv 𝓘(ℝ, E) (M := E) η = _root_.extDeriv η := by
  funext x
  refine (extDeriv_modelSpace 𝓘(ℝ, E) (V := V) (k := k) η x).trans ?_
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    extDerivWithin_univ]
  rfl

end ModelSpace

section ZeroForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form of degree zero given by a function `f`, read in a chart, is the form of degree zero
given by `f` read in that chart. -/
theorem formInChart_constOfIsEmpty (x₀ : M) (f : M → V) :
    formInChartB I x₀
        (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) =
      fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (f ((extChartAt I x₀).symm z)) := by
  funext z
  ext v
  rfl

/-- The form of degree zero given by a function `f` is smooth exactly when `f` is smooth. -/
theorem isSmoothForm_constOfIsEmpty_iff (f : M → V) :
    IsSmoothForm I
        (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) ↔
      ContMDiff I 𝓘(ℝ, V) ∞ f := by
  have key : ∀ x₀ : M,
      ContDiffOn ℝ ∞ (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (f ((extChartAt I x₀).symm z))) (extChartAt I x₀).target ↔
      ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target := by
    intro x₀
    constructor
    · intro h
      have h2 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).symm.contDiff
        (n := ∞)).comp_contDiffOn h
      refine h2.congr ?_
      intro z _
      simp [Function.comp_def]
    · intro h
      exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)).contDiff
        (n := ∞)).comp_contDiffOn h
  simp only [IsSmoothForm, formInChart_constOfIsEmpty, key]
  constructor
  · intro h x
    have hx := h x
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ f (extChartAt I x).source := by
      have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (f ∘ (extChartAt I x).symm)
          (extChartAt I x).target := contMDiffOn_iff_contDiffOn.mpr hx
      have h4 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source := by
        rw [extChartAt_source]
        exact contMDiffOn_extChartAt
      have h3 := h2.comp h4 (fun y hy => (extChartAt I x).map_source hy)
      refine h3.congr ?_
      intro y hy
      change f y = f ((extChartAt I x).symm (extChartAt I x y))
      rw [(extChartAt I x).left_inv hy]
    exact h1.contMDiffAt (extChartAt_source_mem_nhds x)
  · intro h x₀
    have h1 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (f ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀).target := h.comp_contMDiffOn h1
    exact contMDiffOn_iff_contDiffOn.mp h2

/-- The exterior derivative of the form of degree zero given by a differentiable function `f` is
the derivative of `f`: on a tangent vector `v` at `x` its value is `mfderiv I 𝓘(ℝ, V) f x v`. -/
theorem extDeriv_constOfIsEmpty_apply (f : M → V) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (v : TangentSpace I x) :
    extDeriv I
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        ![v] = mfderiv I 𝓘(ℝ, V) f x v := by
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have he : extDeriv I
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x =
      ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)
        (fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I) (extChartAt I x x)) := by
    simp only [extDeriv, formInChart_constOfIsEmpty]
    exact extDerivWithin_constOfIsEmpty _ hu
  have hm : mfderiv I 𝓘(ℝ, V) f x =
      fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I) (extChartAt I x x) :=
    hf.mfderiv
  exact (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] V => η ![v]) he).trans
    (congrArg (fun L : E →L[ℝ] V => L v) hm).symm

end ZeroForm

section AffineForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A one-form on a normed space with the values `η x v = L v + T x v` is the form
`x ↦ (v ↦ L v + T x v)`. -/
theorem eq_ofSubsingleton_add_apply {η : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] V}
    {L : E →L[ℝ] V} {T : E →L[ℝ] E →L[ℝ] V} (h : ∀ (x : E) (v : E), η x ![v] = L v + T x v) :
    η = fun x : E => ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1) (L + T x) := by
  funext x
  refine ContinuousAlternatingMap.ext fun w : Fin 1 → E => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw]
  exact h x (w 0)

/-- The exterior derivative of a one-form on a normed space with the values
`η x v = L v + T x v`: on `u`, `v` it is `T u v - T v u`. -/
theorem extDeriv_apply_of_forall_apply_eq_add
    {η : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] V}
    {L : E →L[ℝ] V} {T : E →L[ℝ] E →L[ℝ] V} (h : ∀ (x : E) (v : E), η x ![v] = L v + T x v)
    (x u v : E) :
    extDeriv 𝓘(ℝ, E) η x ![u, v] = T u v - T v u := by
  rw [eq_ofSubsingleton_add_apply h]
  exact (congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] V => ζ ![u, v])
    (congrFun (extDeriv_self (E := E) (V := V) (k := 1) _) x)).trans
    (ContinuousAlternatingMap.extDeriv_ofSubsingleton_add_apply L T x u v)

end AffineForm

end Manifold
