/-
The exterior derivative of differential forms on a manifold is a local operator.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Locality of the exterior derivative

The exterior derivative `Manifold.extDeriv I η` at a point `x` depends only on the form `η` near
`x` (`Manifold.extDeriv_congr_of_eventuallyEq`); in particular two forms which agree on an open
set have the same exterior derivative on this set (`Manifold.extDeriv_congr_of_eqOn`).  The wedge
product is pointwise (`Manifold.wedgeOne_congr`).  On a normed space the exterior derivative of a
one-form is `dη (u, v) = D_u (η v) - D_v (η u)` (`Manifold.extDeriv_oneForm_apply`).  Alternating
forms of degree one and two are determined by their values on vectors and on pairs of vectors
(`ContinuousAlternatingMap.ext_fin_one`, `ContinuousAlternatingMap.ext_fin_two`).
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **The exterior derivative is local.**  If two forms agree near `x`, their exterior
derivatives agree at `x`. -/
theorem extDeriv_congr_of_eventuallyEq {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {x : M} (h : ∀ᶠ y in 𝓝 x, η y = η' y) : extDeriv I η x = extDeriv I η' x := by
  have h1 : formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)] formInChartB I x η' := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at h
    filter_upwards [Filter.eventually_map.1 h] with z hz
    simp only [formInChartB, hz]
  exact h1.extDerivWithin_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- If two forms agree on an open set, their exterior derivatives agree on this set. -/
theorem extDeriv_congr_of_eqOn {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {U : Set M} (hU : IsOpen U) (h : ∀ y ∈ U, η y = η' y) {x : M} (hx : x ∈ U) :
    extDeriv I η x = extDeriv I η' x :=
  extDeriv_congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) h)

omit [IsManifold I ∞ M] in
/-- The wedge product of a one-form and a form at a point depends only on the values of the
two forms at this point. -/
theorem wedgeOne_congr {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {α α' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β β' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂} {x : M} (hα : α x = α' x)
    (hβ : β x = β' x) : wedgeOne I B α β x = wedgeOne I B α' β' x := by
  show wedgeOneAt (E := E) B (α x) (β x) = wedgeOneAt (E := E) B (α' x) (β' x)
  rw [hα, hβ]

/-- The exterior derivative of a one-form `η` on a normed space, differentiable at `x`: on `u`,
`v` it is `D_u (η v) - D_v (η u)`. -/
theorem extDeriv_oneForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → E [⋀^Fin 1]→L[ℝ] V} {x : E} (h : DifferentiableAt ℝ η x) (u v : E) :
    extDeriv 𝓘(ℝ, E) (M := E) η x ![u, v] =
      fderiv ℝ (fun y => η y ![v]) x u - fderiv ℝ (fun y => η y ![u]) x v := by
  have key : _root_.extDeriv η x ![u, v] =
      fderiv ℝ (fun y => η y ![v]) x u - fderiv ℝ (fun y => η y ![u]) x v := by
    rw [_root_.extDeriv_apply h]
    have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    rw [Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  exact (congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] V => ζ ![u, v])
    (congrFun (extDeriv_self (E := E) (V := V) (k := 1) η) x)).trans key

end Manifold

/-- Two alternating one-forms with the same values on all vectors are equal. -/
theorem ContinuousAlternatingMap.ext_fin_one {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {α β : E [⋀^Fin 1]→L[ℝ] G} (h : ∀ v, α ![v] = β ![v]) : α = β := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have hm : m = ![m 0] := by
    funext k
    fin_cases k
    rfl
  rw [hm]
  exact h (m 0)

/-- Two alternating two-forms with the same values on all pairs of vectors are equal. -/
theorem ContinuousAlternatingMap.ext_fin_two {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {α β : E [⋀^Fin 2]→L[ℝ] G} (h : ∀ v w, α ![v, w] = β ![v, w]) : α = β := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have hm : m = ![m 0, m 1] := by
    funext k
    fin_cases k <;> rfl
  rw [hm]
  exact h (m 0) (m 1)
