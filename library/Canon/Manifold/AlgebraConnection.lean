/-
Connections with values in a topological algebra, and their curvature.
-/
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Connections with values in a topological algebra

Let `X` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`, and let `A` be a
topological algebra with unit over the real numbers.  An algebra over the complex numbers is one
over the real numbers by restriction of scalars, and forms on a real manifold are real-linear on
tangent vectors in both cases, so the complex case is included.

A connection with values in `A` is a differential one-form on `X` with values in `A`; its
curvature is the two-form `dΩ + Ω ∧ Ω`, the values being multiplied in `A`.

The algebra is not assumed to be normed: in the application to knot invariants it is the
completion of a graded algebra, a product of finite-dimensional spaces.  Mathlib's `ContDiffOn`
asks for values in a normed space, while its Fréchet derivative is defined for functions with
values in any topological vector space.  Smoothness of a form with values in `A` is therefore
stated with iterated Fréchet derivatives (`Manifold.ContDiffOnTVS`).  Read in a chart, a one-form
is a map from the model space `E` to the continuous linear forms on `E` with values in `A`, a
topological vector space under uniform convergence on bounded sets; this map is asked to be `n`
times continuously differentiable for every `n`.  The exterior derivative in the curvature is
computed from the Fréchet derivative of that map.

## Main definitions

* `Manifold.ContDiffOnTVS n f s`: the function `f`, with values in a topological vector space, is
  `n` times continuously differentiable on the set `s`.
* `Manifold.AlgebraValuedConnection I X A`: the connections on `X` with values in `A`.
* `Manifold.AlgebraValuedConnection.curvature Ω`: the curvature of `Ω`, a two-form on `X` with
  values in `A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section ContDiffOnTVS

/-- The function `f`, from the normed space `E` to a topological vector space `F`, is `n` times
continuously differentiable on the set `s`, by iterated Fréchet derivatives within `s`.  For
`n = 0` this says that `f` is continuous on `s`.  For `n + 1` it says that there is a map `f'`
from `E` to the continuous linear maps from `E` to `F` such that, at every point `x` of `s`, the
map `f' x` is a Fréchet derivative of `f` within `s`, and such that `f'` is `n` times continuously
differentiable on `s`; the continuous linear maps from `E` to `F` carry the topology of uniform
convergence on bounded sets.  For a normed space `F` and a set with unique derivatives this is
Mathlib's `ContDiffOn`, which is stated for normed spaces of values only. -/
def ContDiffOnTVS : ℕ → ∀ {F : Type (max u v)} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F], (E → F) → Set E → Prop
  | 0, _, _, _, _, _, _, f, s => ContinuousOn f s
  | n + 1, F, _, _, _, _, _, f, s =>
    ∃ f' : E → E →L[ℝ] F, (∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) ∧ ContDiffOnTVS n f' s

variable {F : Type (max u v)} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- A constant function is `n` times continuously differentiable on every set. -/
theorem contDiffOnTVS_const (n : ℕ) (c : F) (s : Set E) :
    ContDiffOnTVS.{u, v} n (fun _ : E => c) s := by
  induction n generalizing F with
  | zero => exact continuousOn_const
  | succ n ih => exact ⟨fun _ => 0, fun x _ => hasFDerivWithinAt_const c x s, ih 0⟩

/-- A continuous linear map is `n` times continuously differentiable on every set. -/
theorem contDiffOnTVS_continuousLinearMap (n : ℕ) (L : E →L[ℝ] F) (s : Set E) :
    ContDiffOnTVS.{u, v} n L s := by
  cases n with
  | zero => exact L.continuous.continuousOn
  | succ n => exact ⟨fun _ => L, fun x _ => L.hasFDerivWithinAt, contDiffOnTVS_const n L s⟩

end ContDiffOnTVS

variable {H : Type*} [TopologicalSpace H]

/-- The one-form `η` on `X`, with values in the topological vector space `A`, read in the
preferred chart at `x₀`.  At a point `z` of the chart's image, with `x` the point of `X` of
coordinates `z`, its value on a vector `w` of the model space `E` is the value of `η x` on the
tangent vector at `x` whose coordinates in the chart at `x₀` are `w`.  Outside the image of the
chart the value is not meaningful. -/
def oneFormInChart (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {A : Type v} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A]
    (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A) (x₀ : X) : E → E [⋀^Fin 1]→L[ℝ] A :=
  fun z =>
    (η ((extChartAt I x₀).symm z)).compContinuousLinearMap
      (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))

/-- A connection on the smooth manifold `X` with values in the topological algebra `A`: a
differential one-form `Ω` on `X` with values in `A`.  It is given by a continuous real-linear map
from each tangent space of `X` to `A`, and it is smooth: read in the preferred chart at any point
(`Manifold.oneFormInChart`), it is a map from the image of the chart to the continuous linear
forms on the model space with values in `A`, and this map is `n` times continuously
differentiable for every `n` (`Manifold.ContDiffOnTVS`).

See more: bar-natan-vassiliev-invariants p.21
Convention: only the real structure of `A` is used (a complex algebra is a real one by restriction of scalars); `A` need not be normed: smoothness is by iterated Fréchet derivatives of the form read in charts, which is ordinary smoothness if `A` is normed. -/
structure AlgebraValuedConnection (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (A : Type v) [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℝ A] where
  /-- The connection form: a linear form with values in `A` on each tangent space. -/
  toFun : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A
  /-- Read in each preferred chart, the connection form is `n` times continuously differentiable
  on the image of the chart, for every `n`. -/
  smooth' : ∀ (x₀ : X) (n : ℕ),
    ContDiffOnTVS.{u, v} n (oneFormInChart I toFun x₀) (extChartAt I x₀).target

namespace AlgebraValuedConnection

variable {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {A : Type v} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
  [IsTopologicalRing A] [ContinuousSMul ℝ A]

instance : CoeFun (AlgebraValuedConnection I X A)
    fun _ => (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A :=
  ⟨toFun⟩

omit [IsTopologicalRing A] [ContinuousSMul ℝ A] in
/-- A linear form with values in `A` is additive in its vector. -/
theorem map_vec_add (a : E [⋀^Fin 1]→L[ℝ] A) (x y : E) : a ![x + y] = a ![x] + a ![y] := by
  rw [Matrix.cons_fin_one, Matrix.cons_fin_one, Matrix.cons_fin_one]
  exact map_add ((ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1)).symm a) x y

omit [IsTopologicalRing A] [ContinuousSMul ℝ A] in
/-- A linear form with values in `A` commutes with multiplication by real numbers. -/
theorem map_vec_smul (a : E [⋀^Fin 1]→L[ℝ] A) (c : ℝ) (x : E) : a ![c • x] = c • a ![x] := by
  rw [Matrix.cons_fin_one, Matrix.cons_fin_one]
  exact map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1)).symm a) c x

/-- For a continuous linear map `D` from the normed space `E` to the linear forms on `E` with
values in `A`, and one such form `a`: the continuous bilinear map
`(u, v) ↦ D u v + a u * a v`, as a continuous multilinear map on pairs of vectors of `E`. -/
def curvaturePairing (D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] A) (a : E [⋀^Fin 1]→L[ℝ] A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) A where
  toFun m := D (m 0) ![m 1] + a ![m 0] * a ![m 1]
  map_update_add' := by
    intro _ m i x y
    fin_cases i
    · simp [map_vec_add, add_mul]
      abel
    · simp [map_vec_add, mul_add]
      abel
  map_update_smul' := by
    intro _ m i c x
    fin_cases i
    · simp [map_vec_smul, smul_add]
    · simp [map_vec_smul, smul_add]
  cont := by fun_prop

/-- The curvature `F_Ω = dΩ + Ω ∧ Ω` of the connection `Ω`, a two-form on `X` with values in `A`;
the values of `Ω ∧ Ω` are multiplied in `A`.  Its value at the point `x` on tangent vectors `u`,
`v` is `(∂ᵤ Ω) v - (∂ᵥ Ω) u + Ω u * Ω v - Ω v * Ω u`: the formula for forms with values in
matrices, with derivatives in `A` in place of derivatives of matrix entries.  Here `∂ᵤ Ω` is the
derivative in the direction `u`, at the coordinates of `x`, of `Ω` read in the preferred chart at
`x` (`Manifold.oneFormInChart`); it is taken within the range of the model with corners, so that
boundary points are allowed.  The value is the alternating map obtained from the bilinear map
`(u, v) ↦ (∂ᵤ Ω) v + Ω u * Ω v` by subtracting the same map with `u` and `v` exchanged.

See more: bar-natan-vassiliev-invariants p.21
Convention: `dΩ (u, v) = (∂ᵤ Ω) v - (∂ᵥ Ω) u`, `(Ω ∧ Ω) (u, v) = Ω u * Ω v - Ω v * Ω u`, no factorials; `∂Ω` is `fderivWithin` of the form read in the chart: a derivative exists, unique if `A` is Hausdorff; else `fderivWithin` takes one, and any other gives a value in the same open sets of `A`. -/
def curvature (Ω : AlgebraValuedConnection I X A) (x : X) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] A :=
  show E [⋀^Fin 2]→L[ℝ] A from
    ContinuousMultilinearMap.alternatization
      (curvaturePairing
        (fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x))
        (show E [⋀^Fin 1]→L[ℝ] A from Ω x))

end AlgebraValuedConnection

end Manifold
