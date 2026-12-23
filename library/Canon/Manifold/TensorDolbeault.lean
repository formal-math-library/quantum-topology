/-
Dolbeault cohomology with values in the tensor powers of the holomorphic cotangent bundle.
-/
import Canon.Manifold.AtiyahClass
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Dolbeault cohomology with coefficients in `(T*)^{⊗r}`

The operator `∂̄` is complex linear on the smooth forms of type `(0, q)` with values in the `r`-th
tensor power of the holomorphic cotangent bundle.  Its closed forms modulo its values form the
groups `H^{0,q}(X, (T*)^{⊗r})`; for `r = 0` these are the groups `H^{0,q}(X)`.

## Main definitions

* `Manifold.TensorDolbeaultCohomology E X r q`: the group `H^{0,q}(X, (T*)^{⊗r})`.
* `Manifold.TensorDolbeaultCohomology.IsClassOf Φ c`: `c` is the class of the form `Φ`.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 6

noncomputable section

namespace Manifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Type*) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The complex vector space of the smooth forms of type `(0, q)` with values in `(T*)^{⊗r}`. -/
def tensorForms (r q : ℕ) :
    Submodule ℂ ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r) where
  carrier := {Φ | IsSmoothTensorForm Φ}
  add_mem' {a b} ha hb := ⟨fun x => (ha.1 x).add (hb.1 x), fun x₀ => by
    refine ((ha.2 x₀).add (hb.2 x₀)).congr fun z _ => ?_
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rfl⟩
  zero_mem' := ⟨fun _ => isAntilinearForm_zero (E := E) (V := CovariantTensor E r), fun x₀ => by
    refine (contDiffOn_const (c := (0 : E [⋀^Fin q]→L[ℝ] CovariantTensor E r))).congr fun z _ => ?_
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rfl⟩
  smul_mem' c a ha := ⟨fun x => (ha.1 x).const_smul c, fun x₀ => by
    refine ((ha.2 x₀).const_smul c).congr fun z _ => ?_
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rfl⟩

/-- The operator `∂̄` as a complex linear map on these forms. -/
def tensorDolbeaultLinear (r q : ℕ) :
    tensorForms E X r q →ₗ[ℂ]
      ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] CovariantTensor E r) where
  toFun Φ := tensorDolbeault Φ.1 Φ.2
  map_add' Φ Ψ := by
    funext x
    have hd : ∀ Θ : tensorForms E X r q,
        DifferentiableAt ℝ (tensorFormInChart x Θ.1) (extChartAt 𝓘(ℂ, E) x x) := fun Θ =>
      ((Θ.2.2 x).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))).differentiableAt (by simp)
    show antilinearPart (_root_.extDeriv (tensorFormInChart x (Φ.1 + Ψ.1)) _) =
      antilinearPart (_root_.extDeriv (tensorFormInChart x Φ.1) _) +
        antilinearPart (_root_.extDeriv (tensorFormInChart x Ψ.1) _)
    rw [show tensorFormInChart x (Φ.1 + Ψ.1) =
      tensorFormInChart x Φ.1 + tensorFormInChart x Ψ.1 from funext fun z =>
        ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl,
      _root_.extDeriv_add (hd Φ) (hd Ψ), antilinearPart_add]
  map_smul' c Φ := by
    funext x
    have hd : DifferentiableAt ℝ (tensorFormInChart x Φ.1) (extChartAt 𝓘(ℂ, E) x x) :=
      ((Φ.2.2 x).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))).differentiableAt (by simp)
    show antilinearPart (_root_.extDeriv (tensorFormInChart x (c • Φ.1)) _) =
      c • antilinearPart (_root_.extDeriv (tensorFormInChart x Φ.1) _)
    rw [show tensorFormInChart x (c • Φ.1) = c • tensorFormInChart x Φ.1 from funext fun z =>
        ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl,
      ← antilinearPart_smul]
    congr 1
    refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
    rw [_root_.extDeriv, _root_.extDeriv, fderiv_const_smul hd]
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum, mul_left_comm c]

/-- The `∂̄`-exact forms of type `(0, q)` with values in `(T*)^{⊗r}`: in degree zero only the zero
form. -/
def tensorExactForms (r : ℕ) :
    (q : ℕ) → Submodule ℂ ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
  | 0 => ⊥
  | q + 1 => LinearMap.range (tensorDolbeaultLinear E X r q)

set_option backward.inferInstanceAs.wrap false in
/-- The Dolbeault cohomology `H^{0,q}(X, (T*)^{⊗r})` of the complex manifold `X` with values in
the `r`-th tensor power of its holomorphic cotangent bundle: the smooth forms of type `(0, q)`
with these values killed by `∂̄`, modulo the forms `∂̄ψ`.

See more: standard textbooks
Convention: coefficients are the tensor powers of the holomorphic cotangent bundle, rank `0` the functions; in degree zero nothing is divided out; forms are real alternating forms given pointwise, read in the chart at each point, on a complex manifold modelled on a complex normed space. -/
def TensorDolbeaultCohomology (r q : ℕ) : Type _ :=
  LinearMap.ker (tensorDolbeaultLinear E X r q) ⧸
    (tensorExactForms E X r q).comap ((tensorForms E X r q).subtype ∘ₗ
      (LinearMap.ker (tensorDolbeaultLinear E X r q)).subtype)
deriving AddCommGroup, Module ℂ

variable {E X}

/-- The class of a closed smooth form of type `(0, q)` with values in `(T*)^{⊗r}`. -/
def TensorDolbeaultCohomology.mk {r q : ℕ} :
    LinearMap.ker (tensorDolbeaultLinear E X r q) →ₗ[ℂ] TensorDolbeaultCohomology E X r q :=
  Submodule.mkQ _

/-- The class `c` is that of the form `Φ`: the form is smooth, of type `(0, q)` with values in
`(T*)^{⊗r}` and killed by `∂̄`, and `c` is its class.

See more: standard textbooks -/
def TensorDolbeaultCohomology.IsClassOf {r q : ℕ}
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (c : TensorDolbeaultCohomology E X r q) : Prop :=
  ∃ (h : IsSmoothTensorForm Φ) (h' : tensorDolbeault Φ h = 0),
    TensorDolbeaultCohomology.mk ⟨⟨Φ, h⟩, LinearMap.mem_ker.2 h'⟩ = c

end Manifold

end
