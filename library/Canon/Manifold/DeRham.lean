import Canon.Manifold.DifferentialForm
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The de Rham cohomology of a smooth manifold

The smooth real differential forms of degree `q` on a smooth manifold `M` form a real vector
space, the exterior derivative is a linear map from forms of degree `q` to forms of degree
`q + 1`, and the de Rham cohomology of `M` in degree `q` is the quotient of the closed forms of
degree `q` by the exact ones.

## Main definitions

* `Manifold.smoothForms I M q`: the real vector space of smooth forms of degree `q` on `M`.
* `Manifold.extDerivLinear I M q`: the exterior derivative as a linear map on these.
* `Manifold.exactForms I M q`: the exact forms of degree `q`.
* `Manifold.deRhamCohomology I M q`: the de Rham cohomology of `M` in degree `q`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The real vector space `Ω^q(M)` of smooth real differential forms of degree `q` on the
manifold `M`, with the sum and the multiples of forms taken pointwise. -/
def smoothForms (q : ℕ) : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | IsSmoothForm I η}
  add_mem' := fun h₁ h₂ => h₁.add h₂
  zero_mem' := isSmoothForm_zero
  smul_mem' := fun c _ h => h.const_smul c

/-- The exterior derivative `d : Ω^q(M) → Ω^(q+1)(M)`, as a linear map on the smooth forms of
degree `q`. -/
def extDerivLinear (q : ℕ) :
    smoothForms I M q →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) where
  toFun η := extDeriv I η.1
  map_add' η₁ η₂ := extDeriv_add η₁.2 η₂.2
  map_smul' c η := extDeriv_smul c η.1

/-- The exact forms of degree `q`: the forms `dζ` with `ζ` a smooth form of degree `q - 1`; in
degree zero only the zero form, the forms of degree `-1` being zero. -/
def exactForms : (q : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
  | 0 => ⊥
  | q + 1 => LinearMap.range (extDerivLinear I M q)

set_option backward.inferInstanceAs.wrap false in
/-- The de Rham cohomology `H_DR^q(M)` of the smooth manifold `M` in degree `q`: the cohomology
of the cochain complex of real vector spaces formed by the smooth differential forms `Ω^q(M)`
and the exterior derivative `d : Ω^q(M) → Ω^(q+1)(M)`. It is the real vector space of the
closed forms of degree `q`, the smooth forms `η` with `dη = 0`, modulo the exact forms, the
forms `dζ` with `ζ` a smooth form of degree `q - 1`; in degree zero nothing is divided out.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §78.2, Definition after Theorem 78.3; Carron,
L² harmonics forms on non compact manifolds, arXiv:0704.3194
Convention: forms are real valued and given pointwise, as in `Manifold.IsSmoothForm`; the manifold may have boundary or corners. -/
def deRhamCohomology (q : ℕ) : Type _ :=
  LinearMap.ker (extDerivLinear I M q) ⧸
    (exactForms I M q).comap ((smoothForms I M q).subtype ∘ₗ
      (LinearMap.ker (extDerivLinear I M q)).subtype)
deriving AddCommGroup, Module ℝ

end Manifold
