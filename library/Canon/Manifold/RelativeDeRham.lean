/-
De Rham cohomology of forms with Dirichlet conditions on a part of the boundary.
-/
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Relative de Rham cohomology

Let `j : N → M` be a smooth map, typically the inclusion of the boundary of a manifold, and `s` an
open subset of `N`, typically a union of components.  The smooth forms on `M` whose pull-back along
`j` is zero on `s` form a subcomplex of the de Rham complex of `M`.  For a union `s` of boundary
components this is the complex of forms with Dirichlet conditions on that part of the boundary, and
its cohomology is `H^•(M, j(s))`.

## Main definitions

* `Manifold.relativeForms I M J j s q`: the smooth forms of degree `q` with vanishing pull-back
  on `s`.
* `Manifold.relativeExactForms I M J j s q`: the derivatives of such forms.
* `Manifold.relativeDeRhamCohomology I M J j s q`: the relative cohomology, with the class map
  `Manifold.relativeClass`.
-/

open TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (j : N → M) (s : Set N)

variable {I M J j} in
/-- A smooth function, as an element of the type of smooth maps. -/
abbrev _root_.ContMDiff.toContMDiffMap (hj : ContMDiff J I ∞ j) : C^∞⟮J, N; I, M⟯ :=
  ⟨j, hj⟩

/-- The real vector space of the smooth forms of degree `q` on `M` whose pull-back along
`j : N → M` is zero at every point of `s`. -/
def relativeForms (q : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | IsSmoothForm I η ∧ ∀ y ∈ s, pullback J I j η y = 0}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun y hy => by
    rw [pullback_add, Pi.add_apply, h₁.2 y hy, h₂.2 y hy, add_zero]⟩
  zero_mem' := ⟨isSmoothForm_zero, fun y _ => by rw [pullback_zero]; rfl⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun y hy => by
    rw [pullback_smul, Pi.smul_apply, h.2 y hy, smul_zero]⟩

/-- The exterior derivative on the forms with vanishing pull-back on `s`, as a linear map. -/
def relativeExtDerivLinear (q : ℕ) :
    relativeForms I M J j s q →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :=
  extDerivLinear I M q ∘ₗ Submodule.inclusion fun _ h => h.1

/-- The derivatives of the forms with vanishing pull-back on `s`: the relative exact forms.  In
degree zero only the zero form. -/
def relativeExactForms : (q : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
  | 0 => ⊥
  | q + 1 => LinearMap.range (relativeExtDerivLinear I M J j s q)

set_option backward.inferInstanceAs.wrap false in
/-- The de Rham cohomology `H^q_D(M)` of the manifold `M` with Dirichlet conditions on the open part
`s` of a manifold `N` that is mapped to `M` by the smooth map `j`: the closed smooth forms of degree
`q` whose pull-back along `j` is zero on `s`, modulo the derivatives of smooth forms of degree
`q - 1` with the same property.  In the source `N` is the boundary of `M`, with its inclusion `j`,
and `s` a union of components of `N`.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the source has the inclusion of a union of boundary components, here any smooth map from an open part of a manifold is allowed; only pull-backs vanish on `s`, not the forms themselves. -/
def relativeDeRhamCohomology (j : C^∞⟮J, N; I, M⟯) (s : Opens N) (q : ℕ) : Type _ :=
  LinearMap.ker (relativeExtDerivLinear I M J j s q) ⧸
    (relativeExactForms I M J j s q).comap ((relativeForms I M J j s q).subtype ∘ₗ
      (LinearMap.ker (relativeExtDerivLinear I M J j s q)).subtype)
deriving AddCommGroup, Module ℝ

/-- The class of a closed form with vanishing pull-back on `s`. -/
def relativeClass (j : C^∞⟮J, N; I, M⟯) (s : Opens N) (q : ℕ) :
    LinearMap.ker (relativeExtDerivLinear I M J j s q) →ₗ[ℝ]
      relativeDeRhamCohomology I M J j s q :=
  Submodule.mkQ _

end Manifold
