import Canon.LinearAlgebra.TateVectorSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

universe u v

namespace LinearMap.BilinForm

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  [IsTopologicalAddGroup V]

/-- A bilinear form `B` on a (Tate) vector space `V` is *continuous and non-degenerate* if
`B : V × V → k` is continuous (`k` discrete) and the induced map `V → V*`, `v ↦ B(v, ·)`, is an
isomorphism of topological vector spaces onto the topological dual `V*`. The map is recorded by
its values, so that the dual is the library's `Module.TateDual` and the isomorphism is the one
induced by `B`, not an arbitrary one.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.10 (p. 20).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 143).
Catalogue: rt-def-non-degenerate-continuous-symmetric-bilinear-form-tate-vecto,
rt-def-lagrangian-subspace-tate-space-nondegenerate-symmetric-bilin. -/
structure IsTateNondegenerate (B : LinearMap.BilinForm k V) : Prop where
  /-- `B : V × V → k` is jointly continuous, `k` discrete. -/
  continuous : @Continuous (V × V) k _ ⊥ fun p => B p.1 p.2
  /-- `v ↦ B(v, ·)` is an isomorphism of topological vector spaces `V ≃ V*`. -/
  exists_continuousLinearEquiv : ∃ e : V ≃L[k] Module.TateDual k V, ∀ v w, e v w = B v w

end LinearMap.BilinForm

namespace Module

/-- A *Tate orthogonal form* on a topological vector space `V` over a field
`k` of characteristic `≠ 2` (`2` invertible): a symmetric form `B` inducing an isomorphism of
topological vector spaces `V ≃ V*`. Its orthogonal complements `Λ^⊥` are Mathlib's
`LinearMap.BilinForm.orthogonal` of `form`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.10 (p. 20).
Catalogue: rt-def-non-degenerate-continuous-symmetric-bilinear-form-tate-vecto. -/
structure TateOrthogonalForm (k : Type u) [Field k] [Invertible (2 : k)] (V : Type v)
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V] where
  /-- The bilinear form `B`. -/
  form : LinearMap.BilinForm k V
  /-- `B` is symmetric. -/
  isSymm : form.IsSymm
  /-- `B` is continuous and induces an isomorphism of topological vector spaces `V ≃ V*`. -/
  isTateNondegenerate : form.IsTateNondegenerate

namespace TateOrthogonalForm

variable {k : Type u} [Field k] [Invertible (2 : k)] {V : Type v} [AddCommGroup V] [Module k V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] (Q : TateOrthogonalForm k V)

/-- A subspace `L` of a Tate space with a non-degenerate symmetric form is *Lagrangian* if
`L^⊥ = L`: isotropic and maximal so. No closedness is imposed separately (`L^⊥` is closed, so a
Lagrangian is closed); in the zero space the zero subspace is Lagrangian.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 143).
Catalogue: rt-def-lagrangian-subspace-tate-space-nondegenerate-symmetric-bilin. -/
def IsLagrangian (L : Submodule k V) : Prop :=
  Q.form.orthogonal L = L

/-- A *Lagrangian lattice* `Λ ⊂ V`: a lattice (open and bounded, `Submodule.IsTateLattice`) with
`Λ = Λ^⊥`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 1.5.10 (p. 20).
Catalogue: rt-def-lagrangian-lattice. -/
def IsLagrangianLattice (Λ : Submodule k V) : Prop :=
  Λ.IsTateLattice ∧ Q.IsLagrangian Λ

end TateOrthogonalForm

end Module
