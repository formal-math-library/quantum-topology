import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.RepresentationTheory.Basic

open scoped TensorProduct

namespace InnerProductSpace

/-- A representation `ρ` of the complex spin group `Spin^c(V)` on a complex vector space `W` is a
*spin representation* when some irreducible `Cl^c(V)`-module structure on `W` restricts to `ρ`:
there is a `ℂ`-algebra map `f : ℂ ⊗[ℝ] Cl(V) → End_ℂ(W)` such that `W` is non-zero, the only
`ℂ`-subspaces of `W` invariant under every `f a` are `0` and `W`, and `ρ g = f g` for every
`g ∈ Spin^c(V) ⊂ (ℂ ⊗[ℝ] Cl(V))ˣ`. `ℂ`-subspaces suffice because
`z ⊗ 1` acts as `z`.

Not claimed: that a spin representation exists for every `V`, or that it is unique up to
isomorphism (the classification of pdf p. 157 is a result, not part of the definition).

See more: Bohn, Introduction to Seiberg–Witten theory on 3-manifolds, Appendix D,
Definition (D, 1.2), pdf p. 158 (printed p. 153).
Catalogue: qt-def-spin-representation-of-spin-c. -/
def IsSpinRepresentation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [_hV : FiniteDimensional ℝ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (spinc V) W) : Prop :=
  ∃ f : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) →ₐ[ℂ] Module.End ℂ W,
    Nontrivial W ∧ (∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ g : spinc V, ρ g = f ((g : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ) :
        ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))

end InnerProductSpace
