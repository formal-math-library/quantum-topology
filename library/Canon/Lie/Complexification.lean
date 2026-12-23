/-
The complexification of a compact group by its representative functions.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Complexifications of compact groups

The complexification of a compact Lie group `G` is the affine algebraic group `G_ℂ = Spec H` over
`ℂ` whose functions `H` restrict along `G → G_ℂ(ℂ)` bijectively to the representative functions
of `G`, the continuous functions with finite-dimensional spaces of translates.

## Main definitions

* `IsRepresentativeFunction f`: `f` is a representative function.
* `HopfAlgebra.IsComplexification ι`: `ι` presents `Spec H` as the complexification of its source.
-/

/-- A complex function on a topological group is **representative** if it is continuous and its
right translates span a finite-dimensional space.

Original citation: Bröcker, tom Dieck, Representations of Compact Lie Groups.
See more: standard notion (Casselman, Compact groups as algebraic groups, Section 1, before Lemma 1.4) -/
def IsRepresentativeFunction {G : Type*} [Mul G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  Continuous f ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : G => fun x : G => f (x * g)))

namespace HopfAlgebra

/-- The homomorphism `ι` from the topological group `G` to the `ℂ`-points of the affine group
scheme `Spec H` makes `Spec H` the **complexification** of `G`: evaluation along `ι` identifies
`H` with the algebra of the representative functions on `G`.

Original citation: Bröcker, tom Dieck, Representations of Compact Lie Groups.
See more: standard notion (Casselman, Compact groups as algebraic groups, Section 2, Propositions 2.1 and 2.3,
Theorem 2.5; Conrad, Reductive group schemes; Tannaka–Chevalley)
Convention: meant for a compact Lie group `G`, for which `H` is then of finite type and unique up to a unique isomorphism; the complexified group is given by its algebra of functions. -/
structure IsComplexification {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [CommRing H]
    [HopfAlgebra ℂ H] (ι : G →* WithConv (H →ₐ[ℂ] ℂ)) : Prop where
  /-- A function on `Spec H` is determined by its values on `G`. -/
  injective : Function.Injective fun (f : H) (g : G) => (ι g).ofConv f
  /-- The restrictions to `G` are exactly the representative functions. -/
  range_eq : Set.range (fun (f : H) (g : G) => (ι g).ofConv f) = {f | IsRepresentativeFunction f}

end HopfAlgebra
