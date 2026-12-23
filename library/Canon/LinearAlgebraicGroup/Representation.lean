/-
Rational representations of a complex linear algebraic group and their differentials.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RepresentationTheory.Basic
import Canon.LinearAlgebraicGroup.LieAlgebra

/-!
# Rational representations

Let `G` be a subgroup of `GL n ℂ`, in practice a Zariski closed one.  A representation of `G` on
a complex vector space is rational when its matrix coefficients are regular functions on `G`.
Such a representation has a differential, a representation of the Lie algebra of `G`.

## Main definitions

* `LinearAlgebraicGroup.IsRational G R`: the representation `R` of `G` is rational.
* `LinearAlgebraicGroup.IsDifferential G R r`: the family `r` of endomorphisms indexed by the Lie
  algebra of `G` is the differential of the representation `R`.
-/

open scoped Matrix.Norms.L2Operator

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The representation `R` of the subgroup `G` of `GL n ℂ` on the complex vector space `V` is
**rational**: every matrix coefficient `g ↦ φ (R g v)`, for a vector `v` and a linear form `φ`,
is the restriction to `G` of a regular function on `GL n ℂ`.

See more: standard textbooks -/
def IsRational (R : Representation ℂ G V) : Prop :=
  ∀ (v : V) (φ : Module.Dual ℂ V), ∃ f ∈ regularFunctions n ℂ, ∀ g : G, φ (R g v) = f g

/-- The family `r` of endomorphisms of `V`, indexed by the Lie algebra of the subgroup `G` of
`GL n ℂ`, is the **differential** of the representation `R` of `G` on `V`: for every `A` in the
Lie algebra whose one-parameter group `t ↦ exp (t A)` lies in `G`, and all vectors `v` and linear
forms `φ`, the function `t ↦ φ (R (exp (t A)) v)` of the real variable `t` has derivative
`φ (r A v)` at `0`.

See more: standard textbooks
Convention: the one-parameter group is given as a map `γ` from the real numbers to `G` with `γ t = exp (t A)`; every element of the Lie algebra of a Zariski closed subgroup has one, and for another subgroup the condition is empty at the elements that have none. -/
def IsDifferential (R : Representation ℂ G V) (r : lieAlgebra G → Module.End ℂ V) : Prop :=
  ∀ (A : lieAlgebra G) (γ : ℝ → G),
    (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) →
      ∀ (v : V) (φ : Module.Dual ℂ V), HasDerivAt (fun t : ℝ => φ (R (γ t) v)) (φ (r A v)) 0

end LinearAlgebraicGroup
