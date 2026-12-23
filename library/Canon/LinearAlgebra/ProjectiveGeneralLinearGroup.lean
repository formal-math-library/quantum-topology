import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The projective general linear group of a vector space

`LinearEquiv.ProjGenLinGroup k V` is the group `PGL(V)` of a vector space `V` over a field `k`,
the linear automorphisms of `V` up to non-zero scalars. `Matrix.ProjGenLinGroup` is the same group
for `V = kⁿ`, with automorphisms written as matrices.

## Main definitions

* `LinearEquiv.ProjGenLinGroup`: the group `PGL(V)`.
-/

/-- The projective general linear group `PGL(V)` of a vector space `V` over a field `k`: the group
of linear automorphisms of `V` modulo its centre, which consists of the non-zero scalars. The
class of an automorphism `f` is `QuotientGroup.mk f`.

See more: lyubashenko-invariants-mcg p.48
Convention: the quotient is by the centre rather than by an explicit subgroup of scalars, as for `Matrix.ProjGenLinGroup`; the two agree for every vector space, of finite dimension or not. -/
abbrev LinearEquiv.ProjGenLinGroup (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    Type _ :=
  (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)
