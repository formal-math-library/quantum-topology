/-
The supertrace of an endomorphism of a super vector space.
-/
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

/-!
# The supertrace

For a super vector space `V = V₀ ⊕ V₁` and an endomorphism `f` of `V`, the supertrace of `f` is
the trace of the block `V₀ → V₀` of `f` minus the trace of the block `V₁ → V₁`.  Equivalently it
is the trace of `P ∘ f`, where the parity operator `P` is the identity on `V₀` and minus the
identity on `V₁`.

A super vector space is given as a module with two complementary submodules, the even part
`part 0` and the odd part `part 1`.

## Main definitions

* `LieSuper.parityOperator part h`: the parity operator.
* `LieSuper.supertrace part h`: the supertrace, a linear form on the endomorphisms.
* `LieSuperalgebraB.supertrace g`: the supertrace on the space underlying a Lie superalgebra `g`.
-/

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

namespace LieSuper

/-- The parity operator of a super vector space with even part `part 0` and odd part `part 1`:
the projection onto the even part along the odd part minus the projection onto the odd part
along the even part.  It is the identity on even elements and minus the identity on odd
elements. -/
noncomputable def parityOperator (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1)) :
    Module.End R L :=
  (part 0).projection (part 1) h - (part 1).projection (part 0) h.symm

/-- The **supertrace** of an endomorphism `f` of a super vector space, a module with even part
`part 0` and odd part `part 1` complementary to each other: the trace of the even-to-even block
of `f` minus the trace of its odd-to-odd block, computed as the trace of the parity operator
composed with `f`.  It is a linear form on the endomorphisms.  If the module is not finite and
free the trace of Mathlib is zero by convention, and then so is the supertrace.

See more: cdm-vassiliev-book p.470
Convention: the two traces of the source's formula are those of the diagonal blocks on the even and on the odd part, the standard supertrace; on a module that is not finite and free the trace of Mathlib is zero, and so is the supertrace. -/
noncomputable def supertrace (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1)) :
    Module.End R L →ₗ[R] R :=
  LinearMap.trace R L ∘ₗ LinearMap.mul R (Module.End R L) (parityOperator part h)

end LieSuper

namespace LieSuperalgebraB

/-- The parity operator of the super vector space underlying a Lie superalgebra. -/
noncomputable abbrev parityOperator (g : LieSuperalgebraB R L) : Module.End R L :=
  LieSuper.parityOperator g.part g.isCompl

/-- The supertrace on the endomorphisms of the super vector space underlying a Lie
superalgebra. -/
noncomputable abbrev supertrace (g : LieSuperalgebraB R L) : Module.End R L →ₗ[R] R :=
  LieSuper.supertrace g.part g.isCompl

end LieSuperalgebraB
