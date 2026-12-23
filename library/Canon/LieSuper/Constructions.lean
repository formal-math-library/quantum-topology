/-
The abelian Lie superalgebra on a super vector space.
-/
import Canon.LieSuper.Basic

/-!
# Abelian Lie superalgebras

Any super vector space, that is, a module with two complementary submodules as even and odd
part, is a Lie superalgebra with the bracket that is identically zero.

## Main definitions

* `LieSuperalgebraB.abelian part h`: the abelian Lie superalgebra with the given parts.
-/

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **abelian Lie superalgebra** on a super vector space: the module `L` with even part
`part 0` and odd part `part 1` and with the bracket that is identically zero, `[x, y] = 0` for
all `x`, `y`. -/
def abelian (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1)) :
    LieSuperalgebraB R L where
  part := part
  isCompl := h
  bracket := 0
  bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
  bracket_skew := fun _ _ _ _ _ _ => by simp
  jacobi := fun _ _ _ _ _ _ _ _ _ => by simp

end LieSuperalgebraB
