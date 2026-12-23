/-
The supercommutator and the supercentre of a superalgebra.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic

/-!
# Supercommutator and supercentre

A superalgebra is an algebra `A` graded by `ZMod 2`: Mathlib's `GradedAlgebra 𝒜` for a family
`𝒜 : ZMod 2 → Submodule R A` (`𝒜 0` the even part, `𝒜 1` the odd part).

## Main definitions

* `LieSuper.superCommutator 𝒜`: the bilinear operation with `[x, y] = x y - (-1)^(i j) y x` for
  `x` of degree `i` and `y` of degree `j`.
* `LieSuper.superCenter 𝒜`: the submodule of elements whose supercommutator with every element
  vanishes.

The lemmas are in `Canon.Lemmas.LieSuper.SuperCenter`.
-/

namespace LieSuper

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The supercommutator of a superalgebra `A = 𝒜 0 ⊕ 𝒜 1`: the bilinear operation given on
homogeneous elements `x` of degree `i` and `y` of degree `j` by `[x, y] = x y - (-1)^(i j) y x`.
For arbitrary elements it is the sum of the supercommutators of their homogeneous components.

See more: cdm-vassiliev-book p.470 -/
noncomputable def superCommutator (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    A →ₗ[R] A →ₗ[R] A :=
  ∑ i : ZMod 2, ∑ j : ZMod 2,
    ((LinearMap.mul R A).compl₁₂ (GradedAlgebra.proj 𝒜 i) (GradedAlgebra.proj 𝒜 j) -
      (-1 : R) ^ (i.val * j.val) •
        (LinearMap.mul R A).flip.compl₁₂ (GradedAlgebra.proj 𝒜 i) (GradedAlgebra.proj 𝒜 j))

/-- The supercentre of a superalgebra: the elements whose supercommutator with every element of
the algebra is zero.

See more: cdm-vassiliev-book p.470 -/
noncomputable def superCenter (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] : Submodule R A :=
  LinearMap.ker (superCommutator 𝒜)

end LieSuper
