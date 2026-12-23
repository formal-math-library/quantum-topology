import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# The symmetric algebra of a super vector space

The symmetric algebra of a super vector space, as a quotient of its tensor algebra, and the
inclusion of the generators.

## Main definitions

* `Canon.FiniteType.SuperGrading.SymmetricAlgebra`: the algebra `S(V)`.
* `Canon.FiniteType.SuperGrading.symmι`: the inclusion of `V` in `S(V)`.
-/

noncomputable section

namespace Canon.FiniteType.SuperGrading

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (G : SuperGrading K V)

/-- The supercommutation relations `x y = (-1) ^ (|x| |y|) y x` in the tensor algebra, with
`x x = 0` for odd `x`, which follows from them unless the characteristic is two. -/
def SymmetricRel (a b : TensorAlgebra K V) : Prop :=
  (∃ i j : ZMod 2, ∃ x ∈ G.part i, ∃ y ∈ G.part j,
    a = TensorAlgebra.ι K x * TensorAlgebra.ι K y ∧
      b = koszulSign K i j • (TensorAlgebra.ι K y * TensorAlgebra.ι K x)) ∨
  ∃ x ∈ G.part 1, a = TensorAlgebra.ι K x * TensorAlgebra.ι K x ∧ b = 0

/-- The symmetric algebra `S(V)` of a super vector space: the tensor algebra modulo
`x y = (-1) ^ (|x| |y|) y x` for homogeneous `x` and `y` and `x x = 0` for odd `x`: in every
characteristic the symmetric algebra of the even part times the exterior algebra of the odd part.


-/
def SymmetricAlgebra : Type _ := RingQuot G.SymmetricRel
deriving Ring, Algebra K

/-- The quotient map of the tensor algebra onto `S(V)`. -/
def symmMk : TensorAlgebra K V →ₐ[K] G.SymmetricAlgebra :=
  RingQuot.mkAlgHom K G.SymmetricRel

theorem symmMk_surjective : Function.Surjective G.symmMk :=
  RingQuot.mkAlgHom_surjective K G.SymmetricRel

/-- The inclusion of the generators `V` in `S(V)`. -/
def symmι : V →ₗ[K] G.SymmetricAlgebra :=
  G.symmMk.toLinearMap ∘ₗ TensorAlgebra.ι K

theorem symmMk_ι (v : V) : G.symmMk (TensorAlgebra.ι K v) = G.symmι v := rfl

end Canon.FiniteType.SuperGrading
