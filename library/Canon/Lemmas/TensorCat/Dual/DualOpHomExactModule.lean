/-
The chosen internal Homs of a finite bimodule category that is exact as a left module category
are right exact and linear in each variable.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpHom
import Canon.Lemmas.TensorCat.Dual.HomPairingExactModule

/-!
# The internal Hom pairing of an exact module category

For a finite bimodule category `M` from `A` to `B`, the internal Homs `Hom(m₁, m)` in `A` are
chosen once (`TensorCat.FinBimodCat.dualOpInternalHom`). When `M` is exact as a left module
category over `A`, that is `P ⊙ₗ m` is projective for every projective object `P` of `A`, the
functor of two variables `(m, m₁) ↦ Hom(m₁, m)` is right exact and linear in each variable
(`TensorCat.FinBimodCat.isRightExactBilinear_ihomFunctor_of_projective`). This is the exactness
that the internal Hom pairing of `M` with its dual needs; for semisimple `M` it holds for every
additive functor.
-/

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

namespace TensorCat.FinBimodCat

universe v u

attribute [local instance] FinTensorCat.rigidCategory opLinear

/-- The internal Hom of a finite bimodule category `M` from `A` to `B` that is exact as a left
module category over `A`, that is `P ⊙ₗ m` is projective for every projective object `P` of `A`
and every object `m` of `M`, is right exact and linear in each variable. -/
theorem isRightExactBilinear_ihomFunctor_of_projective {k : Type v} [Field k]
    {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)
    (hM : ∀ (P : A.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m)) :
    IsRightExactBilinear k (Ostrik.ihomFunctor M.dualOpInternalHom) :=
  M.isRightExactBilinear_ihomFunctor_of_projective_actionObj M.dualOpInternalHom hM

end TensorCat.FinBimodCat
