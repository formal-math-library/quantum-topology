/-
Endomorphism algebras and finiteness of the extension of scalars of a linear category.
-/
import Canon.Lemmas.TensorCat.ScalarExt.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Endomorphism algebras of the extension of scalars

Let `C` be a `k`-linear category and `L` a commutative `k`-algebra.

* `TensorCat.ScalarExt.finite_hom`: the morphism spaces of `ScalarExt k L C` are finite over
  `L` when those of `C` are finite over `k`.
* `TensorCat.ScalarExt.endAlgEquiv X`: the endomorphism algebra of an object `X` of
  `ScalarExt k L C` is the `L`-algebra `L ⊗[k] End X.obj`. The two have the same elements,
  and the equivalence is the identity map: what it records is that the products agree.
-/

universe w w' v u

namespace TensorCat.ScalarExt

open CategoryTheory TensorProduct

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The morphism spaces of the extension of scalars are finite over `L` when those of `C` are
finite over `k`. -/
instance finite_hom (X Y : ScalarExt k L C) [Module.Finite k (X.obj ⟶ Y.obj)] :
    Module.Finite L (X ⟶ Y) :=
  inferInstanceAs (Module.Finite L (L ⊗[k] (X.obj ⟶ Y.obj)))

/-- The product of the algebra `L ⊗[k] End X.obj` is the composition of the extension of
scalars, in the order of the product of endomorphisms. -/
theorem mul_eq_comp (X : ScalarExt k L C) (s t : L ⊗[k] End X.obj) :
    s * t = CategoryStruct.comp (obj := ScalarExt k L C) (X := X) (Y := X) (Z := X) t s := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul]; exact (Limits.comp_zero (C := ScalarExt k L C)).symm
  | add s s' hs hs' =>
    rw [add_mul, hs, hs']
    exact (Preadditive.comp_add (C := ScalarExt k L C) _ _ _ t s s').symm
  | tmul a f =>
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero]; exact (Limits.zero_comp (C := ScalarExt k L C)).symm
    | add t t' ht ht' =>
      rw [mul_add, ht, ht']
      exact (Preadditive.add_comp (C := ScalarExt k L C) _ _ _ t t' _).symm
    | tmul b g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm a b]
      rfl

/-- The endomorphism algebra of an object `X` of the extension of scalars is the `L`-algebra
`L ⊗[k] End X.obj`; the equivalence is the identity map. -/
noncomputable def endAlgEquiv (X : ScalarExt k L C) : End X ≃ₐ[L] L ⊗[k] End X.obj where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' s t := (mul_eq_comp X s t).symm
  map_add' _ _ := rfl
  commutes' r := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    change r • homMk 1 (𝟙 X.obj) = _
    rw [smul_homMk, mul_one]
    rfl

end TensorCat.ScalarExt
