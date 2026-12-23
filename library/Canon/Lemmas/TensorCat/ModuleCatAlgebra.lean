/-
Algebras over a commutative ring as algebra objects of its category of modules.
-/
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Algebras as algebra objects of the category of modules

Let `A` be an algebra over a commutative ring `k`.  Mathlib's
`ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)` makes the `k`-module `A` a
monoid object of `ModuleCat k`, with multiplication `LinearMap.mul' k A`.  This file computes,
on elements, the composites through which this multiplication acts on the outer factors of
`A ⊗ A`.
-/

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace TensorCat

namespace ModuleCatAlgebra

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- Multiplying the first two factors of `A ⊗ A ⊗ A`, on elements. -/
theorem mul_whiskerRight_associator_inv_apply (a : A) (x : A ⊗[k] A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (μ[ModuleCat.of k A] ▷ ModuleCat.of k A).hom
        ((α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).inv.hom (a ⊗ₜ[k] x)) =
      (a ⊗ₜ[k] (1 : A)) * x := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    erw [ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, mul_add]

/-- Multiplying the last two factors of `A ⊗ A ⊗ A`, on elements. -/
theorem mul_whiskerLeft_associator_hom_apply (x : A ⊗[k] A) (a : A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (ModuleCat.of k A ◁ μ[ModuleCat.of k A]).hom
        ((α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).hom.hom (x ⊗ₜ[k] a)) =
      x * ((1 : A) ⊗ₜ[k] a) := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    erw [ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, add_mul]

/-- The multiplication map is linear for left multiplication on the first factor. -/
theorem mul'_tmul_one_mul (a : A) (x : A ⊗[k] A) :
    LinearMap.mul' k A ((a ⊗ₜ[k] (1 : A)) * x) = a * LinearMap.mul' k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The multiplication map is linear for right multiplication on the second factor. -/
theorem mul'_mul_one_tmul (x : A ⊗[k] A) (a : A) :
    LinearMap.mul' k A (x * ((1 : A) ⊗ₜ[k] a)) = LinearMap.mul' k A x * a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- The left action of `A` on the image of a linear map `f : A → A ⊗ A`, on elements. -/
theorem whiskerLeft_ofHom_mul_apply (f : A →ₗ[k] A ⊗[k] A) (a b : A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (ModuleCat.of k A ◁ ModuleCat.ofHom f ≫
        (α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).inv ≫
        μ[ModuleCat.of k A] ▷ ModuleCat.of k A).hom (a ⊗ₜ[k] b) =
      (a ⊗ₜ[k] (1 : A)) * f b := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  rw [← mul_whiskerRight_associator_inv_apply]
  rfl

/-- The right action of `A` on the image of a linear map `f : A → A ⊗ A`, on elements. -/
theorem whiskerRight_ofHom_mul_apply (f : A →ₗ[k] A ⊗[k] A) (a b : A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (ModuleCat.ofHom f ▷ ModuleCat.of k A ≫
        (α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).hom ≫
        ModuleCat.of k A ◁ μ[ModuleCat.of k A]).hom (a ⊗ₜ[k] b) =
      f a * ((1 : A) ⊗ₜ[k] b) := by
  let _ := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
  rw [← mul_whiskerLeft_associator_hom_apply]
  rfl

/-- A linear map after the multiplication, on elements. -/
theorem mul_comp_ofHom_apply (f : A →ₗ[k] A ⊗[k] A) (a b : A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (μ[ModuleCat.of k A] ≫ ModuleCat.ofHom f).hom (a ⊗ₜ[k] b) = f (a * b) :=
  rfl

/-- The multiplication after a linear map, on elements. -/
theorem ofHom_comp_mul_apply (f : A →ₗ[k] A ⊗[k] A) (a : A) :
    letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)
    (ModuleCat.ofHom f ≫ μ[ModuleCat.of k A]).hom a = LinearMap.mul' k A (f a) :=
  rfl

/-- The linear map `a ↦ (a ⊗ 1) * e` from `A` to `A ⊗ A`, for an element `e` of `A ⊗ A`. -/
def mulLeftTmulOne (e : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A where
  toFun a := (a ⊗ₜ[k] (1 : A)) * e
  map_add' a b := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' r a := by rw [← TensorProduct.smul_tmul', smul_mul_assoc, RingHom.id_apply]

/-- The value of `mulLeftTmulOne e` at `a` is `(a ⊗ 1) * e`. -/
theorem mulLeftTmulOne_apply (e : A ⊗[k] A) (a : A) :
    mulLeftTmulOne e a = (a ⊗ₜ[k] (1 : A)) * e :=
  rfl

end ModuleCatAlgebra

end TensorCat
