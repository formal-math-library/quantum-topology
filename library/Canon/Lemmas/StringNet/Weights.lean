import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.TracePairing
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples

/-!
# Square roots of the dimensions as scalars

In a pivotal fusion category over `k` the endomorphisms of the unit object are the scalars, and
the dimension of an object is the multiple of the identity of the unit object by the scalar
`PivotalCategoryB.scalarDim`. This file turns equations between endomorphisms of the unit
object, the form in which square roots of the dimensions of the simple objects and of the sum
of their squares are given, into equations between scalars.

## Main results

* `StringNet.sq_eq_scalarDim_of_smul_id_eq_dim`: if `a ^ 2 • 𝟙 = dim X` then
  `a ^ 2 = scalarDim X`.
* `StringNet.ne_zero_of_sq_smul_id_eq_dim`: a square root of the dimension of a simple object
  is not zero.
* `StringNet.sq_eq_finsum_scalarDim_sq`: if `D ^ 2 • 𝟙` is the sum of the squares of the
  dimensions of the simple objects, then `D ^ 2` is the sum of the squares of their scalars.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- In a fusion category the dimension of an object is its scalar times the identity of the unit
object. -/
theorem scalarDim_smul_id (X : C) :
    PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X :=
  endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) (PivotalCategoryB.dim X)

/-- If `a • 𝟙` is the dimension of an object, then `a` is its scalar. -/
theorem eq_scalarDim_of_smul_id_eq_dim {X : C} {a : k}
    (h : a • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X) : a = PivotalCategoryB.scalarDim k X := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine smul_id_injective k h1 ?_
  change a • 𝟙 (𝟙_ C) = PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C)
  rw [h, scalarDim_smul_id]

/-- A square root of the dimension of an object, given as an endomorphism of the unit object,
squares to the scalar of the dimension. -/
theorem sq_eq_scalarDim_of_smul_id_eq_dim {X : C} {a : k}
    (h : a ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X) : a ^ 2 = PivotalCategoryB.scalarDim k X :=
  eq_scalarDim_of_smul_id_eq_dim k h

/-- A square root of the dimension of a simple object of a pivotal fusion category over an
algebraically closed field is not zero. -/
theorem ne_zero_of_sq_smul_id_eq_dim [IsAlgClosed k] {X : C} [Simple X] {a : k}
    (h : a ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X) : a ≠ 0 := by
  intro h0
  have h1 := sq_eq_scalarDim_of_smul_id_eq_dim k h
  rw [h0, zero_pow two_ne_zero] at h1
  exact scalarDim_ne_zero_of_simple k ‹IsFusion k C› X h1.symm

/-- A square root of the sum of the squares of the dimensions of the simple objects, given as an
endomorphism of the unit object, squares to the sum of the squares of their scalars. -/
theorem sq_eq_finsum_scalarDim_sq {Dg : k}
    (h : Dg ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out) :
    Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine smul_id_injective k h1 ?_
  change Dg ^ 2 • 𝟙 (𝟙_ C) =
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) • 𝟙 (𝟙_ C)
  rw [h, finsum_smul]
  refine finsum_congr fun i => ?_
  rw [← scalarDim_smul_id k i.out, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul, sq]

end StringNet
