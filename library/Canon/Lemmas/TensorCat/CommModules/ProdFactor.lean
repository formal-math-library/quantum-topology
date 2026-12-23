/-
The two factors of a product of a field with itself, as algebras over the product, and their
tensor products.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The two factors of `k × k`

A field `k` is an algebra over `k × k` in two ways, through the two projections. The modules
over `k × k` are the pairs of vector spaces, and these two algebras are the two pairs with one
line and one zero space. Their tensor products over `k × k` show how a tensor product over a
base depends on the two structure maps:

* `ProdFst k`, `ProdSnd k`: the field `k` as an algebra over `k × k` through the first and
  through the second projection;
* `subsingleton_prodFst_tensor_prodSnd`: `ProdFst k ⊗[k × k] ProdSnd k` is the zero ring, and
  `isZero_prodFst_tensor_prodSnd`: its finitely generated modules are zero objects;
* `prodFstTensorEquiv k : ProdFst k ⊗[k × k] ProdFst k ≃ₐ[k] k`, the multiplication.
-/

open TensorProduct

universe w

namespace TensorCat.CommModules

variable (k : Type w) [Field k]

/-- The field `k`, as an algebra over `k × k` through the first projection. -/
def ProdFst : Type w := k

/-- The field `k`, as an algebra over `k × k` through the second projection. -/
def ProdSnd : Type w := k

/-- The synonym `ProdFst k` of the field `k` is a field. -/
instance : Field (ProdFst k) := inferInstanceAs (Field k)

/-- The synonym `ProdSnd k` of the field `k` is a field. -/
instance : Field (ProdSnd k) := inferInstanceAs (Field k)

/-- The synonym `ProdFst k` is an algebra over `k`, as `k` is over itself. -/
instance : Algebra k (ProdFst k) := inferInstanceAs (Algebra k k)

/-- The synonym `ProdSnd k` is an algebra over `k`, as `k` is over itself. -/
instance : Algebra k (ProdSnd k) := inferInstanceAs (Algebra k k)

/-- The synonym `ProdFst k` is finite as a module over `k`. -/
instance : Module.Finite k (ProdFst k) := inferInstanceAs (Module.Finite k k)

/-- The synonym `ProdSnd k` is finite as a module over `k`. -/
instance : Module.Finite k (ProdSnd k) := inferInstanceAs (Module.Finite k k)

/-- The field `k` as an algebra over `k × k` through the first projection. -/
instance : Algebra (k × k) (ProdFst k) := (RingHom.fst k k).toAlgebra

/-- The field `k` as an algebra over `k × k` through the second projection. -/
instance : Algebra (k × k) (ProdSnd k) := (RingHom.snd k k).toAlgebra

/-- The actions of `k` and of `k × k` on `ProdFst k` form a scalar tower. -/
instance : IsScalarTower k (k × k) (ProdFst k) := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The actions of `k` and of `k × k` on `ProdSnd k` form a scalar tower. -/
instance : IsScalarTower k (k × k) (ProdSnd k) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- A pair of scalars acts on `ProdFst k` through its first entry. -/
theorem smul_prodFst (c : k × k) (x : ProdFst k) : c • x = (show k from c.1) * (show k from x) :=
  rfl

/-- A pair of scalars acts on `ProdSnd k` through its second entry. -/
theorem smul_prodSnd (c : k × k) (x : ProdSnd k) : c • x = (show k from c.2) * (show k from x) :=
  rfl

variable (k)

/-- The tensor product over `k × k` of the first and the second factor is zero: the idempotent
`(1, 0)` acts by the identity on the first factor and by zero on the second. -/
instance subsingleton_prodFst_tensor_prodSnd : Subsingleton (ProdFst k ⊗[k × k] ProdSnd k) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y =>
    have hx : ((1, 0) : k × k) • x = x := (smul_prodFst _ x).trans (one_mul _)
    have hy : ((1, 0) : k × k) • y = 0 := (smul_prodSnd _ y).trans (zero_mul _)
    rw [← hx, smul_tmul, hy, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The finitely generated modules over the tensor product over `k × k` of the first and the
second factor are zero objects. -/
theorem isZero_prodFst_tensor_prodSnd (M : FGModuleCat.{w} (ProdFst k ⊗[k × k] ProdSnd k)) :
    CategoryTheory.Limits.IsZero M := by
  have : Subsingleton M := Module.subsingleton (ProdFst k ⊗[k × k] ProdSnd k) M
  refine (CategoryTheory.Limits.IsZero.iff_id_eq_zero M).2 ?_
  ext x
  exact Subsingleton.elim _ _

/-- Multiplication by an element of the first factor is the action of a pair of scalars. -/
instance compatibleSMul_prodFst :
    CompatibleSMul (k × k) (ProdFst k) (ProdFst k) (ProdFst k) :=
  ⟨fun a m n => by
    have h : ∀ z : ProdFst k, a • z = ((show k from a, 0) : k × k) • z := fun _ => rfl
    rw [h m, h n, smul_tmul]⟩

/-- The tensor product over `k × k` of the first factor with itself is `k`, by the
multiplication. -/
noncomputable def prodFstTensorEquiv : ProdFst k ⊗[k × k] ProdFst k ≃ₐ[k] k :=
  (Algebra.TensorProduct.lmulEquiv (k × k) (ProdFst k)).restrictScalars k

/-- The isomorphism `prodFstTensorEquiv` multiplies the two entries of a pure tensor. -/
theorem prodFstTensorEquiv_tmul (x y : ProdFst k) :
    prodFstTensorEquiv k (x ⊗ₜ[k × k] y) = (show k from x) * (show k from y) :=
  rfl

end TensorCat.CommModules
