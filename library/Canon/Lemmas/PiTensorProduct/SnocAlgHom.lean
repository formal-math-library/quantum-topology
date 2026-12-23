/-
Adding a last factor to a tensor product of a finite family of algebras.
-/
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Lemmas.PiTensorProduct.Snoc

/-!
# Tensor products of families of algebras indexed by `Fin (l + 1)`

For a family `A` of algebras indexed by `Fin (l + 1)`, the bilinear map `(x, a) ↦ x ⊗ a`
(`PiTensorProduct.snocTensor`) from the tensor product of the first `l` members and the last
member to the tensor product of the family comes from a homomorphism of algebras, for the
multiplication factor by factor.

## Main results

* `PiTensorProduct.snocOneAlgHom`: the homomorphism of algebras `x ↦ x ⊗ 1`.
* `PiTensorProduct.snocAlgHom`, `PiTensorProduct.snocAlgHom_tmul`: the homomorphism of algebras
  from `(⨂ m : Fin l, A m.castSucc) ⊗ A (Fin.last l)` to `⨂ m, A m` with `x ⊗ a ↦ x ⊗ a`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {l : ℕ} (A : Fin (l + 1) → Type*)
  [∀ m, Semiring (A m)] [∀ m, Algebra R (A m)]

/-- The multilinear map `x₁, …, x_l ↦ x₁ ⊗ ⋯ ⊗ x_l ⊗ 1`. -/
noncomputable def snocOneMultilinear :
    MultilinearMap R (fun m : Fin l => A m.castSucc) (⨂[R] m, A m) :=
  (LinearMap.applyₗ (1 : A (Fin.last l))).compMultilinearMap (snocMultilinear A)

/-- The value of `PiTensorProduct.snocOneMultilinear`. -/
theorem snocOneMultilinear_apply (x : ∀ m : Fin l, A m.castSucc) :
    snocOneMultilinear (R := R) A x = tprod R (Fin.snoc (α := A) x 1) :=
  rfl

/-- The family `1, …, 1` with a last member `1` added is the family `1, …, 1`. -/
theorem snoc_one_one : Fin.snoc (α := A) (1 : ∀ m : Fin l, A m.castSucc) 1 = 1 := by
  funext m
  cases m using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast j => rw [Fin.snoc_castSucc]; rfl

/-- Adding a last member is compatible with the multiplication member by member. -/
theorem snoc_mul_snoc (x y : ∀ m : Fin l, A m.castSucc) (a b : A (Fin.last l)) :
    Fin.snoc (α := A) (x * y) (a * b) = Fin.snoc (α := A) x a * Fin.snoc (α := A) y b := by
  funext m
  cases m using Fin.lastCases with
  | last => rw [Pi.mul_apply, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
  | cast j => rw [Pi.mul_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-- The homomorphism of algebras `x ↦ x ⊗ 1` from the tensor product of the first `l` members
of a family of `l + 1` algebras to the tensor product of the family. -/
noncomputable def snocOneAlgHom : (⨂[R] m : Fin l, A m.castSucc) →ₐ[R] ⨂[R] m, A m :=
  liftAlgHom (snocOneMultilinear A)
    (by rw [snocOneMultilinear_apply, snoc_one_one]; rfl)
    (fun x y => by
      rw [snocOneMultilinear_apply, snocOneMultilinear_apply, snocOneMultilinear_apply,
        tprod_mul_tprod, ← snoc_mul_snoc, mul_one])

/-- On pure tensors, `PiTensorProduct.snocOneAlgHom` adds a last factor `1`. -/
theorem snocOneAlgHom_tprod (x : ∀ m : Fin l, A m.castSucc) :
    snocOneAlgHom (R := R) A (tprod R x) = tprod R (Fin.snoc (α := A) x 1) := by
  rw [snocOneAlgHom, liftAlgHom_apply, lift.tprod, snocOneMultilinear_apply]

/-- The homomorphism `x ↦ x ⊗ 1` commutes with the homomorphism `a ↦ 1 ⊗ ⋯ ⊗ 1 ⊗ a` of the
last member. -/
theorem snocOneAlgHom_commute (x : ⨂[R] m : Fin l, A m.castSucc) (a : A (Fin.last l)) :
    Commute (snocOneAlgHom (R := R) A x) (singleAlgHom (R := R) (A := A) (Fin.last l) a) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul]
    refine Commute.smul_left ?_ c
    rw [snocOneAlgHom_tprod, singleAlgHom_apply]
    refine Commute.tprod ?_
    rw [commute_iff_eq]
    funext m
    cases m using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- The homomorphism of algebras `x ⊗ a ↦ x ⊗ a` from the tensor product of the tensor product
of the first `l` members of a family of `l + 1` algebras with the last member to the tensor
product of the family. -/
noncomputable def snocAlgHom :
    (⨂[R] m : Fin l, A m.castSucc) ⊗[R] A (Fin.last l) →ₐ[R] ⨂[R] m, A m :=
  Algebra.TensorProduct.lift (snocOneAlgHom A) (singleAlgHom (Fin.last l))
    (snocOneAlgHom_commute A)

/-- The homomorphism `PiTensorProduct.snocAlgHom` is the bilinear map
`PiTensorProduct.snocTensor` on pure tensors `x ⊗ a`. -/
theorem snocAlgHom_tmul (x : ⨂[R] m : Fin l, A m.castSucc) (a : A (Fin.last l)) :
    snocAlgHom (R := R) A (x ⊗ₜ[R] a) = snocTensor A x a := by
  rw [snocAlgHom, Algebra.TensorProduct.lift_tmul]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, snocOneAlgHom_tprod,
      singleAlgHom_apply, tprod_mul_tprod, snocTensor_tprod]
    congr 2
    funext m
    cases m using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, add_mul, hx, hy]

end PiTensorProduct
