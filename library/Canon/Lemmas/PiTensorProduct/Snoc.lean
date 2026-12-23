/-
Adding a last factor to a tensor product of a finite family of modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products of families indexed by `Fin (l + 1)`

For a family `V` of modules indexed by `Fin (l + 1)`, the tensor product of the family is the
tensor product of the first `l` members with the last one.  This file gives the bilinear map
`(x, y) ↦ x ⊗ y` (`PiTensorProduct.snocTensor`) and shows that tensor products of linear maps
act on it factor by factor.  It also records that the tensor product of a family of linear maps
is subtractive and homogeneous in each member.
-/

namespace PiTensorProduct

open scoped TensorProduct

section Snoc

variable {R : Type*} [CommSemiring R] {l : ℕ} (V : Fin (l + 1) → Type*)
  [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)]

/-- The multilinear map sending `x₁, …, x_l` to the linear map `y ↦ x₁ ⊗ ⋯ ⊗ x_l ⊗ y`. -/
noncomputable def snocMultilinear :
    MultilinearMap R (fun m : Fin l => V m.castSucc) (V (Fin.last l) →ₗ[R] ⨂[R] m, V m) where
  toFun x :=
    { toFun := fun y => tprod R (Fin.snoc (α := V) x y)
      map_add' := fun y z => by
        rw [← Fin.update_snoc_last (α := V) 0 x (y + z), MultilinearMap.map_update_add,
          Fin.update_snoc_last, Fin.update_snoc_last]
      map_smul' := fun c y => by
        rw [← Fin.update_snoc_last (α := V) 0 x (c • y), MultilinearMap.map_update_smul,
          Fin.update_snoc_last, RingHom.id_apply] }
  map_update_add' := by
    intro dec x m a b
    obtain rfl : dec = fun a b => instDecidableEqFin l a b := Subsingleton.elim _ _
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [Fin.snoc_update (α := V), Fin.snoc_update (α := V), Fin.snoc_update (α := V),
      MultilinearMap.map_update_add]
  map_update_smul' := by
    intro dec x m c a
    obtain rfl : dec = fun a b => instDecidableEqFin l a b := Subsingleton.elim _ _
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [Fin.snoc_update (α := V), Fin.snoc_update (α := V), MultilinearMap.map_update_smul]

/-- The bilinear map `(x, y) ↦ x ⊗ y` from the tensor product of the first `l` members of a
family of `l + 1` modules and the last member to the tensor product of the family. -/
noncomputable def snocTensor :
    (⨂[R] m : Fin l, V m.castSucc) →ₗ[R] V (Fin.last l) →ₗ[R] ⨂[R] m, V m :=
  lift (snocMultilinear V)

/-- On pure tensors, `(x₁ ⊗ ⋯ ⊗ x_l) ⊗ y = x₁ ⊗ ⋯ ⊗ x_l ⊗ y`. -/
theorem snocTensor_tprod (x : ∀ m : Fin l, V m.castSucc) (y : V (Fin.last l)) :
    snocTensor V (tprod R x) y = tprod R (Fin.snoc (α := V) x y) := by
  rw [snocTensor, lift.tprod]
  rfl

/-- A tensor product of linear maps on `(x₁ ⊗ ⋯ ⊗ x_l) ⊗ y` acts factor by factor. -/
theorem map_snocTensor (f : ∀ m, V m →ₗ[R] V m) (x : ⨂[R] m : Fin l, V m.castSucc)
    (y : V (Fin.last l)) :
    map f (snocTensor V x y) =
      snocTensor V (map (fun m : Fin l => f m.castSucc) x) (f (Fin.last l) y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    rw [snocTensor_tprod, map_tprod, map_tprod, snocTensor_tprod]
    congr 1
    funext m'
    cases m' using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast k => simp only [Fin.snoc_castSucc]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

end Snoc

/-- Rescaling the members of a family of linear maps rescales their tensor product by the
product of the scalars. -/
theorem map_smul_family {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R] {s t : ι → Type*}
    [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] [∀ i, AddCommMonoid (t i)]
    [∀ i, Module R (t i)] (c : ι → R) (f : ∀ i, s i →ₗ[R] t i) :
    map (fun i => c i • f i) = (∏ i, c i) • map f :=
  (mapMultilinear R s t).map_smul_univ c f

section Ring

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {s t : ι → Type*}
  [∀ i, AddCommGroup (s i)] [∀ i, Module R (s i)] [∀ i, AddCommGroup (t i)]
  [∀ i, Module R (t i)]

/-- The tensor product of a family of linear maps is subtractive in each member. -/
protected theorem map_update_sub (f : ∀ i, s i →ₗ[R] t i) (i : ι) (u v : s i →ₗ[R] t i) :
    map (Function.update f i (u - v)) =
      map (Function.update f i u) - map (Function.update f i v) := by
  rw [eq_sub_iff_add_eq, ← PiTensorProduct.map_update_add, sub_add_cancel]

/-- The tensor product of a family of linear maps with a zero member is zero. -/
protected theorem map_update_zero (f : ∀ i, s i →ₗ[R] t i) (i : ι) :
    map (Function.update f i 0) = 0 := by
  have h := PiTensorProduct.map_update_smul f i (0 : R) (0 : s i →ₗ[R] t i)
  rwa [zero_smul, zero_smul] at h

end Ring

end PiTensorProduct
