/-
Adding a first factor to a tensor product of a finite family of modules.
-/
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products of families indexed by `Fin (l + 1)`, with the first factor apart

For a family `V` of modules indexed by `Fin (l + 1)`, the tensor product of the family is the
tensor product of its first member with that of the others.  This file gives the bilinear map
`(x, z) ↦ x ⊗ z` (`PiTensorProduct.consTensor`).  Its image spans the tensor product of the family
(`PiTensorProduct.induction_consTensor`), bilinear maps factor through it
(`PiTensorProduct.liftCons`), and tensor products of linear maps act on it factor by factor
(`PiTensorProduct.map_consTensor`).

With the first two members apart the bilinear map is `PiTensorProduct.consPairTensor`, and the
tensor product of a family of two modules is that of its members (`PiTensorProduct.finTwoEquiv`).  A
linear map `φ` from one module to the tensor product of two others gives a map `φ ⊗ 1` of tensor
products of families (`PiTensorProduct.splitPair`, `PiTensorProduct.splitFirst`).
-/

namespace PiTensorProduct

open scoped TensorProduct

variable {R : Type*} [CommSemiring R] {l : ℕ} (V : Fin (l + 1) → Type*)
  [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)]

/-- The bilinear map `(x, z) ↦ x ⊗ z` from the first member of a family of `l + 1` modules and the
tensor product of the others to the tensor product of the family. -/
noncomputable def consTensor :
    V 0 →ₗ[R] (⨂[R] m : Fin l, V m.succ) →ₗ[R] ⨂[R] m, V m :=
  lift.toLinearMap ∘ₗ (tprod R).curryLeft

/-- On pure tensors, `x₀ ⊗ (x₁ ⊗ ⋯ ⊗ x_l) = x₀ ⊗ x₁ ⊗ ⋯ ⊗ x_l`. -/
theorem consTensor_tprod (x : V 0) (y : ∀ m : Fin l, V m.succ) :
    consTensor V x (tprod R y) = tprod R (Fin.cons (α := V) x y) :=
  lift.tprod _

/-- A tensor product of linear maps acts on `x ⊗ z` factor by factor. -/
theorem map_consTensor {W : Fin (l + 1) → Type*} [∀ m, AddCommMonoid (W m)] [∀ m, Module R (W m)]
    (f : ∀ m, V m →ₗ[R] W m) (x : V 0) (z : ⨂[R] m : Fin l, V m.succ) :
    map f (consTensor V x z) = consTensor W (f 0 x) (map (fun m : Fin l => f m.succ) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, consTensor_tprod, map_tprod]
    refine congrArg (c • tprod R ·) (funext fun m => ?_)
    cases m using Fin.cases <;> rfl
  | add y z hy hz => simp only [map_add, hy, hz]

variable {V} in
/-- The tensors `x ⊗ z` span the tensor product of the family. -/
theorem induction_consTensor {p : (⨂[R] m, V m) → Prop} (z : ⨂[R] m, V m)
    (h : ∀ x y, p (consTensor V x y)) (hadd : ∀ x y, p x → p y → p (x + y)) : p z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have := h (c • x 0) (tprod R fun m => x m.succ)
    rwa [map_smul, LinearMap.smul_apply, consTensor_tprod,
      show Fin.cons (x 0) (fun m : Fin l => x m.succ) = x from Fin.cons_self_tail x] at this
  | add x y hx hy => exact hadd x y hx hy

/-- The linear map on the tensor product of the family which is given by a bilinear map on its first
member and the tensor product of the others. -/
noncomputable def liftCons {E : Type*} [AddCommMonoid E] [Module R E]
    (f : V 0 →ₗ[R] (⨂[R] m : Fin l, V m.succ) →ₗ[R] E) : (⨂[R] m, V m) →ₗ[R] E :=
  lift (lift.symm.toLinearMap ∘ₗ f).uncurryLeft

theorem liftCons_consTensor {E : Type*} [AddCommMonoid E] [Module R E]
    (f : V 0 →ₗ[R] (⨂[R] m : Fin l, V m.succ) →ₗ[R] E) (x : V 0) (z : ⨂[R] m : Fin l, V m.succ) :
    liftCons V f (consTensor V x z) = f x z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    rw [map_smul, map_smul, map_smul, consTensor_tprod, liftCons, lift.tprod]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The bilinear map `(x ⊗ y, z) ↦ x ⊗ y ⊗ z` from the tensor product of the first two members of a
family of `l + 2` modules and that of the others to the tensor product of the family. -/
noncomputable def consPairTensor (V : Fin (l + 2) → Type*) [∀ m, AddCommMonoid (V m)]
    [∀ m, Module R (V m)] :
    V 0 ⊗[R] V (Fin.succ 0) →ₗ[R] (⨂[R] m : Fin l, V m.succ.succ) →ₗ[R] ⨂[R] m, V m :=
  TensorProduct.lift ((LinearMap.llcomp R _ _ _).compl₁₂ (consTensor V)
    (consTensor (R := R) fun m => V m.succ))

theorem consPairTensor_tmul (V : Fin (l + 2) → Type*) [∀ m, AddCommMonoid (V m)]
    [∀ m, Module R (V m)] (x : V 0) (y : V (Fin.succ 0)) (z : ⨂[R] m : Fin l, V m.succ.succ) :
    consPairTensor V (x ⊗ₜ[R] y) z = consTensor V x (consTensor (fun m => V m.succ) y z) :=
  rfl

section Pair

variable (A : Fin 2 → Type*) [∀ m, AddCommMonoid (A m)] [∀ m, Module R (A m)]

/-- The tensor product of a family of two modules, indexed by `Fin 2`, is the tensor product of its
two members. -/
noncomputable def finTwoEquiv : (⨂[R] m, A m) ≃ₗ[R] A 0 ⊗[R] A (Fin.succ 0) :=
  LinearEquiv.ofLinearMap
    (lift
      { toFun := fun u => u 0 ⊗ₜ[R] u (Fin.succ 0)
        map_update_add' := fun u m x y => by
          fin_cases m <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        map_update_smul' := fun u m c x => by
          fin_cases m <;> simp [TensorProduct.smul_tmul'] })
    ((consPairTensor A).flip (tprod R fun m : Fin 0 => m.elim0))
    (TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, LinearMap.flip_apply, consPairTensor_tmul, consTensor_tprod,
        consTensor_tprod, lift.tprod]
      rfl)
    (PiTensorProduct.ext <| MultilinearMap.ext fun u => by
      rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, lift.tprod]
      refine (congrArg (consTensor A (u 0)) (consTensor_tprod _ _ _)).trans
        ((consTensor_tprod _ _ _).trans (congrArg (tprod R) (funext fun m => ?_)))
      fin_cases m <;> rfl)

theorem finTwoEquiv_tprod (u : ∀ m, A m) :
    finTwoEquiv A (tprod R u) = u 0 ⊗ₜ[R] u (Fin.succ 0) :=
  lift.tprod _

theorem finTwoEquiv_symm_apply (t : A 0 ⊗[R] A (Fin.succ 0)) :
    (finTwoEquiv A).symm t = consPairTensor A t (tprod R fun m : Fin 0 => m.elim0) :=
  rfl

end Pair

section Labels

variable {P : Type*} (V : P → Type*) [∀ p, AddCommMonoid (V p)] [∀ p, Module R (V p)]
  (lam : Fin (l + 2) → P) {ν : P}

/-- The map `φ ⊗ 1` to the tensor product of the modules `V (lam m)`, for a linear map `φ` from a
module `V ν` to the tensor product of the first two of them. -/
noncomputable def splitPair (φ : V ν →ₗ[R] V (lam 0) ⊗[R] V (lam (Fin.succ 0))) :
    (⨂[R] m, V (Fin.cons (α := fun _ => P) ν (fun m => lam m.succ.succ) m)) →ₗ[R]
      ⨂[R] m, V (lam m) :=
  liftCons _ (consPairTensor (fun m => V (lam m)) ∘ₗ φ)

theorem splitPair_consTensor (φ : V ν →ₗ[R] V (lam 0) ⊗[R] V (lam (Fin.succ 0))) (x : V ν)
    (z : ⨂[R] m : Fin l, V (lam m.succ.succ)) :
    splitPair V lam φ (consTensor (R := R)
      (fun m => V (Fin.cons (α := fun _ => P) ν (fun m => lam m.succ.succ) m)) x z) =
      consPairTensor (fun m => V (lam m)) (φ x) z :=
  liftCons_consTensor _ _ _ _

/-- The map `φ ⊗ 1` to the tensor product of the modules `V (lam m)`, for a linear map `φ` from a
module `V ν` to the tensor product of the family of the first two of them. -/
noncomputable def splitFirst (φ : V ν →ₗ[R] ⨂[R] m : Fin 2, V (![lam 0, lam 1] m)) :
    (⨂[R] m, V (Fin.cons (α := fun _ => P) ν (fun m => lam m.succ.succ) m)) →ₗ[R]
      ⨂[R] m, V (lam m) :=
  splitPair V lam ((finTwoEquiv fun m => V (![lam 0, lam 1] m)).toLinearMap ∘ₗ φ)

end Labels

end PiTensorProduct
