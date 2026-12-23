/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# The product of tensors over the parts of a disjoint union

The tensor power of a module over a disjoint union of finite sets has a product with values in it,
of tensors over the parts.  Over a commutative algebra it is the product of the tensors with units
in the other places, and every module is a summand of one.

## Main definitions

* `PiTensorProduct.sigmaTensor`: the product.

## Main results

* `PiTensorProduct.sigmaTensor_tprod`: the product of pure tensors.
* `PiTensorProduct.multilinearMap_ext`: multilinear maps that agree on pure tensors are equal.
* `PiTensorProduct.map_sigmaTensor`: the product is natural.
-/

open scoped TensorProduct

noncomputable section

namespace PiTensorProduct

variable {k N : Type*} [CommRing k] [Fintype N] {O : N → Type*}

section Algebra

variable {B A : Type*} [CommRing B] [Algebra k B] [AddCommGroup A] [Module k A]

variable (k O B) in
open Classical in
/-- A tensor over one part, with units in the other places. -/
def insertOne (n : N) : (⨂[k] _ : O n, B) →ₗ[k] ⨂[k] _ : (Σ n, O n), B :=
  lift (((tprod k (s := fun _ : Σ n, O n => B)).domDomRestrict (fun i => i.1 = n)
    fun _ => 1).domDomCongr (Equiv.sigmaSubtype n))

/-- The product over the parts of pure tensors with units in the other places. -/
theorem prod_insertOne_tprod (b : ∀ n, O n → B) :
    ∏ n, insertOne k O B n (tprod k (b n)) = tprod k fun i : Σ n, O n => b i.1 i.2 := by
  classical
  simp only [insertOne, lift.tprod, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domDomRestrict_apply]
  rw [← tprod_prod]
  congr 1
  funext ⟨n, o⟩
  rw [Finset.prod_apply, Fintype.prod_eq_single n fun m hm => dif_neg (Ne.symm hm)]
  exact dif_pos rfl

variable (O) in
/-- The product of tensors of a summand of a commutative algebra. -/
def summandTensor (i : A →ₗ[k] B) (s : B →ₗ[k] A) :
    MultilinearMap k (fun n => ⨂[k] _ : O n, A) (⨂[k] _ : (Σ n, O n), A) :=
  (map fun _ => s).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra k N (⨂[k] _ : (Σ n, O n), B)).compLinearMap
      fun n => insertOne k O B n ∘ₗ map fun _ => i)

/-- The product of pure tensors of a summand of a commutative algebra. -/
theorem summandTensor_tprod {i : A →ₗ[k] B} {s : B →ₗ[k] A} (h : ∀ a, s (i a) = a)
    (a : ∀ n, O n → A) :
    summandTensor O i s (fun n => tprod k (a n)) = tprod k fun j => a j.1 j.2 := by
  have h1 : summandTensor O i s (fun n => tprod k (a n)) =
      map (fun _ => s) (∏ n, insertOne k O B n (map (fun _ => i) (tprod k (a n)))) := rfl
  simp only [h1, map_tprod, prod_insertOne_tprod (fun n o => i (a n o)), h]

end Algebra

variable (k O) (A : Type*) [AddCommGroup A] [Module k A]

/-- There is a product of tensors over the parts of a disjoint union. -/
theorem exists_sigmaTensor : ∃ J : MultilinearMap k (fun n => ⨂[k] _ : O n, A)
    (⨂[k] _ : (Σ n, O n), A), ∀ a : ∀ n, O n → A,
      J (fun n => tprod k (a n)) = tprod k fun i => a i.1 i.2 := by
  let _ : Module kᵐᵒᵖ A := Module.compHom A ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k A := ⟨fun _ _ => rfl⟩
  exact ⟨summandTensor O (TrivSqZeroExt.inrHom k A) (TrivSqZeroExt.sndHom k A),
    summandTensor_tprod fun _ => rfl⟩

/-- **The product of tensors** over the parts of a disjoint union. -/
def sigmaTensor : MultilinearMap k (fun n => ⨂[k] _ : O n, A) (⨂[k] _ : (Σ n, O n), A) :=
  (exists_sigmaTensor k O A).choose

variable {A}

/-- **The product of pure tensors** is the pure tensor of all their factors. -/
theorem sigmaTensor_tprod (a : ∀ n, O n → A) :
    sigmaTensor k O A (fun n => tprod k (a n)) = tprod k fun i => a i.1 i.2 :=
  (exists_sigmaTensor k O A).choose_spec a

variable {k O}

open Classical in
/-- Multilinear maps of families of tensors that agree on the families of pure tensors are
equal. -/
theorem multilinearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : MultilinearMap k (fun n => ⨂[k] _ : O n, A) M}
    (h : ∀ a : ∀ n, O n → A, f (fun n => tprod k (a n)) = g fun n => tprod k (a n)) : f = g := by
  suffices H : ∀ (s : Finset N) (w : ∀ n, ⨂[k] _ : O n, A),
      (∀ n ∉ s, ∃ a, w n = tprod k a) → f w = g w from
    MultilinearMap.ext fun w => H Finset.univ w fun n hn => absurd (Finset.mem_univ n) hn
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    choose a ha using fun n => hw n (Finset.notMem_empty n)
    rw [funext ha]
    exact h a
  | insert m s _ ih =>
    intro w hw
    have h1 : f.toLinearMap w m = g.toLinearMap w m := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun a => ih _ fun n hn => ?_)
      obtain rfl | hm := eq_or_ne n m
      · exact ⟨a, Function.update_self ..⟩
      · rw [Function.update_of_ne hm]
        exact hw n fun h => (Finset.mem_insert.1 h).elim hm hn
    have h2 := LinearMap.congr_fun h1 (w m)
    rwa [MultilinearMap.toLinearMap_apply, MultilinearMap.toLinearMap_apply,
      Function.update_eq_self] at h2

/-- Linear maps of the factors act on a product of tensors part by part. -/
theorem map_sigmaTensor {B : Type*} [AddCommGroup B] [Module k B] (f : A →ₗ[k] B)
    (w : ∀ n, ⨂[k] _ : O n, A) :
    map (fun _ => f) (sigmaTensor k O A w) = sigmaTensor k O B fun n => map (fun _ => f) (w n) := by
  refine DFunLike.congr_fun (multilinearMap_ext
    (f := (map fun _ => f).compMultilinearMap (sigmaTensor k O A))
    (g := (sigmaTensor k O B).compLinearMap fun n => map fun _ => f) fun a => ?_) w
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, map_tprod,
    sigmaTensor_tprod]

end PiTensorProduct
