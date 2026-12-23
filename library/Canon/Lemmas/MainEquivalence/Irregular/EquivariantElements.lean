/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements

/-!
# Elements of modules with equivariant inverse images

Let `α` be a map from the spectrum of `R ⊗ S` to that of `R`, for instance an action of the group
`Spec S`.  If the inverse images of a module along `α` and along the projection are isomorphic, then
each element `x` gives finitely many functions in `S`: a polynomial in derivations of `S` that kills
these functions kills `x`, where the derivations act through the fields on `Spec R` related to them
by `α`.

## Main definitions

* `DerivedGeometry.SmoothCrystals.secondFactor`: polynomials in derivations of the second factor.
* `DerivedGeometry.SmoothCrystals.secondFactorFinite`: elements killed by the polynomials that kill
  finitely many functions.

## Main results

* `DerivedGeometry.SmoothCrystals.exists_finset_forall_lift_smul_eq_zero`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory DerivedGeometry

universe u v

/-- The commutator of a derivation with a function. -/
theorem Derivation.toOperator_mul_mulOperator {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (r : R) : D.toOperator * mulOperator r =
      (mulOperator (D r) + mulOperator r * D.toOperator : differentialOperators k R) :=
  Subtype.ext (LinearMap.ext fun s ↦ by
    change D (r * s) = D r * s + r * D s
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm s, add_comm])

namespace DerivedGeometry.SmoothCrystals

section

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {N : Type*} [AddCommGroup N] [Module (differentialOperators k (R ⊗[k] S)) N]
  {Ξ : Type*} (δ : Ξ → Derivation k S S)

variable (R) in
/-- Polynomials in derivations of the second factor as operators. -/
def secondFactor : FreeAlgebra k Ξ →ₐ[k] differentialOperators k (R ⊗[k] S) :=
  FreeAlgebra.lift k fun i ↦ (δ i).onSecondFactor.toOperator

/-- Polynomials in derivations of the second factor act on multiples of an element that is constant
along this factor. -/
theorem secondFactor_smul {v : N}
    (hv : ∀ d : Derivation k S S, (d.onSecondFactor (A := R)).toOperator • v = 0)
    (p : FreeAlgebra k Ξ) (a : S) :
    secondFactor R δ p •
        (mulOperator ((1 : R) ⊗ₜ[k] a) : differentialOperators k (R ⊗[k] S)) • v =
      (mulOperator ((1 : R) ⊗ₜ[k] FreeAlgebra.lift k (fun i ↦ (δ i : S →ₗ[k] S)) p a) :
        differentialOperators k (R ⊗[k] S)) • v := by
  induction p using FreeAlgebra.induction generalizing a with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, ← mul_smul]
    congr 1
    refine Subtype.ext (LinearMap.ext fun t ↦ ?_)
    change c • ((1 : R) ⊗ₜ[k] a * t) = (1 : R) ⊗ₜ[k] (c • a) * t
    rw [TensorProduct.tmul_smul, smul_mul_assoc]
  | grade1 i =>
    rw [secondFactor, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← mul_smul,
      Derivation.toOperator_mul_mulOperator, add_smul, mul_smul, hv, smul_zero, add_zero]
    rfl
  | mul p q hp hq => rw [map_mul, mul_smul, hq, hp, map_mul, Module.End.mul_apply]
  | add p q hp hq =>
    rw [map_add, add_smul, hp, hq, ← add_smul, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
      map_add]

/-- Polynomials in related derivations are related. -/
theorem secondFactor_apply {α : R →ₐ[k] R ⊗[k] S} {δ : Ξ → Derivation k S S}
    {θ : Ξ → Derivation k R R} (h : ∀ i r, (δ i).onSecondFactor (α r) = α (θ i r))
    (p : FreeAlgebra k Ξ) (r : R) :
    (secondFactor R δ p : Module.End k (R ⊗[k] S)) (α r) =
      α (((FreeAlgebra.lift k (fun i ↦ (θ i).toOperator) p : differentialOperators k R) :
        Module.End k R) r) := by
  induction p using FreeAlgebra.induction generalizing r with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (map_smul α c r).symm
  | grade1 i =>
    rw [secondFactor, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact h i r
  | mul p q hp hq =>
    rw [map_mul, map_mul]
    exact (congrArg _ (hq r)).trans (hp _)
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) (hp r) (hq r)).trans (map_add α _ _).symm

end

section

variable (k : Type*) (R S : Type*) [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] (N : Type*) [AddCommGroup N] [Module (differentialOperators k (R ⊗[k] S)) N]

/-- The elements that are killed by all polynomials in derivations of the second factor that kill
finitely many functions. -/
def secondFactorFinite : AddSubgroup N where
  carrier := {y | ∃ s : Finset S, ∀ (Ξ : Type v) (δ : Ξ → Derivation k S S) (p : FreeAlgebra k Ξ),
    (∀ a ∈ s, FreeAlgebra.lift k (fun i ↦ (δ i : S →ₗ[k] S)) p a = 0) → secondFactor R δ p • y = 0}
  zero_mem' := ⟨∅, fun _ _ _ _ ↦ smul_zero _⟩
  neg_mem' := fun ⟨s, hs⟩ ↦ ⟨s, fun Ξ δ p hp ↦ by rw [smul_neg, hs Ξ δ p hp, neg_zero]⟩
  add_mem' := fun {y z} ⟨s, hs⟩ ⟨t, ht⟩ ↦ by
    classical
    exact ⟨s ∪ t, fun Ξ δ p hp ↦ by
      rw [smul_add, hs Ξ δ p fun a ha ↦ hp a (Finset.mem_union_left _ ha),
        ht Ξ δ p fun a ha ↦ hp a (Finset.mem_union_right _ ha), add_zero]⟩

variable {k R S N}

/-- Multiples of an element that is constant along the second factor. -/
theorem mulOperator_smul_mem_secondFactorFinite {v : N}
    (hv : ∀ d : Derivation k S S, (d.onSecondFactor (A := R)).toOperator • v = 0) (a : S) :
    (mulOperator ((1 : R) ⊗ₜ[k] a) : differentialOperators k (R ⊗[k] S)) • v ∈
      secondFactorFinite k R S N :=
  ⟨{a}, fun Ξ δ p hp ↦ by
    rw [secondFactor_smul δ hv, hp a (Finset.mem_singleton_self a), TensorProduct.tmul_zero,
      map_zero, zero_smul]⟩

end

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra.Smooth k R] {M : ModuleCat.{u} (differentialOperators k R)}
  {N : ModuleCat.{u} (differentialOperators k (R ⊗[k] S))}

/-- The elements of an inverse image along a projection are killed by the polynomials in
derivations of the second factor that kill finitely many functions. -/
theorem IsInverseImage.secondFactorFinite_eq_top
    (h : IsInverseImage (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S) M N) :
    secondFactorFinite.{v} k R S N = ⊤ := by
  obtain ⟨u, hu, hspan, -⟩ := h.exists_elements
  have hv (x : M) (d : Derivation k S S) :
      (d.onSecondFactor (A := R)).toOperator • u x = 0 := by
    refine (hu _ 0 (fun r ↦ ?_) x).trans ((congrArg u (zero_smul _ x)).trans (map_zero u))
    refine (LinearMap.lTensor_tmul _ _ _ _).trans ?_
    exact (congrArg (r ⊗ₜ[k] ·) d.map_one_eq_zero).trans
      ((TensorProduct.tmul_zero _ _).trans (map_zero _).symm)
  refine top_le_iff.1 fun y _ ↦ ?_
  refine (AddSubgroup.closure_le _).2 ?_ (hspan y)
  rintro _ ⟨t, x, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, zero_smul]
    exact zero_mem _
  | add t t' ht ht' =>
    rw [map_add, add_smul]
    exact add_mem ht ht'
  | tmul r a =>
    have h1 : (mulOperator (r ⊗ₜ[k] a) : differentialOperators k (R ⊗[k] S)) • u x =
        (mulOperator ((1 : R) ⊗ₜ[k] a) : differentialOperators k (R ⊗[k] S)) •
          u ((mulOperator r : differentialOperators k R) • x) := by
      rw [← hu (mulOperator (r ⊗ₜ[k] (1 : S))) (mulOperator r) (fun t ↦ ?_) x, ← mul_smul,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact (map_mul (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S) r t).symm
    exact h1 ▸ mulOperator_smul_mem_secondFactorFinite (hv _) a

/-- **Elements of a module with equivariant inverse images.**  If the inverse images of a module
along a projection and along a map `α` with a left inverse are isomorphic, each element is killed by
the polynomials in the derivations related by `α` to derivations of the second factor that kill
finitely many functions. -/
theorem exists_finset_forall_lift_smul_eq_zero {α : R →ₐ[k] R ⊗[k] S}
    (h₀ : IsInverseImage (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S) M N)
    (h₁ : IsInverseImage α M N) {ρ : R ⊗[k] S →+* R} (hρ : ∀ r, ρ (α r) = r) (x : M) :
    ∃ s : Finset S, ∀ (Ξ : Type v) (δ : Ξ → Derivation k S S) (θ : Ξ → Derivation k R R),
      (∀ i r, (δ i).onSecondFactor (α r) = α (θ i r)) → ∀ p : FreeAlgebra k Ξ,
        (∀ a ∈ s, FreeAlgebra.lift k (fun i ↦ (δ i : S →ₗ[k] S)) p a = 0) →
          FreeAlgebra.lift k (fun i ↦ (θ i).toOperator) p • x = 0 := by
  obtain ⟨w, hw, -, hinj⟩ := h₁.exists_elements
  obtain ⟨s, hs⟩ : w x ∈ secondFactorFinite.{v} k R S N :=
    h₀.secondFactorFinite_eq_top ▸ AddSubgroup.mem_top _
  refine ⟨s, fun Ξ δ θ h p hp ↦ hinj ρ hρ ?_⟩
  rw [← hw _ _ (secondFactor_apply h p) x, hs Ξ δ p hp, map_zero]

end DerivedGeometry.SmoothCrystals
