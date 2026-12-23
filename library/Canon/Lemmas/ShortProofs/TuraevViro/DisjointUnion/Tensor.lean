/-
Tensor products over a finite type split in two parts.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor products over a type that is split in two parts

Two maps `g₁ : F₁ → F` and `g₂ : F₂ → F` that are injective with complementary ranges split a
tensor product over `F` into a tensor product over `F₁` and one over `F₂`.  This file records
the splitting together with linear maps on the factors, which is what the state space of a
disjoint union of surfaces needs.

## Main definitions

* `ShortProofs.TuraevViro.tensorUnion`: the map from the two tensor products to the one over `F`.

## Main results

* `ShortProofs.TuraevViro.tensorUnion_tprod`: its value on pure tensors.
* `ShortProofs.TuraevViro.map_tensorUnion`: it is natural in maps of the factors.
* `ShortProofs.TuraevViro.bijective_tensorUnion`: it is bijective when the maps of the factors
  are.
-/

open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViro

variable {k : Type*} [CommSemiring k] {F₁ F₂ F : Type*} {g₁ : F₁ → F} {g₂ : F₂ → F}
  (hg : Function.Bijective (Sum.elim g₁ g₂))
  {A₁ : F₁ → Type*} [∀ z, AddCommMonoid (A₁ z)] [∀ z, Module k (A₁ z)]
  {A₂ : F₂ → Type*} [∀ z, AddCommMonoid (A₂ z)] [∀ z, Module k (A₂ z)]
  {N : F → Type*} [∀ f, AddCommMonoid (N f)] [∀ f, Module k (N f)]
  (T₁ : ∀ z, A₁ z →ₗ[k] N (g₁ z)) (T₂ : ∀ z, A₂ z →ₗ[k] N (g₂ z))

/-- The vectors on the two parts, mapped factor by factor, as a vector on the union. -/
def tensorUnion : (⨂[k] z, A₁ z) ⊗[k] (⨂[k] z, A₂ z) →ₗ[k] ⨂[k] f, N f :=
  (PiTensorProduct.reindex k N (Equiv.ofBijective _ hg).symm).symm.toLinearMap ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun z : F₁ ⊕ F₂ => N (Sum.elim g₁ g₂ z)).toLinearMap ∘ₗ
      TensorProduct.map (PiTensorProduct.map T₁) (PiTensorProduct.map T₂)

/-- Two pure tensors on the parts give the pure tensor whose factors are theirs. -/
theorem tensorUnion_tprod (x₁ : ∀ z, A₁ z) (x₂ : ∀ z, A₂ z) (x : ∀ f, N f)
    (h₁ : ∀ z, x (g₁ z) = T₁ z (x₁ z)) (h₂ : ∀ z, x (g₂ z) = T₂ z (x₂ z)) :
    tensorUnion hg T₁ T₂ (PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) =
      PiTensorProduct.tprod k x := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (congrArg (PiTensorProduct.tmulEquivDep k fun z : F₁ ⊕ F₂ => N (Sum.elim g₁ g₂ z))
    ((TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·)
      (PiTensorProduct.map_tprod _ _) (PiTensorProduct.map_tprod _ _)))).trans ?_
  refine ((PiTensorProduct.tmulEquivDep_apply _ _ _ _).trans (congrArg _ (funext fun z => ?_))
    ).trans (PiTensorProduct.reindex_tprod (R := k) (Equiv.ofBijective _ hg).symm x).symm
  rcases z with z | z
  exacts [(h₁ z).symm, (h₂ z).symm]

/-- Linear maps on the product of the two tensor products agree when they do on pure tensors. -/
theorem tprod_hom_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {φ ψ : (⨂[k] z, A₁ z) ⊗[k] (⨂[k] z, A₂ z) →ₗ[k] M}
    (h : ∀ x₁ x₂, φ (PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂) =
      ψ (PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂)) : φ = ψ :=
  TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun x₁ =>
    PiTensorProduct.ext (MultilinearMap.ext fun x₂ => h x₁ x₂)))

include hg in
omit [∀ f, AddCommMonoid (N f)] in
/-- Two families on the parts with values in the factors of the union are one family. -/
theorem exists_eq_of_bijective_elim (x₁ : ∀ z, N (g₁ z)) (x₂ : ∀ z, N (g₂ z)) :
    ∃ x : ∀ f, N f, (∀ z, x (g₁ z) = x₁ z) ∧ ∀ z, x (g₂ z) = x₂ z :=
  ⟨Equiv.piCongrLeft N (Equiv.ofBijective _ hg) fun z => Sum.rec x₁ x₂ z,
    fun z => Equiv.piCongrLeft_apply_apply N (Equiv.ofBijective _ hg) _ (Sum.inl z),
    fun z => Equiv.piCongrLeft_apply_apply N (Equiv.ofBijective _ hg) _ (Sum.inr z)⟩

/-- Maps of the factors commute with the union when they do so on every part. -/
theorem map_tensorUnion {B₁ : F₁ → Type*} [∀ z, AddCommMonoid (B₁ z)] [∀ z, Module k (B₁ z)]
    {B₂ : F₂ → Type*} [∀ z, AddCommMonoid (B₂ z)] [∀ z, Module k (B₂ z)]
    {N' : F → Type*} [∀ f, AddCommMonoid (N' f)] [∀ f, Module k (N' f)]
    (T₁' : ∀ z, B₁ z →ₗ[k] N' (g₁ z)) (T₂' : ∀ z, B₂ z →ₗ[k] N' (g₂ z))
    (u : ∀ f, N f →ₗ[k] N' f) (u₁ : ∀ z, A₁ z →ₗ[k] B₁ z) (u₂ : ∀ z, A₂ z →ₗ[k] B₂ z)
    (h₁ : ∀ z x, u (g₁ z) (T₁ z x) = T₁' z (u₁ z x))
    (h₂ : ∀ z x, u (g₂ z) (T₂ z x) = T₂' z (u₂ z x))
    (y₁ : ⨂[k] z, A₁ z) (y₂ : ⨂[k] z, A₂ z) :
    PiTensorProduct.map u (tensorUnion hg T₁ T₂ (y₁ ⊗ₜ y₂)) =
      tensorUnion hg T₁' T₂' (PiTensorProduct.map u₁ y₁ ⊗ₜ PiTensorProduct.map u₂ y₂) := by
  induction y₁ using PiTensorProduct.induction_on with
  | smul_tprod s x₁ =>
    induction y₂ using PiTensorProduct.induction_on with
    | smul_tprod s' x₂ =>
      obtain ⟨x, hx₁, hx₂⟩ := exists_eq_of_bijective_elim hg (N := N) (fun z => T₁ z (x₁ z))
        fun z => T₂ z (x₂ z)
      simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
        tensorUnion_tprod hg T₁ T₂ x₁ x₂ x hx₁ hx₂, PiTensorProduct.map_tprod]
      congr 2
      refine (tensorUnion_tprod hg T₁' T₂' _ _ _ (fun z => ?_) fun z => ?_).symm
      exacts [(congrArg _ (hx₁ z)).trans (h₁ z _), (congrArg _ (hx₂ z)).trans (h₂ z _)]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']

/-- The union is bijective when the maps of the factors are. -/
theorem bijective_tensorUnion (h₁ : ∀ z, Function.Bijective (T₁ z))
    (h₂ : ∀ z, Function.Bijective (T₂ z)) : Function.Bijective (tensorUnion hg T₁ T₂) :=
  ((TensorProduct.congr (PiTensorProduct.congr fun z => LinearEquiv.ofBijective (T₁ z) (h₁ z))
      (PiTensorProduct.congr fun z => LinearEquiv.ofBijective (T₂ z) (h₂ z))).trans
    ((PiTensorProduct.tmulEquivDep k fun z : F₁ ⊕ F₂ => N (Sum.elim g₁ g₂ z)).trans
      (PiTensorProduct.reindex k N (Equiv.ofBijective _ hg).symm).symm)).bijective

end ShortProofs.TuraevViro
