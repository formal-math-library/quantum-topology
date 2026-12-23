/-
Tensoring with an infinite-dimensional vector space does not preserve infinite products.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Tensor products and infinite products of vector spaces

The functor `- ⊗ W` on vector spaces preserves all colimits. For an infinite-dimensional `W` it
does not preserve infinite products: the comparison map from `(∏ k) ⊗ W` to `∏ (k ⊗ W)` is not
surjective.

* `PrTensorLemmas.exists_finset_support_rTensor_proj`: every element of
  `(ι → k) ⊗ (ℕ →₀ k)` has all its components supported in one finite set.
* `PrTensorLemmas.not_preservesLimitsOfSize_tensorRight_finsupp`: tensoring with the space of
  finitely supported sequences does not preserve limits.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe u

variable (k : Type u) [Field k]

/-- In the tensor product of a space of functions with the space of finitely supported
sequences, every element has bounded support: one finite set of indices contains the supports
of all its components. -/
theorem exists_finset_support_rTensor_proj {ι : Type u} (t : (ι → k) ⊗[k] (ℕ →₀ k)) :
    ∃ S : Finset ℕ, ∀ i : ι,
      (TensorProduct.lid k (ℕ →₀ k)
        ((LinearMap.proj i : (ι → k) →ₗ[k] k).rTensor (ℕ →₀ k) t)).support ⊆ S := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun i => by simp⟩
  | tmul f w =>
    refine ⟨w.support, fun i => ?_⟩
    simp only [LinearMap.rTensor_tmul, LinearMap.proj_apply, TensorProduct.lid_tmul]
    exact Finsupp.support_smul
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun i => ?_⟩
    rw [map_add, map_add]
    exact Finsupp.support_add.trans (Finset.union_subset_union (hS i) (hT i))

/-- Tensoring with the space of finitely supported sequences does not preserve limits: it
does not preserve the product of countably many copies of the ground field, since the family
of the basis vectors is not the family of components of an element of the tensor product. -/
theorem not_preservesLimitsOfSize_tensorRight_finsupp :
    ¬ PreservesLimitsOfSize.{u, u}
      (tensorRight (ModuleCat.of k (ℕ →₀ k)) : ModuleCat.{u} k ⥤ ModuleCat.{u} k) := by
  classical
  intro hF
  let W : ModuleCat.{u} k := ModuleCat.of k (ℕ →₀ k)
  let Z : ULift.{u} ℕ → ModuleCat.{u} k := fun _ => ModuleCat.of k k
  have hlim := isLimitOfPreserves (tensorRight W) (ModuleCat.productConeIsLimit Z)
  let s : Cone (Discrete.functor Z ⋙ tensorRight W) :=
    { pt := ModuleCat.of k k
      π := Discrete.natTrans fun j =>
        ModuleCat.ofHom ((TensorProduct.mk k k (ℕ →₀ k)).flip (Finsupp.single j.as.down 1)) }
  let t : (ULift.{u} ℕ → k) ⊗[k] (ℕ →₀ k) := (hlim.lift s).hom (1 : k)
  obtain ⟨S, hS⟩ := exists_finset_support_rTensor_proj k t
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset S
  have hfac := hlim.fac s ⟨ULift.up n⟩
  have h1 := congrArg (fun f => f.hom (1 : k)) hfac
  have h2 : (LinearMap.proj (ULift.up n) : (ULift.{u} ℕ → k) →ₗ[k] k).rTensor (ℕ →₀ k) t =
      (1 : k) ⊗ₜ[k] Finsupp.single n (1 : k) := h1
  have h3 := hS (ULift.up n)
  rw [h2, TensorProduct.lid_tmul, one_smul, Finsupp.support_single _ one_ne_zero] at h3
  exact hn (h3 (Finset.mem_singleton_self n))

end PrTensorLemmas
