import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tensor products read as linear maps

A tensor product over two families of factors, of which the first consists of duals, is a space of
linear maps between the products of the two families, and a family of linear maps between
summands gives maps between direct sums.

## Main definitions

* `PiTensorProduct.splitHom`: factors split in two families and read as linear maps.
* `DirectSum.entryHom`: the map between direct sums with one given entry.
-/

namespace PiTensorProduct

open Function Module
open scoped TensorProduct

variable {k : Type*} [Field k] {ι₁ ι₂ ι : Type*} [Finite ι₁] (e : ι₁ ⊕ ι₂ ≃ ι) {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {W : ι₁ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {U : ι₂ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  (A : ∀ f, V (e (.inl f)) →ₗ[k] Dual k (W f)) (B : ∀ f, V (e (.inr f)) →ₗ[k] U f)

/-- Factors split in two families and read as linear maps: those of the first family become
functionals by `A`, those of the second values by `B`. -/
noncomputable def splitHom : (⨂[k] i, V i) →ₗ[k] (⨂[k] f, W f) →ₗ[k] ⨂[k] f, U f :=
  dualTensorHom k (⨂[k] f, W f) (⨂[k] f, U f) ∘ₗ
    TensorProduct.map (dualDistrib ∘ₗ map A) (map B) ∘ₗ
      (tmulEquivDep k fun x => V (e x)).symm.toLinearMap ∘ₗ
      (reindex k V e.symm).toLinearMap

/-- On a product the first family is paired and the second is kept. -/
theorem splitHom_tprod [Fintype ι₁] (u : ∀ i, V i) (x : ∀ f, W f) :
    splitHom e A B (tprod k u) (tprod k x) =
      (∏ f, A f (u (e (.inl f))) (x f)) • tprod k fun f => B f (u (e (.inr f))) := by
  change dualTensorHom k (⨂[k] f, W f) (⨂[k] f, U f) (TensorProduct.map (dualDistrib ∘ₗ map A)
    (map B) ((tmulEquivDep k fun x => V (e x)).symm (reindex k V e.symm (tprod k u)))) (tprod k x)
      = _
  rw [reindex_tprod, tmulEquivDep_symm_apply, TensorProduct.map_tmul, dualTensorHom_apply,
    LinearMap.comp_apply, map_tprod, dualDistrib_apply, map_tprod]
  rfl

/-- With bijective factors the reading as linear maps is bijective. -/
theorem bijective_splitHom [∀ f, FiniteDimensional k (W f)] (hA : ∀ f, Bijective (A f))
    (hB : ∀ f, Bijective (B f)) : Bijective (splitHom e A B) := by
  have h := (TensorProduct.congr
    ((PiTensorProduct.congr fun f => LinearEquiv.ofBijective (A f) (hA f)).trans
      (dualDistribEquiv (R := k)))
    (PiTensorProduct.congr fun f => LinearEquiv.ofBijective (B f) (hB f))).bijective
  exact (dualTensorHom_bijective ..).comp
    (h.comp ((reindex k V e.symm).trans (tmulEquivDep k fun x => V (e x)).symm).bijective)

end PiTensorProduct

namespace DirectSum

variable (k : Type*) [CommSemiring k] {ι κ : Type*} [DecidableEq κ] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] (N : κ → Type*) [∀ j, AddCommMonoid (N j)]
  [∀ j, Module k (N j)]

/-- The map between direct sums whose only entry is the given map from the summand `i` to the
summand `j`. -/
noncomputable def entryHom (i : ι) (j : κ) :
    (M i →ₗ[k] N j) →ₗ[k] (DirectSum ι M →ₗ[k] DirectSum κ N) :=
  LinearMap.llcomp k _ _ _ (lof k κ N j) ∘ₗ LinearMap.lcomp k _ (component k ι M i)

end DirectSum
