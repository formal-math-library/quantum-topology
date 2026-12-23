/-
Direct sums of tensor products over pairs of indices.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sums over a graph

A sum over pairs of indices of tensor products `R (i, j) ⊗ V (i, j)` is a sum over single indices
if `R (i, j)` is a line for one `j = σ i` and zero for the others.

## Main definitions

* `TensorCat.BakalovKirillov.graphSum`: the sum over single indices in the sum over pairs.

## Main results

* `TensorCat.BakalovKirillov.bijective_toModule_graph_iff`: the reduction to single indices.
* `TensorCat.BakalovKirillov.ofBijective_symm_apply`: the components of the image of a vector.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.BakalovKirillov

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {V V' : ι → Type*} {W W' : Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (V' i)]
  [∀ i, Module k (V' i)] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- The components of a vector in a sum of images are carried along summand by summand. -/
theorem ofBijective_symm_apply {f : ∀ i, V i →ₗ[k] W} {f' : ∀ i, V' i →ₗ[k] W'}
    (hf : Function.Bijective (DirectSum.toModule k ι W f))
    (hf' : Function.Bijective (DirectSum.toModule k ι W' f')) (A : ∀ i, V i →ₗ[k] V' i)
    (B : W →ₗ[k] W') (h : ∀ i x, B (f i x) = f' i (A i x)) (w : W) (i : ι) :
    (LinearEquiv.ofBijective _ hf').symm (B w) i =
      A i ((LinearEquiv.ofBijective _ hf).symm w i) := by
  obtain ⟨y, rfl⟩ := (LinearEquiv.ofBijective _ hf).surjective w
  have key : B (LinearEquiv.ofBijective _ hf y) =
      LinearEquiv.ofBijective _ hf' (DirectSum.lmap A y) := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j x => simp [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, h]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  rw [key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- A factor of a tensor product that is zero is zero if the other factor is not. -/
theorem eq_zero_of_tmul_eq_zero {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {r : V} (hr : r ≠ 0) {w : W} (h : r ⊗ₜ[k] w = 0) : w = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ r ≠ 0 := by
    by_contra! hc
    exact hr ((Module.forall_dual_apply_eq_zero_iff k r).1 hc)
  have e := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ φ.rTensor W) h
  simpa [hφ] using e

section Graph

variable {ι : Type*} {σ : ι → ι} {R V : ι × ι → Type*} {U : ι → Type*} {W : Type*}
  [∀ p, AddCommGroup (R p)] [∀ p, Module k (R p)] [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [AddCommGroup W] [Module k W]
  (e : ∀ i, U i ≃ₗ[k] V (i, σ i)) (r : ∀ i, R (i, σ i))

open Classical in
/-- A sum over single indices as a part of the sum over pairs of indices. -/
def graphSum : (⨁ i, U i) →ₗ[k] ⨁ p, R p ⊗[k] V p :=
  DirectSum.toModule k ι _ fun i => DirectSum.lof k _ (fun p => R p ⊗[k] V p) (i, σ i) ∘ₗ
    TensorProduct.mk k _ _ (r i) ∘ₗ (e i).toLinearMap

variable (h0 : ∀ p, p.2 ≠ σ p.1 → ∀ s : R p, s = 0)
  (h1 : ∀ i (s : R (i, σ i)), ∃ c : k, s = c • r i) (hr : ∀ i, r i ≠ 0)

include h0 h1 hr

/-- It is the whole sum if the multiplicities `R (i, j)` are the multiples of one vector for
`j = σ i` and zero otherwise. -/
theorem bijective_graphSum : Function.Bijective (graphSum e r) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    refine fun y hy => DFinsupp.ext fun i => ?_
    have hc : DirectSum.component k _ (fun p => R p ⊗[k] V p) (i, σ i) ∘ₗ graphSum e r =
        TensorProduct.mk k _ _ (r i) ∘ₗ (e i).toLinearMap ∘ₗ DirectSum.component k _ U i :=
      DirectSum.linearMap_ext _ fun j => LinearMap.ext fun x => by
        by_cases h : i = j
        · subst h
          simp [graphSum]
        · simp [graphSum, DirectSum.component.of, Ne.symm h]
    have := LinearMap.congr_fun hc y
    simp only [LinearMap.comp_apply, hy, map_zero] at this
    exact (e i).map_eq_zero_iff.1 (eq_zero_of_tmul_eq_zero (hr i) this.symm)
  · intro w
    induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨y, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hz
      exact ⟨y + z, map_add _ _ _⟩
    | of p t =>
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add y z hy hz =>
        obtain ⟨y', hy'⟩ := hy
        obtain ⟨z', hz'⟩ := hz
        exact ⟨y' + z', by rw [map_add, map_add, hy', hz']⟩
      | tmul s x =>
        obtain ⟨i, j⟩ := p
        by_cases h : j = σ i
        · subst h
          obtain ⟨c, rfl⟩ := h1 i s
          exact ⟨DirectSum.lof k ι U i (c • (e i).symm x),
            by simp [graphSum, TensorProduct.smul_tmul, ← DirectSum.lof_eq_of k]⟩
        · exact ⟨0, by simp [h0 (i, j) h s]⟩

open Classical in
/-- Then maps out of the sum over pairs are isomorphisms if and only if they are so on the sum over
single indices. -/
theorem bijective_toModule_graph_iff (g : ∀ p, R p →ₗ[k] V p →ₗ[k] W) :
    Function.Bijective (DirectSum.toModule k ι W fun i =>
      g (i, σ i) (r i) ∘ₗ (e i).toLinearMap) ↔
    Function.Bijective (DirectSum.toModule k (ι × ι) W fun p => TensorProduct.lift (g p)) := by
  have h : DirectSum.toModule k _ _ (fun p => TensorProduct.lift (g p)) ∘ₗ graphSum e r =
      DirectSum.toModule k ι W fun i => g (i, σ i) (r i) ∘ₗ (e i).toLinearMap :=
    DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => by simp [graphSum]
  rw [← h, LinearMap.coe_comp, Function.Bijective.of_comp_iff _ (bijective_graphSum e r h0 h1 hr)]

end Graph

end TensorCat.BakalovKirillov
