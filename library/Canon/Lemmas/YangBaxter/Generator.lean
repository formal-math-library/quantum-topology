/-
The Yang–Baxter equation for an operator on the tensor square of a module with a generator.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The Yang–Baxter equation from a generating vector

Let `B` be an operator on `V ⊗ V`.  On `V ⊗ (V ⊗ V)` write `B₂₃ = id ⊗ B` and let `B₁₂` be
`B ⊗ id` carried along the associator.  The Yang–Baxter equation is
`B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃`.

Suppose that `V` is generated from a vector `η` by operators `Φ i`, and that `B` commutes with the
operators `Φ i ⊗ κ i + id ⊗ Φ i` and `κ i ⊗ κ i`: this is how the lowering generators of a quantum
group act on a tensor product, with `κ i` the action of a group-like element.

## Main results

* `YangBaxter.yangBaxter_of_commute`: the equation holds if it does on the vectors `η ⊗ t`.
* `YangBaxter.yangBaxter_of_generator`: it holds if `B (η ⊗ y) = T y ⊗ η` and `B` commutes with
  `T ⊗ T`.
-/

open scoped TensorProduct

namespace YangBaxter

open TensorProduct

variable {ι k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {B : Module.End k (V ⊗[k] V)}
  {Φ κ : ι → Module.End k V} {η : V}

/-- `B₁₂` on tensors. -/
theorem conj_rTensor_assoc (B : Module.End k (V ⊗[k] V)) (t : V ⊗[k] V) (z : V) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) (TensorProduct.assoc k V V V (t ⊗ₜ[k] z)) =
      TensorProduct.assoc k V V V (B t ⊗ₜ[k] z) := by
  simp [LinearEquiv.conj_apply]

/-- Let `V` be generated from `η` by operators `Φ i`, with `κ i` surjective, and let `B` commute
with `Φ i ⊗ κ i + id ⊗ Φ i` and `κ i ⊗ κ i`.  **The Yang–Baxter equation holds if it does on the
vectors `η ⊗ t`**: both sides commute with the operators
`Φ i ⊗ (κ i ⊗ κ i) + id ⊗ (Φ i ⊗ κ i + id ⊗ Φ i)`. -/
theorem yangBaxter_of_commute
    (hη : ∀ S : Submodule k V, η ∈ S → (∀ i, ∀ y ∈ S, Φ i y ∈ S) → S = ⊤)
    (hκ : ∀ i, Function.Surjective (κ i))
    (hΦ : ∀ i t, B (map (Φ i) (κ i) t + (Φ i).lTensor V t) =
      map (Φ i) (κ i) (B t) + (Φ i).lTensor V (B t))
    (hB : ∀ i t, B (map (κ i) (κ i) t) = map (κ i) (κ i) (B t))
    (h0 : ∀ t : V ⊗[k] V,
      (TensorProduct.assoc k V V V).conj (B.rTensor V) (B.lTensor V
        ((TensorProduct.assoc k V V V).conj (B.rTensor V) (η ⊗ₜ[k] t))) =
      B.lTensor V ((TensorProduct.assoc k V V V).conj (B.rTensor V)
        (B.lTensor V (η ⊗ₜ[k] t)))) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V *
        (TensorProduct.assoc k V V V).conj (B.rTensor V) =
      B.lTensor V * (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V := by
  set B₁ := (TensorProduct.assoc k V V V).conj (B.rTensor V)
  set B₂ := B.lTensor V
  let Δ : ι → Module.End k (V ⊗[k] V) := fun i => map (Φ i) (κ i) + (Φ i).lTensor V
  let Ψ : ι → Module.End k (V ⊗[k] (V ⊗[k] V)) := fun i =>
    map (Φ i) (map (κ i) (κ i)) + (Δ i).lTensor V
  have hΨ : ∀ i y t, Ψ i (y ⊗ₜ[k] t) = Φ i y ⊗ₜ[k] map (κ i) (κ i) t + y ⊗ₜ[k] Δ i t :=
    fun _ _ _ => rfl
  have h₂ : ∀ i t, B₂ (Ψ i t) = Ψ i (B₂ t) := fun i t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul y t =>
      exact (map_add B₂ _ _).trans (congrArg₂ (fun a b => Φ i y ⊗ₜ[k] a + y ⊗ₜ[k] b) (hB i t)
        (hΦ i t))
  have hassoc : ∀ i (t : V ⊗[k] V) z, Ψ i (TensorProduct.assoc k V V V (t ⊗ₜ[k] z)) =
      TensorProduct.assoc k V V V (Δ i t ⊗ₜ[k] κ i z + t ⊗ₜ[k] Φ i z) := fun i t z => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw =>
      simp only [add_tmul, map_add, hu, hw]
      abel
    | tmul x y =>
      simp only [hΨ, Δ, LinearMap.add_apply, map_tmul, LinearMap.lTensor_tmul, assoc_tmul,
        map_add, add_tmul, tmul_add, add_assoc]
  have h₁ : ∀ i t, B₁ (Ψ i t) = Ψ i (B₁ t) := fun i t => by
    obtain ⟨t, rfl⟩ := (TensorProduct.assoc k V V V).surjective t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul t z =>
      rw [hassoc, map_add, map_add, conj_rTensor_assoc, conj_rTensor_assoc, conj_rTensor_assoc,
        hassoc, map_add]
      exact congrArg (fun a => TensorProduct.assoc k V V V (a ⊗ₜ[k] κ i z) + _) (hΦ i t)
  have hS : LinearMap.eqLocus
      (TensorProduct.curry (B₁ * B₂ * B₁)) (TensorProduct.curry (B₂ * B₁ * B₂)) = ⊤ := by
    refine hη _ (LinearMap.ext h0) fun i y hy => LinearMap.ext fun t => ?_
    have hy' : ∀ t, B₁ (B₂ (B₁ (y ⊗ₜ[k] t))) = B₂ (B₁ (B₂ (y ⊗ₜ[k] t))) := LinearMap.congr_fun hy
    obtain ⟨t, rfl⟩ := TensorProduct.map_surjective (hκ i) (hκ i) t
    show B₁ (B₂ (B₁ (Φ i y ⊗ₜ[k] _))) = B₂ (B₁ (B₂ (Φ i y ⊗ₜ[k] _)))
    rw [eq_sub_of_add_eq (hΨ i y t).symm]
    simp only [map_sub, h₁, h₂, hy']
  exact TensorProduct.ext (LinearMap.eqLocus_eq_top.1 hS)

/-- **The Yang–Baxter equation from a generating vector.**  Let `V` be generated from `η` by
operators `Φ i`, with `κ i` surjective, and let `B` commute with `Φ i ⊗ κ i + id ⊗ Φ i` and
`κ i ⊗ κ i`.  If `B (η ⊗ y) = T y ⊗ η` for an operator `T` such that `B` commutes with `T ⊗ T`, then
`B` satisfies the Yang–Baxter equation. -/
theorem yangBaxter_of_generator {T : Module.End k V}
    (hη : ∀ S : Submodule k V, η ∈ S → (∀ i, ∀ y ∈ S, Φ i y ∈ S) → S = ⊤)
    (hκ : ∀ i, Function.Surjective (κ i))
    (hΦ : ∀ i t, B (map (Φ i) (κ i) t + (Φ i).lTensor V t) =
      map (Φ i) (κ i) (B t) + (Φ i).lTensor V (B t))
    (hB : ∀ i t, B (map (κ i) (κ i) t) = map (κ i) (κ i) (B t))
    (hT : ∀ y, B (η ⊗ₜ[k] y) = T y ⊗ₜ[k] η) (hTB : ∀ t, B (map T T t) = map T T (B t)) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V *
        (TensorProduct.assoc k V V V).conj (B.rTensor V) =
      B.lTensor V * (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V := by
  have h : ∀ t : V ⊗[k] V, B.lTensor V
      ((TensorProduct.assoc k V V V).conj (B.rTensor V) (η ⊗ₜ[k] t)) =
        TensorProduct.assoc k V V V (map T T t ⊗ₜ[k] η) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [tmul_add, add_tmul, map_add, hu, hw]
    | tmul y z =>
      rw [← assoc_tmul, conj_rTensor_assoc, hT, assoc_tmul, LinearMap.lTensor_tmul, hT, map_tmul,
        assoc_tmul]
  refine yangBaxter_of_commute hη hκ hΦ hB fun t => ?_
  rw [h, conj_rTensor_assoc, LinearMap.lTensor_tmul, h, hTB]

end YangBaxter
