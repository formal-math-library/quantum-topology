import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of faithful representations

Over a field, `End V ⊗ End W → End (V ⊗ W)` is injective, in any dimension
(`PComplex.homTensorHomMap_injective`). Hence an algebra map `A ⊗ B → C` is injective when `A`,
`B` act faithfully on `V`, `W` and `C` acts on `V ⊗ W` compatibly
(`PComplex.algHom_tensor_injective`). This applies to `NH n ⊗ NH m → NH (n + m)`.
-/

open Module TensorProduct

namespace PComplex

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Over a field, `Hom (V, V') ⊗ Hom (W, W') → Hom (V ⊗ W, V' ⊗ W')` is injective. -/
theorem homTensorHomMap_injective {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] :
    Function.Injective (homTensorHomMap (RingHom.id k) V W V' W') := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let B := Basis.ofVectorSpace k (W →ₗ[k] W')
  obtain ⟨c, rfl⟩ : ∃ c : _ →₀ (V →ₗ[k] V'), c.sum (fun i f => f ⊗ₜ[k] B i) = t := by
    obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right B t
    exact ⟨c, hc⟩
  suffices c = 0 by simp [this]
  refine Finsupp.ext fun i => LinearMap.ext fun v => ?_
  rw [Finsupp.zero_apply, LinearMap.zero_apply, ← forall_dual_apply_eq_zero_iff (R := k)]
  intro φ
  have h0 : ∑ l ∈ c.support, φ (c l v) • B l = 0 := LinearMap.ext fun w => by
    have h := congrArg (TensorProduct.lid k W')
      (congrArg (TensorProduct.map φ LinearMap.id) (LinearMap.congr_fun ht (v ⊗ₜ[k] w)))
    simpa [Finsupp.sum, map_sum] using h
  by_cases hi : i ∈ c.support
  · exact linearIndependent_iff'.mp B.linearIndependent c.support _ h0 i hi
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- An algebra map out of a tensor product is injective if it is compatible with faithful
representations on `V`, `W` and on `V ⊗ W`. -/
theorem algHom_tensor_injective {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] (α : A →ₐ[k] Module.End k V) (β : B →ₐ[k] Module.End k W)
    (γ : C →ₐ[k] Module.End k (V ⊗[k] W)) (hα : Function.Injective α)
    (hβ : Function.Injective β) (ι : A ⊗[k] B →ₐ[k] C)
    (hι : ∀ a b, γ (ι (a ⊗ₜ b)) = TensorProduct.map (α a) (β b)) : Function.Injective ι := by
  have h : γ.toLinearMap ∘ₗ ι.toLinearMap =
      homTensorHomMap (RingHom.id k) V W V W ∘ₗ
        TensorProduct.map α.toLinearMap β.toLinearMap :=
    TensorProduct.ext' fun a b => by simpa using hι a b
  refine Function.Injective.of_comp (f := γ) ?_
  change Function.Injective (γ.toLinearMap ∘ₗ ι.toLinearMap)
  rw [h]
  exact (homTensorHomMap_injective (k := k)).comp
    (TensorProduct.map_injective_of_flat_flat _ _ hα hβ)

end PComplex
