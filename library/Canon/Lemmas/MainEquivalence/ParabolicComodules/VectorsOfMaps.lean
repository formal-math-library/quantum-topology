import Canon.Lemmas.MainEquivalence.ParabolicComodules.FunctionMaps

/-!
# Maps from a dual representation to the functions on a quotient

Let `π` be a map of affine groups from `P` to `G`, and let `D` be the dual of a representation `V`
of `G`.  The maps from `D` to the functions on `G / P` are the vectors of `V` that `P` fixes.

## Main results

* `MainEquivalence.exists_fixedVector`: the vector of a map.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {π : B →ₐc[k] A}

/-- Maps from the dual of `V` to the functions on a quotient are given by fixed vectors. -/
theorem exists_fixedVector {V D : FDComod.{u, u} k B} {e : D.carrier ≃ₗ[k] Module.Dual k V}
    (he : ∀ (ψ : B →ₗ[k] k) x m, e (act ψ D x) m = e x (act (ψ ∘ₗ antipode k) V m))
    (φ : D.toComod ⟶ functionComodule (invariantCoaction π)) :
    ∃ v : V, (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1 ∧
      ∀ x, (Comod.Hom.toLinearMap φ x : rightInvariants π).val = coeffMap V (e x) v := by
  obtain ⟨ε, hε, hφ⟩ := exists_form_eq φ
  obtain ⟨v, hv⟩ := (Module.evalEquiv k V).surjective (ε ∘ₗ e.symm.toLinearMap)
  have hv' (x : D) : e x v = ε x := by
    simpa using LinearMap.congr_fun hv (e x)
  have hc (x : D) : coeffMap V (e x) v = antipode k (coeffMap D ε x) := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ => ?_)
    have h : (χ ∘ₗ antipode k) ∘ₗ antipode k = χ :=
      LinearMap.ext fun b => congrArg χ (Hopf.antipode_antipode_of_comm b)
    rw [map_sub, sub_eq_zero, ← apply_act, ← LinearMap.comp_apply χ, ← apply_act, ← hv', he, h]
  refine ⟨v, sub_eq_zero.1 (eq_zero_of_forall_rid_lTensor_eq_zero _ fun χ => ?_), fun x =>
    (hφ x).trans (hc x).symm⟩
  refine (TensorProduct.rid k V).injective ((Module.forall_dual_apply_eq_zero_iff k _).1 ?_)
  refine e.surjective.forall.2 fun x => ?_
  have h : π (coeffMap V (e x) v) = e x v • 1 := by
    rw [hc, Hopf.bialgHom_antipode, hε, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, hv']
  rw [map_sub, ← LinearMap.lTensor_comp_apply, map_sub, ← act_apply, map_sub, apply_act]
  simp [h, mul_comm]

end MainEquivalence
