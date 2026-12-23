/-
Linear algebra of the comparison of the state sums of two cell decompositions.
-/
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Comparing the string-net maps of two cell decompositions

Let `Δ` and `Δ'` be two cell decompositions of a closed surface that differ by an elementary
move.  Each has a state space, a map `π` from it to the string-net space of the surface without
the vertices of the decomposition, and the map `q` from there to the string-net space of the
closed surface; the two string-net spaces without the vertices are compared by a map `τ`, and
the state spaces by the operators `G` and `H` that the state sum assigns to the move and to its
inverse.  This file contains the linear algebra that derives, from identities between these maps
in the string-net spaces without the vertices, the statements on the maps
`ρ = c • q ∘ π` to the string-net space of the closed surface:

* `StringNet.exists_linearEquiv_apply_eq`: if `q' ∘ τ` is surjective with the same kernel as the
  surjective map `q`, then `τ` induces a linear equivalence `T` between the targets of `q` and
  `q'`;
* `StringNet.smul_comp_comp_comp_eq_comp_smul`: if `π' ∘ G = a • τ ∘ π`, and `q ∘ π` is not
  changed by `A`, then `ρ' ∘ G ∘ A = T ∘ ρ`;
* `StringNet.comp_smul_comp_comp_eq_smul`: if `τ ∘ π ∘ H = b • π'`, and `q' ∘ π'` is not changed
  by `A'`, then `T ∘ ρ ∘ H ∘ A' = ρ'`.
-/

namespace StringNet

variable {k : Type*} [CommRing k]
  {S S' Q Q' : Type*} [AddCommGroup S] [Module k S] [AddCommGroup S'] [Module k S']
  [AddCommGroup Q] [Module k Q] [AddCommGroup Q'] [Module k Q']

/-- A linear map `τ` such that `q' ∘ τ` is surjective and has the same kernel as a surjective
linear map `q` induces a linear equivalence between the targets of `q` and of `q'`. -/
theorem exists_linearEquiv_apply_eq (q : S →ₗ[k] Q) (q' : S' →ₗ[k] Q') (τ : S →ₗ[k] S')
    (hq : Function.Surjective q) (hker : LinearMap.ker (q' ∘ₗ τ) = LinearMap.ker q)
    (hsurj : Function.Surjective (q' ∘ₗ τ)) :
    ∃ T : Q ≃ₗ[k] Q', ∀ x, T (q x) = q' (τ x) := by
  refine ⟨(LinearMap.quotKerEquivOfSurjective q hq).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective (q' ∘ₗ τ) hsurj, fun x => ?_⟩
  have h : (LinearMap.quotKerEquivOfSurjective q hq).symm (q x) =
      Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk q hq x).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk (q' ∘ₗ τ) hsurj x

variable {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- **The state sum of a move, in the string-net space of the closed surface.**  If the maps to
the string-net spaces without the vertices satisfy `π' ∘ G = a • τ ∘ π`, the comparison `T` of
the string-net spaces of the closed surface is induced by `τ`, the class in the string-net space
of the closed surface does not change under `A`, and the weights satisfy `c' * a = c`, then
`(c' • q' ∘ π') ∘ G ∘ A = T ∘ (c • q ∘ π)`. -/
theorem smul_comp_comp_comp_eq_comp_smul (q : S →ₗ[k] Q) (q' : S' →ₗ[k] Q') (τ : S →ₗ[k] S')
    (π : W →ₗ[k] S) (π' : W' →ₗ[k] S') (A : W →ₗ[k] W) (G : W →ₗ[k] W') (T : Q ≃ₗ[k] Q')
    (a c c' : k) (hT : ∀ x, T (q x) = q' (τ x)) (hG : π' ∘ₗ G = a • τ ∘ₗ π)
    (hA : q ∘ₗ π ∘ₗ A = q ∘ₗ π) (hc : c' * a = c) :
    (c' • q' ∘ₗ π') ∘ₗ G ∘ₗ A = T.toLinearMap ∘ₗ (c • q ∘ₗ π) := by
  refine LinearMap.ext fun x => ?_
  have h1 : π' (G (A x)) = a • τ (π (A x)) := congrArg (fun f : W →ₗ[k] S' => f (A x)) hG
  have h2 : q (π (A x)) = q (π x) := congrArg (fun f : W →ₗ[k] Q => f x) hA
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul]
  rw [h1, map_smul, ← hT, h2, smul_smul, hc]

/-- **The state sum of the inverse of a move, in the string-net space of the closed surface.**
If the maps to the string-net spaces without the vertices satisfy `τ ∘ π ∘ H = b • π'`, the
comparison `T` of the string-net spaces of the closed surface is induced by `τ`, the class in
the string-net space of the closed surface does not change under `A'`, and the weights satisfy
`c * b = c'`, then `T ∘ (c • q ∘ π) ∘ H ∘ A' = c' • q' ∘ π'`. -/
theorem comp_smul_comp_comp_eq_smul (q : S →ₗ[k] Q) (q' : S' →ₗ[k] Q') (τ : S →ₗ[k] S')
    (π : W →ₗ[k] S) (π' : W' →ₗ[k] S') (A' : W' →ₗ[k] W') (H : W' →ₗ[k] W) (T : Q ≃ₗ[k] Q')
    (b c c' : k) (hT : ∀ x, T (q x) = q' (τ x)) (hH : τ ∘ₗ π ∘ₗ H = b • π')
    (hA' : q' ∘ₗ π' ∘ₗ A' = q' ∘ₗ π') (hc : c * b = c') :
    T.toLinearMap ∘ₗ (c • q ∘ₗ π) ∘ₗ H ∘ₗ A' = c' • q' ∘ₗ π' := by
  refine LinearMap.ext fun x => ?_
  have h1 : τ (π (H (A' x))) = b • π' (A' x) := congrArg (fun f : W' →ₗ[k] S' => f (A' x)) hH
  have h2 : q' (π' (A' x)) = q' (π' x) := congrArg (fun f : W' →ₗ[k] Q' => f x) hA'
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul]
  rw [hT, h1, map_smul, h2, smul_smul, hc]

end StringNet
