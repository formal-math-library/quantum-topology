import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual
import Canon.MainEquivalence.AffineQuotient
import Canon.MainEquivalence.RightInvariants

/-!
# Functions on a quotient from a fixed vector

Let `v` be a vector of a representation `V` of an affine group `G` that a subgroup `P` fixes.  The
linear forms `ξ` on `V` give functions `g ↦ ξ (g v)` on `G / P`.

## Main results

* `MainEquivalence.exists_hom_functionComodule`: the dual of `V` maps to the functions on `G / P`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {π : B →ₐc[k] A}

/-- The matrix coefficients of a vector that a subgroup fixes do not change under right translations
by the subgroup. -/
theorem coeffMap_mem_rightInvariants {V : FDComod.{u, u} k B} {v : V}
    (hv : (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1) (ξ : V →ₗ[k] k) :
    coeffMap V ξ v ∈ rightInvariants π := by
  rw [mem_rightInvariants, comul_coeffMap, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hv, LinearMap.rTensor_tmul]

/-- Linear forms on the values of the representation on the functions of a quotient. -/
theorem lid_rTensor_flipCoaction {R : Type u} [CommRing R] [Algebra k R] (φ : B →ₗ[k] k)
    (y : B ⊗[k] R) : TensorProduct.rid k R (φ.lTensor R (flipCoaction y)) =
      TensorProduct.lid k R ((φ ∘ₗ antipode k).rTensor R y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b r => rfl

/-- A vector that a subgroup fixes gives functions on the quotient. -/
theorem exists_hom_functionComodule {V : FDComod.{u, u} k B} {v : V} (hv₀ : v ≠ 0)
    (hv : (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1) :
    ∃ (D : FDComod.{u, u} k B) (_ : ExactPairing V D)
      (ψ : D.toComod ⟶ functionComodule (invariantCoaction π)), ψ ≠ 0 := by
  obtain ⟨D, p, e, he⟩ := exists_exactPairing_dual V
  let L : D →ₗ[k] B :=
    { toFun := fun x => coeffMap V (e x) v
      map_add' := fun x y => by
        simp [coeffMap_apply, LinearMap.rTensor_add]
      map_smul' := fun r x => by
        simp [coeffMap_apply, LinearMap.rTensor_smul] }
  let L' : D →ₗ[k] rightInvariants π := L.codRestrict (Subalgebra.toSubmodule (rightInvariants π))
    fun x => coeffMap_mem_rightInvariants hv (e x)
  have h₁ (y : B ⊗[k] rightInvariants π) (ψ : B →ₗ[k] k) :
      (TensorProduct.lid k (rightInvariants π) (ψ.rTensor _ y) : B) =
        TensorProduct.lid k B (ψ.rTensor B (Algebra.TensorProduct.map (AlgHom.id k B)
          (rightInvariants π).val y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]
    | tmul b r => rfl
  have h₂ (ξ : Module.Dual k V) (ψ : B →ₗ[k] k) (y : V ⊗[k] B) :
      TensorProduct.lid k B (ψ.rTensor B ((coeffMap V ξ).rTensor B y)) =
        TensorProduct.lid k B ((ξ ∘ₗ act ψ V).rTensor B y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w b =>
      simp [apply_act]
  have h₄ : (functionComodule (invariantCoaction π)).coact ∘ₗ L' = L'.rTensor B ∘ₗ D.coact := by
    refine LinearMap.ext fun x => sub_eq_zero.1
      (eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ => ?_)
    rw [map_sub, sub_eq_zero]
    refine (TensorProduct.rid k _).injective (Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg Subtype.val (rid_lTensor_rTensor L' φ (D.coact x))).symm
    refine (congrArg Subtype.val (lid_rTensor_flipCoaction φ (invariantCoact π (L' x)))).trans ?_
    rw [h₁, map_val_invariantCoact]
    refine (congrArg (fun y => TensorProduct.lid k B ((φ ∘ₗ antipode k).rTensor B y))
      (comul_coeffMap V (e x) v)).trans ((h₂ _ _ _).trans ?_)
    have h₃ : e x ∘ₗ act (φ ∘ₗ antipode k) V = e (act φ D x) :=
      LinearMap.ext fun m => (he φ x m).symm
    exact congrArg (fun ξ : V →ₗ[k] k => TensorProduct.lid k B (ξ.rTensor B (V.coact v))) h₃
  refine ⟨D, p, Comod.ofHom (M := D.toComod) L' h₄, fun h => ?_⟩
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hv₀
  refine hξ ?_
  have h₅ : coeffMap V (e (e.symm ξ)) v = 0 :=
    congrArg (fun f => (Comod.Hom.toLinearMap f (e.symm ξ) : rightInvariants π).val) h
  rw [← counit_coeffMap, ← e.apply_symm_apply ξ, h₅, map_zero]

end MainEquivalence

end
