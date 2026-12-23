import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeOrbit
import Canon.MainEquivalence.AffineQuotient

/-!
# Maps to the functions on the quotient of a group by a subgroup

Let `π` be a map of affine groups from `M` to `P`.  The functions on `P` that do not change under
right translations by `M` are a representation of `P`.  The maps to it from a representation `N`
are the linear forms on `N` that do not change under `M`: a form `e` gives `n ↦ (p ↦ e (p⁻¹ n))`.

## Main results

* `MainEquivalence.exists_hom_functionComodule_of_form`: the map of a form.
* `MainEquivalence.exists_form_eq`: every map is of this kind.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open Algebra.TensorProduct (map)
open scoped TensorProduct

namespace MainEquivalence

variable {k A C : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing C] [HopfAlgebra k C]
  {π : A →ₐc[k] C} {N : FDComod k A}

/-- Functions that do not change under right translations, as a representation, in all functions. -/
theorem rTensor_val_functionComodule (f : rightInvariants π) :
    (rightInvariants π).val.toLinearMap.rTensor A
      ((functionComodule (invariantCoaction π)).coact f) =
        (antipode k).lTensor A (TensorProduct.comm k A A (Coalgebra.comul (R := k) (f : A))) := by
  have h (t : A ⊗[k] rightInvariants π) :
      (rightInvariants π).val.toLinearMap.rTensor A (flipCoaction t) = (antipode k).lTensor A
        (TensorProduct.comm k A A (map (AlgHom.id k A) (rightInvariants π).val t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  rw [← map_val_invariantCoact]
  exact h _

/-- **Frobenius reciprocity.**  A linear form that does not change under the subgroup gives a map to
the functions that do not change under right translations. -/
theorem exists_hom_functionComodule_of_form {e : N →ₗ[k] k}
    (he : ∀ n, π (FDComod.coeffMap N e n) = algebraMap k C (e n)) :
    ∃ q : N.toComod ⟶ functionComodule (invariantCoaction π), ∀ n,
      (rightInvariants π).val (Comod.Hom.toLinearMap q n) =
        antipode k (FDComod.coeffMap N e n) := by
  have hc (n : N) : Coalgebra.comul (R := k) (antipode k (FDComod.coeffMap N e n)) =
      TensorProduct.map (antipode k) (antipode k ∘ₗ FDComod.coeffMap N e)
        (TensorProduct.comm k N A (N.coact n)) := by
    rw [Hopf.comul_antipode, FDComod.comul_coeffMap]
    induction N.coact n using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have hmem (n : N) : antipode k (FDComod.coeffMap N e n) ∈ rightInvariants π := by
    have h (t : N ⊗[k] A) : (π : A →ₐ[k] C).toLinearMap.lTensor A (TensorProduct.map (antipode k)
        (antipode k ∘ₗ FDComod.coeffMap N e) (TensorProduct.comm k N A t)) =
          antipode k (TensorProduct.lid k A (e.rTensor A t)) ⊗ₜ[k] 1 := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
      | tmul x a =>
        have h : π (antipode k (FDComod.coeffMap N e x)) = e x • 1 := by
          rw [Hopf.bialgHom_antipode, he, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
        change antipode k a ⊗ₜ[k] π (antipode k (FDComod.coeffMap N e x)) = _
        rw [h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
    rw [mem_rightInvariants, hc]
    exact h _
  let q : N →ₗ[k] rightInvariants π :=
    LinearMap.codRestrict (Subalgebra.toSubmodule (rightInvariants π))
      (antipode k ∘ₗ FDComod.coeffMap N e) hmem
  refine ⟨Comod.ofHom (N := functionComodule (invariantCoaction π)) q (LinearMap.ext fun n =>
    Module.Flat.rTensor_preserves_injective_linearMap (M := A)
      (rightInvariants π).val.toLinearMap Subtype.val_injective ?_), fun n => rfl⟩
  refine (rTensor_val_functionComodule (q n)).trans ?_
  change (antipode k).lTensor A (TensorProduct.comm k A A
    (Coalgebra.comul (R := k) (antipode k (FDComod.coeffMap N e n)))) =
      (rightInvariants π).val.toLinearMap.rTensor A (q.rTensor A (N.coact n))
  rw [hc]
  induction N.coact n using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    exact congrArg (antipode k (FDComod.coeffMap N e x) ⊗ₜ[k] ·) (Hopf.antipode_antipode_of_comm a)

/-- A map to the functions that do not change under right translations is the map of a form. -/
theorem exists_form_eq (q : N.toComod ⟶ functionComodule (invariantCoaction π)) :
    ∃ e : N →ₗ[k] k, (∀ n, π (FDComod.coeffMap N e n) = algebraMap k C (e n)) ∧
      ∀ n, (rightInvariants π).val (Comod.Hom.toLinearMap q n) =
        antipode k (FDComod.coeffMap N e n) := by
  let q' : N →ₗ[k] rightInvariants π := Comod.Hom.toLinearMap q
  let e : rightInvariants π →ₗ[k] k :=
    Coalgebra.counit (R := k) (A := A) ∘ₗ (rightInvariants π).val.toLinearMap
  have h (n : N) : FDComod.coeffMap N (e ∘ₗ q') n = antipode k (q' n : A) := by
    have h₁ (t : A ⊗[k] A) : TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A
        ((antipode k).lTensor A (TensorProduct.comm k A A t))) =
          antipode k (TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp
    rw [FDComod.coeffMap_apply, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply]
    refine (congrArg (fun t => TensorProduct.lid k A ((Coalgebra.counit (R := k)).rTensor A
      ((rightInvariants π).val.toLinearMap.rTensor A t))) (Comod.Hom.comm_apply q n).symm).trans ?_
    refine (congrArg (fun t => TensorProduct.lid k A ((Coalgebra.counit (R := k)).rTensor A t))
      (rTensor_val_functionComodule (q' n))).trans ?_
    rw [h₁, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  refine ⟨e ∘ₗ q', fun n => ?_, fun n => ?_⟩
  · have h₁ : π (q' n : A) = algebraMap k C (Coalgebra.counit (R := k) (q' n : A)) :=
      DFunLike.congr_fun (comp_val_rightInvariants π) (q' n)
    rw [h, Hopf.bialgHom_antipode, h₁, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [h, Hopf.antipode_antipode_of_comm]
    rfl

end MainEquivalence
