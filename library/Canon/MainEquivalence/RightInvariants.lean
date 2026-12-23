import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Functions on the quotient of a group by a subgroup

Let `P → G` be a map of affine groups over a field.  The functions on `G` that do not change under
right translations by `P` are an algebra on which `G` acts by left translations.

An example is the cone of the highest weight vectors of a representation: the stabiliser of the line
of such a vector is a subgroup `P` with a character `g`, and the stabiliser of the vector in
`G × 𝔾ₘ` consists of the pairs `(p, g p⁻¹)`.

## Main definitions

* `MainEquivalence.translationCoaction S hS`: the left translations of a stable algebra.
* `MainEquivalence.rightInvariants π`: the functions that do not change under right translations.
* `MainEquivalence.invariantCoaction π`: the left translations of these functions.
* `MainEquivalence.graphHom π g`: the subgroup of the pairs `(p, g p⁻¹)`.
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct
open Algebra.TensorProduct (includeLeft map productMap)

namespace MainEquivalence

section Translation

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B] (S : Subalgebra k B)

theorem injective_map_val (C : Type u) [CommRing C] [Algebra k C] :
    Function.Injective (map (AlgHom.id k C) S.val) :=
  Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective

variable (hS : ∀ b : S, Coalgebra.comul (R := k) (b : B) ∈ (map (AlgHom.id k B) S.val).range)

/-- The comultiplication, on an algebra of functions that left translations keep. -/
def translationCoact : S →ₐ[k] B ⊗[k] S :=
  (AlgEquiv.ofInjective _ (injective_map_val S B)).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom k B).comp S.val).codRestrict _ hS)

theorem map_val_translationCoact (b : S) :
    map (AlgHom.id k B) S.val (translationCoact S hS b) = Coalgebra.comul (R := k) (b : B) :=
  congrArg Subtype.val ((AlgEquiv.ofInjective _ (injective_map_val S B)).apply_symm_apply _)

/-- The group acts by left translations on an algebra of functions that they keep. -/
def translationCoaction : AffineCoaction k B S where
  coact := translationCoact S hS
  counit_coact := by
    refine AlgHom.ext fun b => Subtype.val_injective ?_
    have h₁ (x : B ⊗[k] S) : S.val (productMap
        ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k B)) (AlgHom.id k _) x) =
        TensorProduct.lid k B ((Coalgebra.counit (R := k)).rTensor B
          (map (AlgHom.id k B) S.val x)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [Algebra.smul_def, Algebra.ofId_apply]
    refine (h₁ (translationCoact S hS b)).trans ?_
    rw [map_val_translationCoact, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    rfl
  comul_coact := by
    refine AlgHom.ext fun b => injective_map_val S (B ⊗[k] B) ?_
    have h₁ (x : B ⊗[k] S) : map (AlgHom.id k (B ⊗[k] B)) S.val
        (map (Bialgebra.comulAlgHom k B) (AlgHom.id k _) x) = (Coalgebra.comul (R := k)).rTensor B
          (map (AlgHom.id k B) S.val x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl
    have h₂ (x : B) (y : B ⊗[k] S) : map (AlgHom.id k (B ⊗[k] B)) S.val
        ((Algebra.TensorProduct.assoc k k k B B _).symm (x ⊗ₜ y)) =
        (TensorProduct.assoc k B B B).symm (x ⊗ₜ map (AlgHom.id k B) S.val y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul y z => rfl
    have h₃ (x : B ⊗[k] S) : map (AlgHom.id k (B ⊗[k] B)) S.val
        ((Algebra.TensorProduct.assoc k k k B B _).symm
          (map (AlgHom.id k B) (translationCoact S hS) x)) =
        (TensorProduct.assoc k B B B).symm ((Coalgebra.comul (R := k)).lTensor B
          (map (AlgHom.id k B) S.val x)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => exact (h₂ x _).trans (congrArg (fun z => (TensorProduct.assoc k B B B).symm
          (x ⊗ₜ z)) (map_val_translationCoact S hS y))
    refine (h₁ (translationCoact S hS b)).trans (Eq.trans ?_ (h₃ (translationCoact S hS b)).symm)
    rw [map_val_translationCoact]
    exact ((TensorProduct.assoc k B B B).symm_apply_eq.2
      (Coalgebra.coassoc_apply (b : B)).symm).symm

end Translation

section Invariants

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  (π : B →ₐc[k] A)

/-- The functions on a group that do not change under right translations by a subgroup. -/
def rightInvariants : Subalgebra k B :=
  AlgHom.equalizer ((map (AlgHom.id k B) (π : B →ₐ[k] A)).comp (Bialgebra.comulAlgHom k B))
    includeLeft

variable {π} in
theorem mem_rightInvariants {b : B} : b ∈ rightInvariants π ↔
    (π : B →ₐ[k] A).toLinearMap.lTensor B (Coalgebra.comul b) = b ⊗ₜ 1 :=
  Iff.rfl

/-- Left translations keep the functions that do not change under right translations. -/
theorem comul_mem_range_rightInvariants (b : rightInvariants π) :
    Coalgebra.comul (R := k) (b : B) ∈ (map (AlgHom.id k B) (rightInvariants π).val).range := by
  let f : B →ₗ[k] B ⊗[k] A := (π : B →ₐ[k] A).toLinearMap.lTensor B ∘ₗ Coalgebra.comul -
    (includeLeft : B →ₐ[k] B ⊗[k] A).toLinearMap
  have hf : Function.Exact (rightInvariants π).val.toLinearMap f := fun x => by
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  refine (Module.Flat.lTensor_exact B hf _).1 ?_
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, LinearMap.lTensor_comp_apply,
    ← Coalgebra.coassoc_apply]
  have h (x : B ⊗[k] B) : ((π : B →ₐ[k] A).toLinearMap.lTensor B).lTensor B
      (TensorProduct.assoc k B B B ((Coalgebra.comul (R := k)).rTensor B x)) =
      TensorProduct.assoc k B B A ((Coalgebra.comul (R := k)).rTensor A
        ((π : B →ₐ[k] A).toLinearMap.lTensor B x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => rfl
  rw [h, mem_rightInvariants.1 b.2, LinearMap.rTensor_tmul]
  induction Coalgebra.comul (R := k) (b : B) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y => rfl

/-- The comultiplication, on the functions that do not change under right translations. -/
abbrev invariantCoact : rightInvariants π →ₐ[k] B ⊗[k] rightInvariants π :=
  translationCoact (rightInvariants π) (comul_mem_range_rightInvariants π)

theorem map_val_invariantCoact (b : rightInvariants π) :
    map (AlgHom.id k B) (rightInvariants π).val (invariantCoact π b) =
      Coalgebra.comul (R := k) (b : B) :=
  map_val_translationCoact _ _ b

/-- The group acts by left translations on the functions that do not change under right
translations. -/
abbrev invariantCoaction : AffineCoaction k B (rightInvariants π) :=
  translationCoaction (rightInvariants π) (comul_mem_range_rightInvariants π)

end Invariants

section Graph

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- A character of a group, as a map to the multiplicative group. -/
def groupLikeHom (g : GroupLike k A) : AddMonoidAlgebra k ℤ →ₐc[k] A :=
  (MonoidAlgebra.liftGroupLikeBialgHom.comp
    (MonoidAlgebra.mapDomainBialgHom k (zpowersHom _ g))).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ : _ →ₐc[k] _)

/-- A subgroup with a character `g`, as a subgroup of the product with the multiplicative group: its
points are the pairs `(p, g p⁻¹)`. -/
def graphHom (π : H →ₐc[k] A) (g : GroupLike k A) : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] A :=
  (Bialgebra.mulBialgHom k A).comp
    (Bialgebra.TensorProduct.map π (groupLikeHom (g⁻¹ : GroupLike k A)))

end Graph

end MainEquivalence

end
