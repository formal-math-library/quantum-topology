import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Functions that are invariant under a central subgroup

A central diagonalisable subgroup of a group acts on the functions on both sides in the same way.
The invariant functions are a Hopf subalgebra, and the projection to them is linear over them.

## Main definitions and results

* `MainEquivalence.ActsCentrally φ`: the subgroup is central.
* `MainEquivalence.invariantFunctions ψ`: the invariant functions.
* `MainEquivalence.invariantPart ψ`: the projection.
* `MainEquivalence.isHopfSubalgebra_invariantFunctions`
-/

noncomputable section

universe u

open HopfAlgebra FDComod WithConv
open LanglandsStatement (IsCentreInclusion)
open scoped TensorProduct

namespace MainEquivalence

section Central

variable {k A B C D : Type*} [Field k] [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]
  [CommRing C] [Bialgebra k C] [CommRing D] [Bialgebra k D]

/-- A subgroup acts on the functions of a monoid from both sides in the same way. -/
def ActsCentrally (φ : A →ₐc[k] C) : Prop :=
  ∀ a, (φ : A →ₐ[k] C).toLinearMap.rTensor A (Coalgebra.comul (R := k) a) =
    TensorProduct.comm k _ _ ((φ : A →ₐ[k] C).toLinearMap.lTensor A (Coalgebra.comul (R := k) a))

/-- A subgroup of a central subgroup is central. -/
theorem ActsCentrally.comp {φ : A →ₐc[k] C} (hφ : ActsCentrally φ) (m : C →ₐc[k] D) :
    ActsCentrally (m.comp φ) := fun a => by
  have h₁ := LinearMap.rTensor_comp_apply A (m : C →ₐ[k] D).toLinearMap
    (φ : A →ₐ[k] C).toLinearMap (Coalgebra.comul (R := k) a)
  have h₂ := LinearMap.lTensor_comp_apply A (m : C →ₐ[k] D).toLinearMap
    (φ : A →ₐ[k] C).toLinearMap (Coalgebra.comul (R := k) a)
  refine h₁.trans (Eq.trans ?_ (congrArg _ h₂).symm)
  rw [hφ]
  generalize (φ : A →ₐ[k] C).toLinearMap.lTensor A (Coalgebra.comul (R := k) a) = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul x y => rfl

/-- Central subgroups act centrally on the functions of a larger monoid. -/
theorem ActsCentrally.of_injective {φ : B →ₐc[k] C} (hφ : ActsCentrally φ) {i : A →ₐc[k] B}
    (hi : Function.Injective i) : ActsCentrally (φ.comp i) := fun a => by
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := C) (i : A →ₗ[k] B) hi ?_
  have h₁ (t : A ⊗[k] A) : (i : A →ₗ[k] B).lTensor C
      ((φ.comp i : A →ₐ[k] C).toLinearMap.rTensor A t) = (φ : B →ₐ[k] C).toLinearMap.rTensor B
        (TensorProduct.map (i : A →ₗ[k] B) (i : A →ₗ[k] B) t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => rfl
  have h₂ (t : A ⊗[k] A) : (i : A →ₗ[k] B).lTensor C (TensorProduct.comm k _ _
      ((φ.comp i : A →ₐ[k] C).toLinearMap.lTensor A t)) = TensorProduct.comm k _ _
        ((φ : B →ₐ[k] C).toLinearMap.lTensor B
          (TensorProduct.map (i : A →ₗ[k] B) (i : A →ₗ[k] B) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => rfl
  have h₃ : TensorProduct.map (i : A →ₗ[k] B) (i : A →ₗ[k] B) (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (R := k) (i a) := CoalgHomClass.map_comp_comul_apply i a
  rw [h₁, h₂, h₃, hφ]

end Central

section Invariants

variable {k A Q : Type*} [Field k] [CommRing A] [Bialgebra k A] [AddCommGroup Q]
  (ψ : A →ₐc[k] AddMonoidAlgebra k Q)

/-- The functions that are invariant under a diagonalisable group. -/
def invariantFunctions : Subalgebra k A :=
  AlgHom.equalizer ((Algebra.TensorProduct.map (.id k A) (ψ : A →ₐ[k] AddMonoidAlgebra k Q)).comp
    (Bialgebra.comulAlgHom k A)) Algebra.TensorProduct.includeLeft

variable {ψ} in
theorem mem_invariantFunctions {a : A} : a ∈ invariantFunctions ψ ↔
    (ψ : A →ₐ[k] AddMonoidAlgebra k Q).toLinearMap.lTensor A (Coalgebra.comul (R := k) a) =
      a ⊗ₜ[k] (1 : AddMonoidAlgebra k Q) := Iff.rfl

/-- The projection to the invariant functions. -/
def invariantPart : A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (weightFunctional ψ 0).lTensor A ∘ₗ Coalgebra.comul

variable {ψ}

/-- The projection is linear over the invariant functions. -/
theorem invariantPart_mul {a : A} (ha : a ∈ invariantFunctions ψ) (b : A) :
    invariantPart ψ (a * b) = a * invariantPart ψ b := by
  rw [mem_invariantFunctions] at ha
  let c := Finsupp.lapply (R := k) (M := k) (0 : Q) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let δ := Algebra.TensorProduct.map (.id k A) (ψ : A →ₐ[k] AddMonoidAlgebra k Q)
  have h (t : A ⊗[k] A) : TensorProduct.rid k A ((weightFunctional ψ 0).lTensor A t) =
      TensorProduct.rid k A (c.lTensor A (δ t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => rfl
  have h' (t : A ⊗[k] AddMonoidAlgebra k Q) : TensorProduct.rid k A (c.lTensor A
      (a ⊗ₜ[k] (1 : AddMonoidAlgebra k Q) * t)) = a * TensorProduct.rid k A (c.lTensor A t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
    | tmul x y => simp
  refine (h _).trans (Eq.trans ?_ (congrArg (a * ·) (h _)).symm)
  rw [Bialgebra.comul_mul, map_mul, show δ (Coalgebra.comul (R := k) a) = _ from ha, h']

theorem invariantPart_eq {a : A} (ha : a ∈ invariantFunctions ψ) : invariantPart ψ a = a := by
  have h : invariantPart ψ 1 = 1 := by
    have h₁ : ψ.toCoalgHom 1 = 1 := map_one ψ
    simp [invariantPart, weightFunctional, Algebra.TensorProduct.one_def, h₁,
      AddMonoidAlgebra.one_def]
  rw [← mul_one a, invariantPart_mul ha, h]

/-- The projection is compatible with maps of monoids. -/
theorem map_invariantPart {B : Type*} [CommRing B] [Bialgebra k B] (f : B →ₐc[k] A) (b : B) :
    f (invariantPart (ψ.comp f) b) = invariantPart ψ (f b) := by
  have h (t : B ⊗[k] B) : f (TensorProduct.rid k B ((weightFunctional (ψ.comp f) 0).lTensor B t)) =
      TensorProduct.rid k A ((weightFunctional ψ 0).lTensor A
        (TensorProduct.map (f : B →ₗ[k] A) (f : B →ₗ[k] A) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      rfl
  exact (h _).trans (congrArg (fun t => TensorProduct.rid k A ((weightFunctional ψ 0).lTensor A t))
    (CoalgHomClass.map_comp_comul_apply f b))

theorem comul_invariantPart (a : A) : Coalgebra.comul (R := k) (invariantPart ψ a) =
    (invariantPart ψ).lTensor A (Coalgebra.comul (R := k) a) := by
  have h (t : A ⊗[k] A) : Coalgebra.comul (R := k) (TensorProduct.rid k A
      ((weightFunctional ψ 0).lTensor A t)) = ((TensorProduct.rid k A).toLinearMap ∘ₗ
        (weightFunctional ψ 0).lTensor A).lTensor A (TensorProduct.assoc k A A A
          ((Coalgebra.comul (R := k)).rTensor A t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
      induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
      | zero => simp only [smul_zero, TensorProduct.zero_tmul, map_zero]
      | add t t' ht ht' => simp only [smul_add, TensorProduct.add_tmul, map_add, ht, ht']
      | tmul p q => simp
  refine (h _).trans ?_
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

theorem apply_invariantPart (a : A) :
    ψ (invariantPart ψ a) = weightFunctional ψ 0 a • (1 : AddMonoidAlgebra k Q) := by
  let c := Finsupp.lapply (R := k) (M := k) (0 : Q) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have h (x : AddMonoidAlgebra k Q) : TensorProduct.rid k _ (c.lTensor _
      (Coalgebra.comul (R := k) x)) = c x • (1 : AddMonoidAlgebra k Q) := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, zero_smul]
    | add x y hx hy => simp only [map_add, add_smul, hx, hy]
    | single q r =>
      by_cases hq : q = 0
      · subst hq
        simp [c, AddMonoidAlgebra.one_def]
      · simp [c, hq]
  have h' (t : A ⊗[k] A) : ψ (TensorProduct.rid k A ((weightFunctional ψ 0).lTensor A t)) =
      TensorProduct.rid k _ (c.lTensor _ (TensorProduct.map (ψ : A →ₗ[k] AddMonoidAlgebra k Q)
        (ψ : A →ₗ[k] AddMonoidAlgebra k Q) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rfl
  refine (h' _).trans ((congrArg (fun t => TensorProduct.rid k _ (c.lTensor _ t))
    (CoalgHomClass.map_comp_comul_apply ψ a)).trans (h _))

theorem invariantPart_mem (a : A) : invariantPart ψ a ∈ invariantFunctions ψ := by
  rw [mem_invariantFunctions, comul_invariantPart]
  have h (t : A ⊗[k] A) : (ψ : A →ₐ[k] AddMonoidAlgebra k Q).toLinearMap.lTensor A
      ((invariantPart ψ).lTensor A t) = TensorProduct.rid k A ((weightFunctional ψ 0).lTensor A t)
        ⊗ₜ[k] (1 : AddMonoidAlgebra k Q) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      exact congrArg (x ⊗ₜ[k] ·) (apply_invariantPart y)
  exact h _

/-- The functions that are invariant under a central subgroup are closed under coproducts. -/
theorem comul_mem_invariantFunctions (hψ : ActsCentrally ψ) {a : A}
    (ha : a ∈ invariantFunctions ψ) :
    Coalgebra.comul (R := k) a ∈ (Algebra.TensorProduct.map (invariantFunctions ψ).val
      (invariantFunctions ψ).val).range := by
  have h₁ (a : A) : invariantPart ψ a =
      TensorProduct.lid k A ((weightFunctional ψ 0).rTensor A (Coalgebra.comul (R := k) a)) := by
    let c := Finsupp.lapply (R := k) (M := k) (0 : Q) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have h (t : A ⊗[k] AddMonoidAlgebra k Q) : TensorProduct.rid k A (c.lTensor A t) =
        TensorProduct.lid k A (c.rTensor A (TensorProduct.comm k _ _ t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul x y => simp
    have h' := h ((ψ : A →ₐ[k] AddMonoidAlgebra k Q).toLinearMap.lTensor A
      (Coalgebra.comul (R := k) a))
    rw [← hψ, ← LinearMap.lTensor_comp_apply, ← LinearMap.rTensor_comp_apply] at h'
    exact h'
  have h₂ (t : A ⊗[k] A) : Coalgebra.comul (R := k) (TensorProduct.lid k A
      ((weightFunctional ψ 0).rTensor A t)) = (TensorProduct.lid k A).toLinearMap.rTensor A
        (((weightFunctional ψ 0).rTensor A).rTensor A ((TensorProduct.assoc k A A A).symm
          ((Coalgebra.comul (R := k)).lTensor A t))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.lTensor_tmul]
      induction Coalgebra.comul (R := k) y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, TensorProduct.tmul_zero, map_zero]
      | add t t' ht ht' => simp only [smul_add, TensorProduct.tmul_add, map_add, ht, ht']
      | tmul p q => simp [TensorProduct.smul_tmul']
  have h₃ : (invariantPart ψ).rTensor A (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (R := k) a := by
    have h := h₂ (Coalgebra.comul (R := k) a)
    rw [← h₁, invariantPart_eq ha, Coalgebra.coassoc_symm_apply, ← LinearMap.rTensor_comp_apply,
      ← LinearMap.rTensor_comp_apply] at h
    have h₅ : invariantPart ψ = (TensorProduct.lid k A).toLinearMap ∘ₗ
        (weightFunctional ψ 0).rTensor A ∘ₗ Coalgebra.comul := LinearMap.ext h₁
    rw [h₅]
    exact h.symm
  have h₄ := comul_invariantPart (ψ := ψ) a
  rw [invariantPart_eq ha] at h₄
  rw [← h₃, h₄]
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mem]
  | add t t' ht ht' => simp only [map_add, add_mem ht ht']
  | tmul x y => exact ⟨⟨_, invariantPart_mem x⟩ ⊗ₜ ⟨_, invariantPart_mem y⟩, rfl⟩

end Invariants

/-- **The centre acts on functions from both sides in the same way.** -/
theorem actsCentrally_of_isCentreInclusion {k H C : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing C] [HopfAlgebra k C] {φ : H →ₐc[k] C} (hφ : IsCentreInclusion φ) :
    ActsCentrally φ := fun h => by
  let f : H →ₐ[k] C ⊗[k] H := Algebra.TensorProduct.includeLeft.comp (φ : H →ₐ[k] C)
  let f' : H →ₐ[k] C ⊗[k] H := Algebra.TensorProduct.includeRight
  have h₁ := (hφ.2.2 (C ⊗[k] H) f).1 (fun a ha => by
    change (φ a) ⊗ₜ[k] (1 : H) = 0
    rw [show φ a = 0 from ha, TensorProduct.zero_tmul]) (C ⊗[k] H) (AlgHom.id k _) (toConv f')
  rw [AlgHom.id_comp] at h₁
  have h₂ := DFunLike.congr_fun (congrArg ofConv h₁) h
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply] at h₂
  refine Eq.trans ?_ (h₂.trans ?_)
  · induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => simp [f, f']
  · induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => simp [f, f']

/-- The invariant functions on a group are closed under the antipode. -/
theorem isHopfSubalgebra_invariantFunctions {k H Q : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Q] {ψ : H →ₐc[k] AddMonoidAlgebra k Q}
    (hψ : ActsCentrally ψ) : IsHopfSubalgebra (invariantFunctions ψ) where
  comul_mem _ := comul_mem_invariantFunctions hψ
  antipode_mem x hx := by
    rw [mem_invariantFunctions] at hx ⊢
    have h (t : H ⊗[k] H) : (ψ : H →ₐ[k] AddMonoidAlgebra k Q).toLinearMap.lTensor H
        (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H t)) =
        TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k _ _
          ((ψ : H →ₐ[k] AddMonoidAlgebra k Q).toLinearMap.rTensor H t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul x y => exact congrArg (antipode k y ⊗ₜ[k] ·) (Hopf.bialgHom_antipode ψ x)
    rw [Hopf.comul_antipode, h, hψ, hx]
    exact congrArg (antipode k x ⊗ₜ[k] ·) antipode_one

end MainEquivalence
