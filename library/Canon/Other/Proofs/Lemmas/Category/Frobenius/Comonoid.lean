/-
The comonoid of a Frobenius triple.
-/
import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The comonoid of a Frobenius triple

An algebra with a Frobenius triple `(φ, e)` is a comonoid in modules, with comultiplication
`a ↦ (a ⊗ 1) e` and counit `φ`, and this satisfies the two Frobenius equations.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonObj ComonObj

namespace Canon

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- The map which sends `a` to `(a ⊗ 1) e`. -/
def comulOf (e : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  (LinearMap.mulRight k e).comp (Algebra.TensorProduct.includeLeft (S := k)).toLinearMap

lemma comulOf_apply (e : A ⊗[k] A) (a : A) : comulOf e a = (a ⊗ₜ[k] (1 : A)) * e := rfl

namespace FrobeniusTriple

lemma comulOf_eq (h : FrobeniusTriple k A) (a : A) :
    comulOf h.copairing a = h.copairing * ((1 : A) ⊗ₜ[k] a) :=
  h.central a

lemma comulOf_mul (e : A ⊗[k] A) (a b : A) :
    comulOf e (a * b) = (a ⊗ₜ[k] (1 : A)) * comulOf e b := by
  simp [comulOf_apply, ← mul_assoc]

lemma rTensor_comulOf (h : FrobeniusTriple k A) (a : A) :
    TensorProduct.lid k A (h.counit.rTensor A (comulOf h.copairing a)) = a := by
  have key : ∀ t : A ⊗[k] A, TensorProduct.lid k A (h.counit.rTensor A (t * ((1 : A) ⊗ₜ[k] a))) =
      TensorProduct.lid k A (h.counit.rTensor A t) * a := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
  rw [h.comulOf_eq, key, h.counit_left, one_mul]

lemma lTensor_comulOf (h : FrobeniusTriple k A) (a : A) :
    TensorProduct.rid k A (h.counit.lTensor A (comulOf h.copairing a)) = a := by
  have key : ∀ t : A ⊗[k] A, TensorProduct.rid k A (h.counit.lTensor A ((a ⊗ₜ[k] (1 : A)) * t)) =
      a * TensorProduct.rid k A (h.counit.lTensor A t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [mul_add, map_add, hx, hy]
  rw [comulOf_apply, key, h.counit_right, mul_one]

lemma comulOf_coassoc (h : FrobeniusTriple k A) (a : A) :
    (comulOf h.copairing).lTensor A (comulOf h.copairing a) =
      TensorProduct.assoc k A A A ((comulOf h.copairing).rTensor A (comulOf h.copairing a)) := by
  have key : ∀ t s : A ⊗[k] A, TensorProduct.assoc k A A A
        (((LinearMap.mulLeft k t).comp
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap).rTensor A s) =
      TensorProduct.lift ((TensorProduct.mk k A (A ⊗[k] A)).compl₂
        ((LinearMap.mul k (A ⊗[k] A)).flip s ∘ₗ
          (Algebra.TensorProduct.includeLeft (S := k)).toLinearMap)) t := by
    intro t s
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp
      | add s₁ s₂ h₁ h₂ => simp_all [tmul_add]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at *
      rw [← h₁, ← h₂, ← map_add, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
      congr 3
      ext
      simp [add_mul]
  have left : ∀ t : A ⊗[k] A, (comulOf h.copairing).lTensor A t =
      TensorProduct.lift ((TensorProduct.mk k A (A ⊗[k] A)).compl₂
        ((LinearMap.mul k (A ⊗[k] A)).flip h.copairing ∘ₗ
          (Algebra.TensorProduct.includeLeft (S := k)).toLinearMap)) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [comulOf_apply]
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have right : ((LinearMap.mulLeft k (comulOf h.copairing a)).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap) =
      (comulOf h.copairing).comp (LinearMap.mulLeft k a) := by
    ext u
    simp [comulOf_mul, h.comulOf_eq u, comulOf_apply h.copairing a]
  rw [left, ← key, right]
  congr 1
  have split : ∀ s : A ⊗[k] A,
      ((comulOf h.copairing).comp (LinearMap.mulLeft k a)).rTensor A s =
        (comulOf h.copairing).rTensor A ((a ⊗ₜ[k] (1 : A)) * s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add s₁ s₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
  rw [split, comulOf_apply h.copairing a]

end FrobeniusTriple

variable (k A) in
/-- The monoid object underlying an algebra. -/
@[instance_reducible]
noncomputable def algebraMonObj : MonObj (ModuleCat.of k A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)

/-- The comonoid object with the counit of the triple which sends `1` to its copairing. -/
@[instance_reducible]
def FrobeniusTriple.comonObj_o (h : FrobeniusTriple k A) : ComonObj (ModuleCat.of k A) where
  counit := ModuleCat.ofHom h.counit
  comul := ModuleCat.ofHom (comulOf h.copairing)
  counit_comul := by
    ext a
    apply (TensorProduct.lid k A).injective
    exact (h.rTensor_comulOf a).trans ((TensorProduct.lid_tmul a (1 : k)).trans (one_smul k a)).symm
  comul_counit := by
    ext a
    apply (TensorProduct.rid k A).injective
    exact (h.lTensor_comulOf a).trans ((TensorProduct.rid_tmul a (1 : k)).trans (one_smul k a)).symm
  comul_assoc := by
    ext a
    exact h.comulOf_coassoc a

/-- The first Frobenius equation for the comultiplication of a triple. -/
lemma FrobeniusTriple.comul_right_mul_eq (h : FrobeniusTriple k A) :
    letI := algebraMonObj k A
    letI := h.comonObj_o
    ModuleCat.of k A ◁ Δ[ModuleCat.of k A] ≫
        (α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).inv ≫
          μ[ModuleCat.of k A] ▷ ModuleCat.of k A =
      μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  change (LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] comulOf h.copairing b)) =
    comulOf h.copairing (a * b)
  rw [FrobeniusTriple.comulOf_mul]
  generalize comulOf h.copairing b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add t₁ t₂ h₁ h₂ => simp [mul_add, tmul_add, map_add, h₁, h₂]

/-- The second Frobenius equation for the comultiplication of a triple. -/
lemma FrobeniusTriple.comul_left_mul_eq (h : FrobeniusTriple k A) :
    letI := algebraMonObj k A
    letI := h.comonObj_o
    Δ[ModuleCat.of k A] ▷ ModuleCat.of k A ≫
        (α_ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)).hom ≫
          ModuleCat.of k A ◁ μ[ModuleCat.of k A] =
      μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  change (LinearMap.mul' k A).lTensor A
      (TensorProduct.assoc k A A A (comulOf h.copairing a ⊗ₜ[k] b)) =
    comulOf h.copairing (a * b)
  rw [h.comulOf_eq (a * b), show (1 : A) ⊗ₜ[k] (a * b) =
      ((1 : A) ⊗ₜ[k] a) * ((1 : A) ⊗ₜ[k] b) by simp,
    ← mul_assoc, ← h.comulOf_eq a]
  generalize comulOf h.copairing a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add t₁ t₂ h₁ h₂ => simp [add_mul, add_tmul, map_add, h₁, h₂]

end Canon
