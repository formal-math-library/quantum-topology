import Canon.Other.Proofs.HopfAlgebra.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Module

/-!
# A group algebra with an R-matrix that has non-trivial monodromy

On the group algebra of the group of order three over `ℤ/7` the idempotents of the three
characters give a universal R-matrix with the values `2 ^ (ab)`; its Drinfeld element has the values
`2 ^ (-a²)`.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

noncomputable section

namespace Canon

/-- The group algebra of the group of order three over `ℤ/7`. -/
abbrev CyclicThree : Type := MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3))

namespace CyclicThree

/-- The group element with exponent `b`. -/
def point (b : ZMod 3) : CyclicThree := MonoidAlgebra.single (Multiplicative.ofAdd b) 1

/-- The idempotent of the character `b ↦ 2 ^ (ab)`. -/
def idem (a : ZMod 3) : CyclicThree := ∑ b, (5 * 4 ^ (a * b).val : ZMod 7) • point b

/-- The R-matrix `∑ gᵃ ⊗ eₐ`. -/
def rMatrix : CyclicThree ⊗[ZMod 7] CyclicThree := ∑ a, point a ⊗ₜ idem a

/-- The ribbon element `e₀ + 4 e₁ + 4 e₂`. -/
def ribbon : CyclicThree := ∑ a, (4 ^ (a * a).val : ZMod 7) • idem a

lemma point_mul (a b : ZMod 3) : point a * point b = point (a + b) := by
  simp [point, MonoidAlgebra.single_mul_single, ← ofAdd_add]

lemma one_eq : (1 : CyclicThree) = point 0 := rfl

lemma comul_point (a : ZMod 3) :
    comul (R := ZMod 7) (point a) = point a ⊗ₜ[ZMod 7] point a := by
  simp [point]

lemma counit_point (a : ZMod 3) : counit (R := ZMod 7) (point a) = 1 := by
  simp [point]

lemma antipode_point (a : ZMod 3) : antipode (ZMod 7) (point a) = point (-a) := by
  simp [point, ← ofAdd_neg, MonoidAlgebra.antipode_single]

lemma sum_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ a, f a = f 0 + f 1 + f 2 := Fin.sum_univ_three f

lemma arith : ((1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0) ∧
    ((2 : ZMod 3) + 2 = 1 ∧ (2 : ZMod 3) * 2 = 1) ∧ ((-1 : ZMod 3) = 2 ∧ (-2 : ZMod 3) = 1) ∧
    ((0 : ZMod 3) - 1 = 2 ∧ (0 : ZMod 3) - 2 = 1 ∧ (1 : ZMod 3) - 2 = 2 ∧
      (2 : ZMod 3) - 1 = 1) := by
  decide

lemma idem_mul (a b : ZMod 3) : idem a * idem b = if a = b then idem a else 0 := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by decide +revert
  all_goals first | rw [if_pos rfl] | rw [if_neg (by decide)]
  all_goals
    simp [idem, sum_three, add_mul, mul_add, point_mul, smul_smul, arith]
    match_scalars <;> decide

lemma sum_idem : ∑ a, idem a = 1 := by
  simp [idem, sum_three, one_eq, arith]
  match_scalars <;> decide

lemma point_mul_idem (b a : ZMod 3) :
    point b * idem a = (2 ^ (a * b).val : ZMod 7) • idem a := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by decide +revert
  all_goals
    simp [idem, sum_three, mul_add, point_mul, smul_smul, arith]
  all_goals match_scalars <;> decide

lemma comul_idem (c : ZMod 3) :
    comul (R := ZMod 7) (idem c) = ∑ a, idem a ⊗ₜ[ZMod 7] idem (c - a) := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by decide +revert
  all_goals
    simp [idem, sum_three, comul_point, arith, TensorProduct.tmul_add, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    match_scalars <;> decide

lemma antipode_idem (a : ZMod 3) : antipode (ZMod 7) (idem a) = idem (-a) := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert
  all_goals
    simp [idem, sum_three, antipode_point, arith]
    match_scalars <;> decide

lemma rMatrix_eq :
    rMatrix = ∑ a, ∑ b, (2 ^ (a * b).val : ZMod 7) • (idem b ⊗ₜ[ZMod 7] idem a) := by
  rw [rMatrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [show point a = ∑ b, point a * idem b by rw [← Finset.mul_sum, sum_idem, mul_one]]
  simp [point_mul_idem, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', mul_comm a]

lemma rMatrix_mul_inv : rMatrix * (∑ a, point (-a) ⊗ₜ[ZMod 7] idem a) = 1 := by
  simp [rMatrix, Finset.sum_mul, Finset.mul_sum, point_mul, idem_mul, ← TensorProduct.tmul_sum,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_ite]
  rw [sum_idem, ← one_eq]

lemma isUniversalRMatrix : IsUniversalRMatrix rMatrix where
  isUnit := ⟨⟨rMatrix, _, rMatrix_mul_inv, (mul_comm _ _).trans rMatrix_mul_inv⟩, rfl⟩
  flip_comul_mul x := by
    rw [mul_comm, show tensorFlip (ZMod 7) (comul x) = comul x from Coalgebra.comm_comul (ZMod 7) x]
  comul_rTensor := by
    simp [rMatrix, Finset.sum_mul, Finset.mul_sum, tensorLeg13, tensorLeg23, comul_point,
      idem_mul, TensorProduct.tmul_ite]
  comul_lTensor := by
    simp [rMatrix, Finset.sum_mul, Finset.mul_sum, tensorLeg13, tensorLeg12, comul_idem,
      point_mul, TensorProduct.tmul_sum]
    simp [sum_three, arith]
    abel

lemma drinfeldElement_rMatrix : drinfeldElement rMatrix = ribbon := by
  simp [drinfeldElement, rMatrix, antipode_idem, arith, mul_comm _ (point _),
    point_mul_idem, sum_three,
    ribbon]
  match_scalars <;> decide

lemma ribbon_mul_self :
    ribbon * ribbon = drinfeldElement rMatrix * antipode (ZMod 7) (drinfeldElement rMatrix) := by
  rw [drinfeldElement_rMatrix]
  congr 1
  simp [ribbon, sum_three, antipode_idem, arith]
  abel

lemma antipode_ribbon : antipode (ZMod 7) ribbon = ribbon := by
  simp [ribbon, sum_three, antipode_idem, arith]
  abel

lemma counit_ribbon : counit (R := ZMod 7) ribbon = 1 := by
  simp [ribbon, idem, sum_three, counit_point]
  decide

lemma monodromy_mul_comul_ribbon : monodromy rMatrix * comul ribbon = ribbon ⊗ₜ[ZMod 7] ribbon := by
  simp (config := { decide := true })
    [monodromy, tensorFlip, rMatrix_eq, ribbon, sum_three, comul_idem, arith,
    mul_add, add_mul, idem_mul, TensorProduct.tmul_add,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  match_scalars <;> decide

lemma inv_rMatrix (hu : IsUnit rMatrix) :
    ((hu.unit⁻¹ : (CyclicThree ⊗[ZMod 7] CyclicThree)ˣ) : CyclicThree ⊗[ZMod 7] CyclicThree) =
      ∑ a, point (-a) ⊗ₜ idem a :=
  Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact rMatrix_mul_inv)

lemma monodromy_rMatrix : monodromy rMatrix = ∑ a, point (2 * a) ⊗ₜ[ZMod 7] idem a := by
  have hp : ∀ x, point x = ∑ c, (2 ^ (c * x).val : ZMod 7) • idem c := fun x => by
    rw [show point x = ∑ c, point x * idem c by rw [← Finset.mul_sum, sum_idem, mul_one]]
    simp [point_mul_idem]
  simp (config := { decide := true }) [monodromy, tensorFlip, rMatrix_eq, hp, sum_three, arith,
    mul_add, add_mul, idem_mul, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', smul_smul]
  match_scalars <;> decide

/-- The character `gᵇ ↦ 2 ^ b`. -/
def character : CyclicThree →ₐ[ZMod 7] ZMod 7 :=
  MonoidAlgebra.lift (ZMod 7) (ZMod 7) (Multiplicative (ZMod 3))
    { toFun := fun b => 2 ^ (Multiplicative.toAdd b).val
      map_one' := rfl
      map_mul' := fun x y => (by decide : ∀ a b : ZMod 3,
        (2 : ZMod 7) ^ (a + b).val = 2 ^ a.val * 2 ^ b.val) x.toAdd y.toAdd }

lemma character_point (b : ZMod 3) : character (point b) = 2 ^ b.val := by
  simp only [character, point, MonoidAlgebra.lift_single, one_smul]
  rfl

lemma character_idem (a : ZMod 3) : character (idem a) = if a = 1 then 1 else 0 := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert
  all_goals
    simp [idem, sum_three, character_point, arith]
    decide

lemma character_ribbon : character ribbon = 4 := by
  simp [ribbon, idem, sum_three, character_point, arith]
  decide

end CyclicThree

end Canon

end
