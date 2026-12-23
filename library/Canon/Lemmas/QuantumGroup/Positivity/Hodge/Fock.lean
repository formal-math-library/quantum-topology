/-
Forms in coordinates and the anticommutation relations.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-!
# Forms in coordinates

For a finite ordered set `σ` of coordinates and a ring `R` of functions a form is the family of
its coefficients at the increasing monomials, a function `Finset σ → R`.  This file defines the
exterior multiplication by a coordinate differential, the contraction with a coordinate field and
the action of a linear map of functions on the coefficients, and proves their relations.

## Main definitions and results

* `HodgeRiemann.Coord.wedgeOne`, `HodgeRiemann.Coord.contract`, `HodgeRiemann.Coord.mapCoeff`
* `HodgeRiemann.Coord.wedgeOne_mul_wedgeOne`, `HodgeRiemann.Coord.contract_mul_contract`,
  `HodgeRiemann.Coord.wedgeOne_mul_contract`
-/

open Finset Module

namespace HodgeRiemann

namespace Coord

variable {σ : Type*} [LinearOrder σ] {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The sign of putting `a` in its place among the elements of `S`. -/
def placeSign (a : σ) (S : Finset σ) : ℤ :=
  (-1) ^ #(S.filter (· < a))

theorem placeSign_mul_self (a : σ) (S : Finset σ) : placeSign a S * placeSign a S = 1 := by
  simp [placeSign, ← mul_pow]

omit [Algebra ℝ R] in
theorem placeSign_mul_self_cast (a : σ) (S : Finset σ) (x : R) :
    (placeSign a S : R) * ((placeSign a S : R) * x) = x := by
  rw [← mul_assoc, ← Int.cast_mul, placeSign_mul_self, Int.cast_one, one_mul]

theorem placeSign_insert {a b : σ} {S : Finset σ} (hb : b ∉ S) :
    placeSign a (insert b S) = (if b < a then -1 else 1) * placeSign a S := by
  rw [placeSign, placeSign, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hb]), pow_succ']
  · rw [one_mul]

theorem placeSign_erase {a b : σ} {S : Finset σ} (hb : b ∈ S) :
    placeSign a (S.erase b) = (if b < a then -1 else 1) * placeSign a S := by
  conv_rhs => rw [← insert_erase hb, placeSign_insert (notMem_erase b S), ← mul_assoc]
  split_ifs <;> simp

variable (R) in
/-- The exterior product with the differential of the coordinate `a`. -/
def wedgeOne (a : σ) : End ℝ (Finset σ → R) where
  toFun f S := if a ∈ S then placeSign a S • f (S.erase a) else 0
  map_add' f g := by ext S; by_cases h : a ∈ S <;> simp [h]
  map_smul' c f := by ext S; by_cases h : a ∈ S <;> simp [h]

variable (R) in
/-- The contraction with the field of the coordinate `a`. -/
def contract (a : σ) : End ℝ (Finset σ → R) where
  toFun f S := if a ∈ S then 0 else placeSign a S • f (insert a S)
  map_add' f g := by ext S; by_cases h : a ∈ S <;> simp [h]
  map_smul' c f := by ext S; by_cases h : a ∈ S <;> simp [h]

variable (σ) in
/-- A linear map of functions applied to every coefficient. -/
def mapCoeff : End ℝ R →+* End ℝ (Finset σ → R) where
  toFun D :=
    { toFun := fun f S => D (f S)
      map_add' := fun f g => by ext S; simp
      map_smul' := fun c f => by ext S; simp }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem wedgeOne_apply (a : σ) (f : Finset σ → R) (S : Finset σ) :
    wedgeOne R a f S = if a ∈ S then placeSign a S • f (S.erase a) else 0 := rfl

theorem contract_apply (a : σ) (f : Finset σ → R) (S : Finset σ) :
    contract R a f S = if a ∈ S then 0 else placeSign a S • f (insert a S) := rfl

omit [LinearOrder σ] in
@[simp]
theorem mapCoeff_apply (D : End ℝ R) (f : Finset σ → R) (S : Finset σ) :
    mapCoeff σ D f S = D (f S) := rfl

/-- Wedges with coordinate differentials anticommute. -/
theorem wedgeOne_mul_wedgeOne (a b : σ) :
    wedgeOne R a * wedgeOne R b + wedgeOne R b * wedgeOne R a = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [LinearMap.add_apply, End.mul_apply, Pi.add_apply, wedgeOne_apply,
    LinearMap.zero_apply, Pi.zero_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab, hab.symm]
  rw [placeSign_erase ha, placeSign_erase hb, erase_right_comm (a := b) (b := a)]
  rcases hab.lt_or_gt with h | h <;>
    simp [h, h.not_gt] <;> ring

/-- Contractions with coordinate fields anticommute. -/
theorem contract_mul_contract (a b : σ) :
    contract R a * contract R b + contract R b * contract R a = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [LinearMap.add_apply, End.mul_apply, Pi.add_apply, contract_apply,
    LinearMap.zero_apply, Pi.zero_apply]
  rcases eq_or_ne a b with rfl | hab
  · by_cases ha : a ∈ S <;> simp [ha]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab, hab.symm]
  rw [placeSign_insert ha, placeSign_insert hb, Finset.insert_comm a b]
  rcases hab.lt_or_gt with h | h <;>
    simp [h, h.not_gt] <;> ring

/-- A wedge and a contraction anticommute up to the Kronecker symbol. -/
theorem wedgeOne_mul_contract (a b : σ) :
    wedgeOne R a * contract R b + contract R b * wedgeOne R a = if a = b then 1 else 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [LinearMap.add_apply, End.mul_apply, Pi.add_apply, wedgeOne_apply, contract_apply]
  rcases eq_or_ne a b with rfl | hab
  · by_cases ha : a ∈ S
    · simp [ha, placeSign_erase ha, placeSign_mul_self_cast, insert_erase ha]
    · simp [ha, placeSign_insert ha, placeSign_mul_self_cast, erase_insert ha]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab, hab.symm]
  rw [placeSign_erase ha, placeSign_insert hb, erase_insert_of_ne hab.symm]
  rcases hab.lt_or_gt with h | h <;>
    simp [h, h.not_gt] <;> ring

/-- A map of the coefficients commutes with the wedges. -/
theorem commute_mapCoeff_wedgeOne (D : End ℝ R) (a : σ) :
    Commute (mapCoeff σ D) (wedgeOne R a) := by
  refine LinearMap.ext fun f => funext fun S => ?_
  by_cases h : a ∈ S <;> simp [wedgeOne_apply, h, -zsmul_eq_mul]

/-- A map of the coefficients commutes with the contractions. -/
theorem commute_mapCoeff_contract (D : End ℝ R) (a : σ) :
    Commute (mapCoeff σ D) (contract R a) := by
  refine LinearMap.ext fun f => funext fun S => ?_
  by_cases h : a ∈ S <;> simp [contract_apply, h, -zsmul_eq_mul]

end Coord

end HodgeRiemann
