import Canon.MainEquivalence.FixedPart
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The decomposition by the characters of a finite commutative group

If a finite commutative group acts on all objects of a category that is linear over an
algebraically closed field of characteristic zero, every object is the sum of the parts on which the
group acts by its characters.

## Main results

* `SatakeTheory.MainEquivalence.sum_centreAverage_twistAction`: the projectors to these parts have sum
  one.
-/

noncomputable section

universe v u

open CategoryTheory
open scoped IsMulCommutative

namespace SatakeTheory.MainEquivalence

/-- The values of all characters at an element other than the unit have sum zero. -/
theorem sum_characters_eq_zero {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommGroup F]
    [Finite F] [Fintype (F →* kˣ)] {z : F} (hz : z ≠ 1) : ∑ α : F →* kˣ, (α z : k) = 0 := by
  obtain ⟨β, hβ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity F k hz
  have h : (β z : k) * ∑ α : F →* kˣ, (α z : k) = ∑ α : F →* kˣ, (α z : k) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft β) _ _ fun α => by simp
  have h' : ((β z : k) - 1) * ∑ α : F →* kˣ, (α z : k) = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun e => hβ (Units.ext e))

variable {C : Type u} [Category.{v} C] {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  [Preadditive C] [Linear k C] {F : Type*} [CommGroup F] [Finite F] (ρ : F →* CatCenter C)

/-- **The parts of the characters decompose every object.** -/
theorem sum_centreAverage_twistAction :
    ∑ᶠ α : F →* kˣ, centreAverage k (twistAction ρ α) = 1 := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite (F →* kˣ)
  have hn : (Nat.card F : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only [finsum_eq_sum_of_fintype, centreAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun z _ hz => ?_) (by simp)]
  · rw [Finset.sum_congr rfl fun α _ => map_one (twistAction ρ α), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, nsmul_one,
      ← map_natCast (Linear.toCatCenter k C), ← map_mul, inv_mul_cancel₀ hn, map_one]
  · have h (α : F →* kˣ) : twistAction ρ α z = Linear.toCatCenter k C (α z⁻¹ : kˣ) * ρ z := by
      rw [map_inv, Units.val_inv_eq_inv_val]
      rfl
    rw [Finset.sum_congr rfl fun α _ => h α, ← Finset.sum_mul, ← map_sum,
      sum_characters_eq_zero (inv_ne_one.2 hz), map_zero, zero_mul]

end SatakeTheory.MainEquivalence

end
