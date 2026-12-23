/-
Powers and logarithmic residues of a series of a given order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SimpleCurrentTwist

/-!
# Series of a given order

A series of order `e` has powers of the orders `k * e`, and the residue of `f ds / s` is `e` times
the constant term of a series `f` without pole.

## Main definitions

* `CFT.Propagation.HasOrder`: a series of a given order.

## Main results

* `CFT.Propagation.HasOrder.zpow`: powers.
* `CFT.Propagation.HasOrder.logResidue`: the residue.
-/

noncomputable section

open LieAlgebra.AffineLaurent LaurentSeries

attribute [local instance 1100] HahnSeries.instAlgebra

namespace CFT.Propagation

/-- The series has order `e`. -/
def HasOrder (e : ℤ) (s : LaurentSeries ℂ) : Prop :=
  VanishesBelow e s ∧ s.coeff e ≠ 0

namespace HasOrder

variable {e a : ℤ} {s t f : LaurentSeries ℂ}

/-- A series with an order is not zero. -/
theorem ne_zero (hs : HasOrder e s) : s ≠ 0 := fun h => hs.2 (by simp [h])

/-- Orders add. -/
theorem mul (hs : HasOrder e s) (ht : HasOrder a t) : HasOrder (e + a) (s * t) :=
  ⟨hs.1.mul ht.1, by rw [hs.1.coeff_mul ht.1]; exact mul_ne_zero hs.2 ht.2⟩

/-- The order of a series other than zero. -/
theorem of_ne_zero (hs : s ≠ 0) : HasOrder s.order s :=
  ⟨fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order hk, HahnSeries.coeff_order_eq_zero.not.2 hs⟩

/-- A series has one order. -/
theorem eq (hs : HasOrder e s) (hs' : HasOrder a s) : e = a := by
  rcases lt_trichotomy e a with h | h | h
  · exact absurd (hs'.1 e h) hs.2
  · exact h
  · exact absurd (hs.1 a h) hs'.2

/-- The series `1`. -/
theorem one : HasOrder 0 (1 : LaurentSeries ℂ) :=
  ⟨fun k hk => by simp [HahnSeries.coeff_one, hk.ne], by simp⟩

/-- The inverse has the opposite order. -/
theorem inv (hs : HasOrder e s) : HasOrder (-e) s⁻¹ := by
  have h := of_ne_zero (inv_ne_zero hs.ne_zero)
  have h0 : HasOrder (e + s⁻¹.order) (1 : LaurentSeries ℂ) := by
    simpa [mul_inv_cancel₀ hs.ne_zero] using hs.mul h
  rwa [show s⁻¹.order = -e by have := h0.eq one; omega] at h

/-- Orders multiply under powers. -/
theorem zpow (hs : HasOrder e s) (k : ℤ) : HasOrder (k * e) (s ^ k) := by
  induction k with
  | zero => simpa using one
  | succ i ih =>
    rw [zpow_add_one₀ hs.ne_zero, show ((i : ℤ) + 1) * e = i * e + e by ring]
    exact ih.mul hs
  | pred i ih =>
    rw [zpow_sub_one₀ hs.ne_zero, show (-(i : ℤ) - 1) * e = -i * e + -e by ring]
    exact ih.mul hs.inv

/-- A series vanishing below `a` times a power. -/
theorem vanishesBelow_mul_zpow (hs : HasOrder e s) (hf : VanishesBelow a f) (k : ℤ) :
    VanishesBelow (a + k * e) (f * s ^ k) :=
  hf.mul (hs.zpow k).1

/-- The residue of `f ds / s` for `f` without pole. -/
theorem logResidue (hs : HasOrder e s) (hf : VanishesBelow 0 f) :
    LieAlgebra.AffineLaurent.logResidue s f = (e : ℂ) * f.coeff 0 := by
  have he : VanishesBelow e (eulerDerivation ℂ s) := fun k hk => by
    show (k : ℂ) * s.coeff k = 0
    rw [hs.1 k hk, mul_zero]
  have hone : s.coeff e * s⁻¹.coeff (-e) = 1 := by
    rw [← hs.1.coeff_mul hs.inv.1, mul_inv_cancel₀ hs.ne_zero]
    simp
  rw [logResidue_apply,
    show (0 : ℤ) = 0 + (e + -e) by ring, hf.coeff_mul (he.mul hs.inv.1), he.coeff_mul hs.inv.1,
    show (eulerDerivation ℂ s).coeff e = (e : ℂ) * s.coeff e from rfl, mul_assoc (e : ℂ), hone]
  ring_nf

end HasOrder

end CFT.Propagation

end
