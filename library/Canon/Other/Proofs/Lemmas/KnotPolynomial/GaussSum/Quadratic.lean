import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Group.AddChar
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gauss sums of quadratic functions over a prime field

The squared modulus of the sum of `exp (2πi Q(x) / p)` over a finite group is the order of the
group times that of the radical of the bilinear form of `Q`.
-/

noncomputable section

open Finset

namespace Canon

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V]

/-- The values of the standard character at opposite elements are conjugate. -/
theorem stdAddChar_conj (x : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    ← Circle.coe_inv_eq_conj]

/-- The standard character of a sum is a product. -/
theorem stdAddChar_sum {ι : Type*} (t : Finset ι) (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ t, f i) = ∏ i ∈ t, (ZMod.stdAddChar (f i) : ℂ) :=
  map_prod (ZMod.stdAddChar : AddChar (ZMod p) ℂ).toMonoidHom
    (fun i => Multiplicative.ofAdd (f i)) t

/-- The squared modulus of a quadratic Gauss sum. -/
theorem normSq_sum_stdAddChar (hp : p ≠ 2) (Q : V → ZMod p) (B : V → V →+ ZMod p)
    (hB : ∀ x y, Q (x + y) = Q x + Q y + B y x) (hQ : ∀ x, B x x = 2 * Q x) :
    Complex.normSq (∑ x, ZMod.stdAddChar (Q x)) =
      Fintype.card V * Nat.card {y // ∀ x, B y x = 0} := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have inner : ∀ y, ∑ x, ZMod.stdAddChar (Q (y + x)) * starRingEnd ℂ (ZMod.stdAddChar (Q x)) =
      if ∀ x, B y x = 0 then (Fintype.card V : ℂ) else 0 := by
    intro y
    have e : ∀ x, ZMod.stdAddChar (Q (y + x)) * starRingEnd ℂ (ZMod.stdAddChar (Q x)) =
        ZMod.stdAddChar (Q y) * (ZMod.stdAddChar.compAddMonoidHom (B y)) x := fun x => by
      rw [stdAddChar_conj, ← AddChar.map_add_eq_mul, AddChar.compAddMonoidHom_apply,
        ← AddChar.map_add_eq_mul, add_comm y x, hB]
      congr 1
      ring
    rw [sum_congr rfl fun x _ => e x, ← mul_sum]
    split_ifs with h
    · have hy : Q y = 0 := by simpa [h y, h2] using hQ y
      simp [hy, h]
    · push Not at h
      obtain ⟨x, hx⟩ := h
      rw [AddChar.sum_eq_zero_of_ne_one (AddChar.ne_one_iff.2 ⟨x, fun e => hx ?_⟩), mul_zero]
      rw [AddChar.compAddMonoidHom_apply] at e
      exact ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm)
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, map_sum, sum_mul_sum, sum_comm]
  calc ∑ x', ∑ x, ZMod.stdAddChar (Q x) * starRingEnd ℂ (ZMod.stdAddChar (Q x'))
      = ∑ x', ∑ y, ZMod.stdAddChar (Q (y + x')) * starRingEnd ℂ (ZMod.stdAddChar (Q x')) :=
        sum_congr rfl fun x' _ => (Equiv.sum_comp (Equiv.addRight x') _).symm
    _ = _ := by
        rw [sum_comm, sum_congr rfl fun y _ => inner y, ← sum_filter, sum_const,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        simp [mul_comm]

end Canon
