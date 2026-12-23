import Canon.Other.Proofs.FiniteType.HorizontalChord
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Gaudin elements

For an infinitesimal braid family `T` and distinct numbers `z a` the elements
`∑ b, T a b / (z a - z b)` commute with one another; hence so do all values of the
Knizhnik–Zamolodchikov form `∑_{a < b} T a b d log (z a - z b)` at one point.
-/

noncomputable section

namespace Canon.Kontsevich

open Finset

variable {N : ℕ} {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The element `∑ b ∈ S, (z a - z b)⁻¹ • T a b`. -/
def gaudin (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (z : Fin N → ℂ) (a : Fin N) : 𝔸 :=
  ∑ b ∈ S, (z a - z b)⁻¹ • T a b

/-- The value `∑_{a < b} (x a - x b) / (z a - z b) • T a b` of the KZ form at `z` on the tangent
vector `x`, for a symmetric family `T`, written as a combination of Gaudin elements. -/
def kzForm (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (z x : Fin N → ℂ) : 𝔸 :=
  ∑ a ∈ S, x a • gaudin T S z a

variable {T : Fin N → Fin N → 𝔸} {S : Finset (Fin N)} {z : Fin N → ℂ}

/-- The commutator of the KZ elements at `p` and `q` in the terms through a third point. -/
theorem gaudin_triple (hT : IsInfinitesimalBraidFamily T) (hz : Set.InjOn z S) {p q b : Fin N}
    (hp : p ∈ S) (hq : q ∈ S) (hb : b ∈ S) (hpq : p ≠ q) (hpb : p ≠ b) (hqb : q ≠ b) :
    ((z p - z q)⁻¹ * (z q - z b)⁻¹) • (T p q * T q b - T q b * T p q) +
      ((z p - z b)⁻¹ * (z q - z p)⁻¹) • (T p b * T q p - T q p * T p b) +
      ((z p - z b)⁻¹ * (z q - z b)⁻¹) • (T p b * T q b - T q b * T p b) = 0 := by
  set X := T p q * T q b - T q b * T p q
  have h1 : T p b * T p q - T p q * T p b = X := by
    have := (hT.fourTerm hpq hpb hqb).eq
    simp only [mul_add, add_mul] at this
    rw [sub_eq_sub_iff_add_eq_add, add_comm (T p q * T q b)]
    exact this.symm
  have h2 : T p b * T q b - T q b * T p b = -X := by
    have := (hT.fourTerm hpb hpq hqb.symm).eq
    simp only [mul_add, add_mul, hT.symm b q] at this
    rw [← h1, neg_sub, sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans this
  rw [hT.symm q p, h1, h2, smul_neg, ← sub_eq_add_neg, ← add_smul, ← sub_smul]
  have e1 : z p - z q ≠ 0 := sub_ne_zero.2 fun h => hpq (hz hp hq h)
  have e2 : z p - z b ≠ 0 := sub_ne_zero.2 fun h => hpb (hz hp hb h)
  have e3 : z q - z b ≠ 0 := sub_ne_zero.2 fun h => hqb (hz hq hb h)
  have e : (z p - z q)⁻¹ * (z q - z b)⁻¹ + (z p - z b)⁻¹ * (z q - z p)⁻¹ -
      (z p - z b)⁻¹ * (z q - z b)⁻¹ = 0 := by
    rw [← neg_sub (z p) (z q), inv_neg]
    field_simp
    ring
  rw [e, zero_smul]

/-- The Gaudin elements of distinct points commute. -/
theorem gaudin_commute (hT : IsInfinitesimalBraidFamily T) (hz : Set.InjOn z S) {p q : Fin N}
    (hp : p ∈ S) (hq : q ∈ S) : Commute (gaudin T S z p) (gaudin T S z q) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact Commute.refl _
  set R := (S.erase p).erase q
  have hR : ∀ {b}, b ∈ R → b ∈ S ∧ p ≠ b ∧ q ≠ b := fun {b} hb => by
    simp only [R, mem_erase] at hb
    exact ⟨hb.2.2, hb.2.1.symm, hb.1.symm⟩
  have hsum : ∀ {a c : Fin N}, a ∈ S → c ∈ S → a ≠ c → (S.erase a).erase c = R →
      gaudin T S z a = (z a - z c)⁻¹ • T a c + ∑ b ∈ R, (z a - z b)⁻¹ • T a b := by
    intro a c ha hc hac hR'
    rw [gaudin, ← add_sum_erase _ _ ha, hT.diag, smul_zero, zero_add, ← hR',
      add_sum_erase _ (fun b => (z a - z b)⁻¹ • T a b) (mem_erase.2 ⟨hac.symm, hc⟩)]
  rw [hsum hp hq hpq rfl, hsum hq hp hpq.symm (erase_right_comm ..)]
  set u := fun b => (z p - z b)⁻¹ • T p b
  set v := fun b => (z q - z b)⁻¹ • T q b
  have hcross : (∑ b ∈ R, u b) * (∑ b ∈ R, v b) - (∑ b ∈ R, v b) * (∑ b ∈ R, u b) =
      ∑ b ∈ R, (u b * v b - v b * u b) := by
    rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun b c => v b * u c), ← sum_sub_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_sub_distrib]
    refine sum_eq_single b (fun c hc hcb => sub_eq_zero.2 ?_) fun h => absurd hb h
    exact (((hT.disjoint (hR hb).2.1 (hR hc).2.2 hpq (hR hc).2.1 (hR hb).2.2.symm
      hcb.symm).smul_left _).smul_right _).eq
  have hpp : Commute (T p q) (T q p) := by rw [hT.symm q p]
  rw [commute_iff_eq, ← sub_eq_zero]
  simp only [add_mul, mul_add]
  set w := (z p - z q)⁻¹ • T p q
  set w' := (z q - z p)⁻¹ • T q p
  have hww : w * w' = w' * w := ((hpp.smul_left _).smul_right _).eq
  calc _ = (∑ b ∈ R, (w * v b - v b * w)) + (∑ b ∈ R, (u b * w' - w' * u b)) +
        ∑ b ∈ R, (u b * v b - v b * u b) := by
        rw [← hcross]
        simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hww]
        abel
    _ = 0 := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_eq_zero fun b hb => ?_
        have := gaudin_triple hT hz hp hq (hR hb).1 hpq (hR hb).2.1 (hR hb).2.2
        simp only [w, w', u, v, smul_mul_smul_comm, smul_sub] at this ⊢
        rw [← this, mul_comm (z q - z b)⁻¹ (z p - z q)⁻¹, mul_comm (z q - z p)⁻¹ (z p - z b)⁻¹,
          mul_comm (z q - z b)⁻¹ (z p - z b)⁻¹]

/-- The values of the KZ form at one point commute. -/
theorem kzForm_commute (hT : IsInfinitesimalBraidFamily T) (hz : Set.InjOn z S)
    (x y : Fin N → ℂ) : Commute (kzForm T S z x) (kzForm T S z y) :=
  .sum_left _ _ _ fun _a ha => .sum_right _ _ _ fun _b hb =>
    ((gaudin_commute hT hz ha hb).smul_left _).smul_right _

end Canon.Kontsevich
