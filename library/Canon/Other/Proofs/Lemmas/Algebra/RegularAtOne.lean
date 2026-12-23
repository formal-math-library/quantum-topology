import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Ideal

/-!
# Rational functions regular at one

The local ring of `ℚ(s)` at `s = 1`: the quotients of polynomials whose denominator does not
vanish at one. It is a principal ideal domain with field of fractions `ℚ(s)`, it contains the
values of Laurent polynomials at powers of `s`, and a polynomial divisible there by a power of
`s - 1` is divisible by it as a polynomial.
-/

noncomputable section

open Polynomial

namespace Canon

/-- The polynomials that do not vanish at one. -/
def nonvanishingAtOne : Submonoid ℚ[X] where
  carrier := {p | p.eval 1 ≠ 0}
  mul_mem' {p q} hp hq := by simpa using mul_ne_zero hp hq
  one_mem' := by simp

lemma nonvanishingAtOne_le : nonvanishingAtOne ≤ nonZeroDivisors ℚ[X] := fun p hp =>
  mem_nonZeroDivisors_of_ne_zero fun h => hp (by simp [h])

/-- The rational functions regular at one. -/
def regularAtOne : Subalgebra ℚ[X] (RatFunc ℚ) :=
  Localization.subalgebra.ofField (RatFunc ℚ) nonvanishingAtOne nonvanishingAtOne_le

namespace regularAtOne

instance : IsLocalization nonvanishingAtOne regularAtOne :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing regularAtOne (RatFunc ℚ) :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsPrincipalIdealRing regularAtOne where
  principal J := by
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (J.under ℚ[X])
    exact ⟨algebraMap ℚ[X] regularAtOne a, by
      rw [← IsLocalization.map_under nonvanishingAtOne regularAtOne J, ha]
      exact Ideal.map_span _ {a} |>.trans (by rw [Set.image_singleton])⟩

lemma mem_iff {x : RatFunc ℚ} : x ∈ regularAtOne ↔
    ∃ p q : ℚ[X], q.eval 1 ≠ 0 ∧
      x = algebraMap ℚ[X] (RatFunc ℚ) p * (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹ :=
  ⟨fun ⟨p, q, hq, h⟩ => ⟨p, q, hq, h⟩, fun ⟨p, q, hq, h⟩ => ⟨p, q, hq, h⟩⟩

lemma X_mem : (RatFunc.X : RatFunc ℚ) ∈ regularAtOne :=
  mem_iff.2 ⟨X, 1, by simp, by simp⟩

lemma inv_X_mem : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ regularAtOne :=
  mem_iff.2 ⟨1, X, by simp, by simp⟩

lemma C_mem (c : ℚ) : (RatFunc.C c : RatFunc ℚ) ∈ regularAtOne :=
  mem_iff.2 ⟨Polynomial.C c, 1, by simp, by simp⟩

lemma zpow_qVar_mem : ∀ n : ℤ, ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ regularAtOne
  | (n : ℕ) => by simpa using pow_mem X_mem n
  | .negSucc n => by simpa [zpow_negSucc, ← inv_pow] using pow_mem inv_X_mem (n + 1)

lemma eval₂_C_mem (n : ℤ) (c : LaurentPolynomial ℚ) :
    LaurentPolynomial.eval₂ RatFunc.C (qVar ^ n) c ∈ regularAtOne := by
  induction c using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | C_mul_T j a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, ← zpow_mul]
    exact mul_mem (C_mem a) (zpow_qVar_mem _)

/-- The element `s - 1`. -/
def uniformizer : RatFunc ℚ := RatFunc.X - 1

lemma uniformizer_ne_zero : uniformizer ≠ 0 := by
  rw [uniformizer, sub_ne_zero, ← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))]
  exact fun h => by simpa using congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h)

lemma uniformizer_mem : uniformizer ∈ regularAtOne := sub_mem X_mem (one_mem _)

/-- An element regular at one which vanishes there is a multiple of `s - 1`. -/
lemma exists_eq_uniformizer_mul {p q : ℚ[X]} (hq : q.eval 1 ≠ 0) (hp : p.eval 1 = 0) :
    ∃ y ∈ regularAtOne,
      algebraMap ℚ[X] (RatFunc ℚ) p * (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹ = uniformizer * y := by
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hp
  refine ⟨_, mem_iff.2 ⟨r, q, hq, rfl⟩, ?_⟩
  simp [uniformizer, mul_assoc]

/-- A power of `s` is one up to a multiple of `s - 1`. -/
lemma zpow_qVar_sub_one (n : ℤ) : ∃ y ∈ regularAtOne,
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) - 1 = uniformizer * y := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · obtain ⟨y, hy, e⟩ := exists_eq_uniformizer_mul (p := X ^ k - 1) (q := 1) (by simp) (by simp)
    exact ⟨y, hy, e ▸ by simp⟩
  · obtain ⟨y, hy, e⟩ := exists_eq_uniformizer_mul (p := 1 - X ^ k) (q := X ^ k) (by simp) (by simp)
    refine ⟨y, hy, e ▸ ?_⟩
    simp [zpow_neg, sub_mul, mul_inv_cancel₀
      (pow_ne_zero k (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0))]

/-- A polynomial that is a multiple of `(s - 1) ^ m` in the local ring is one as a polynomial. -/
lemma pow_dvd_of_eq {p : ℚ[X]} {m : ℕ} {y : RatFunc ℚ} (hy : y ∈ regularAtOne)
    (h : algebraMap ℚ[X] (RatFunc ℚ) p = uniformizer ^ m * y) : (X - 1) ^ m ∣ p := by
  obtain ⟨a, q, hq, rfl⟩ := mem_iff.1 hy
  have hq0 : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 fun e => hq (by simp [e])
  have e : p * q = (X - 1) ^ m * a := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, h, mul_assoc, mul_assoc, inv_mul_cancel₀ hq0]
    simp [uniformizer]
  have hd : (X - Polynomial.C (1 : ℚ)) ^ m ∣ p * q := by simp [e]
  have hn : ¬ (X - Polynomial.C (1 : ℚ)) ∣ q := by rwa [dvd_iff_isRoot]
  simpa using (prime_X_sub_C (1 : ℚ)).pow_dvd_of_dvd_mul_right m hn hd

end regularAtOne

end Canon

end
