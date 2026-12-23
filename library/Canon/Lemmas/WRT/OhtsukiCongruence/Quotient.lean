/-
Congruences of a quotient of normalised sums.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.ExpTransform
import Canon.Lemmas.WRT.OhtsukiCongruence.Inverse

/-!
# The series of a quotient

A number that is at large primes the quotient of a sum by a product of sums, each congruent to a
series, the divisors with constant terms, is congruent to the quotient of the series.

## Main results

* `OhtsukiGauss.exists_congr_quotient`
-/

noncomputable section

open Finset CyclotomicAdic OhtsukiLaplace

namespace OhtsukiGauss

/-- **The quotient of congruent sums.** The quotient series has the congruences of every order of
the quotient, and in `ħ` it is the value `W` when the series of the numerator is `W` times those
of the denominators. -/
theorem exists_congr_quotient {ι : Type*} [Fintype ι] (FL : PowerSeries ℚ)
    (FU : ι → PowerSeries ℚ) (hFU : ∀ i, PowerSeries.constantCoeff (FU i) ≠ 0)
    {W : PowerSeries ℂ}
    (hW : PowerSeries.map (algebraMap ℚ ℂ) (toHbar FL) =
      W * ∏ i, PowerSeries.map (algebraMap ℚ ℂ) (toHbar (FU i)))
    (R : ℕ → ℂ → Prop)
    (hR : ∀ k : ℕ, ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ v, R p v →
      ∃ (a : ℂ) (b : ι → ℂ), v = a / ∏ i, b i ∧
        IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) FL a ∧
        ∀ i, IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) (FU i) (b i)) :
    ∃ x : PowerSeries ℚ,
      (∀ k : ℕ, ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ v, R p v →
        IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) (k + 1) x v) ∧
      PowerSeries.map (algebraMap ℚ ℂ) (toHbar x) = W := by
  set G := ∏ i, FU i with hG
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := by
    rw [hG, map_prod]
    exact prod_ne_zero_iff.2 fun i _ => hFU i
  refine ⟨FL * G⁻¹, fun k => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hR k
    refine ⟨P + (PowerSeries.constantCoeff G).num.natAbs, fun p _ hp v hv => ?_⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := hP p (by omega) v hv
    obtain ⟨-, hinv⟩ := (isCongr_prod univ FU b fun i _ => hb i).inv_of_constantCoeff
      (Complex.isPrimitiveRoot_exp p (Nat.Prime.ne_zero Fact.out)) k.succ_pos fun hd => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 fun h => hG0 (Rat.num_eq_zero.1 h))
          (Int.natCast_dvd.1 hd)
        omega
    rw [div_eq_mul_inv]
    exact ha.mul hinv
  · have h1 : toHbar G * toHbar G⁻¹ = 1 := by
      rw [← map_mul, PowerSeries.mul_inv_cancel _ hG0, map_one]
    rw [map_mul, map_mul, hW, ← map_prod, ← map_prod, ← hG, mul_assoc, ← map_mul, h1, map_one,
      mul_one]

end OhtsukiGauss

end
