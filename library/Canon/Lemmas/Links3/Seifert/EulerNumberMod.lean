/-
The Euler number of a Seifert fibration modulo a number.
-/
import Canon.Published3.Seifert.ExceptionalFibre
import Mathlib.Tactic.LinearCombination

/-!
# The Euler number modulo `N`

If `N` is prime to the multiplicities `α_i` of the exceptional fibres, the Euler number modulo `N`
can be computed in `ℤ/N` from the fractions `β_i / α_i`.

## Main results

* `Published3.Seifert.eulerNumberMod_mul_eq`: the Euler number modulo `N` is the reduction of the
  rational one.
* `Published3.Seifert.eulerNumberMod_eq`: the formula in `ℤ/N`.
-/

namespace Published3.Seifert

variable {N : ℕ} {I : Manifold3.SeifertSymbol}

/-- If the rational Euler number is `m / d`, then `d` times the Euler number modulo `N` is `m`. -/
theorem eulerNumberMod_mul_eq (hN : (symbolEulerNumber I).den.Coprime N) {m d : ℤ}
    (h : symbolEulerNumber I * d = m) : eulerNumberMod N I * d = m := by
  have h1 : (symbolEulerNumber I).num * d = m * (symbolEulerNumber I).den := by
    have h2 := Rat.num_div_den (symbolEulerNumber I)
    rw [← h2, div_mul_eq_mul_div,
      div_eq_iff (Nat.cast_ne_zero.2 (symbolEulerNumber I).den_ne_zero)] at h
    exact_mod_cast h
  have h2 := congrArg (Int.cast : ℤ → ZMod N) h1
  push_cast at h2
  rw [eulerNumberMod, mul_right_comm, h2, mul_assoc, ZMod.coe_mul_inv_eq_one _ hN, mul_one]

/-- The sum of the fractions `β / α` has the same numerator over a common denominator in the
rational numbers and in `ℤ/N`. -/
theorem exists_common_denominator (hN1 : N ≠ 1) (P : Multiset (ℕ × ℤ))
    (hN : ∀ p ∈ P, p.1.Coprime N) : ∃ (d : ℕ) (s : ℤ), d.Coprime N ∧
      (d : ℚ) * (P.map fun p => (p.2 : ℚ) / p.1).sum = s ∧
        (d : ZMod N) * (P.map fun p => (p.2 : ZMod N) * (p.1 : ZMod N)⁻¹).sum = s := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | cons p P ih =>
    obtain ⟨d, s, hd, hs, hs'⟩ := ih fun q hq => hN q (Multiset.mem_cons_of_mem hq)
    have h := hN p (Multiset.mem_cons_self _ _)
    have h1 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hN1 (by
      rwa [h0, Nat.coprime_zero_left] at h)
    refine ⟨p.1 * d, d * p.2 + p.1 * s, h.mul_left hd, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.sum_cons]
      push_cast
      rw [← hs]
      field_simp
    · rw [Multiset.map_cons, Multiset.sum_cons]
      push_cast
      rw [← hs']
      linear_combination (d : ZMod N) * p.2 * ZMod.coe_mul_inv_eq_one p.1 h

/-- The Euler number modulo `N`, computed in `ℤ/N`. -/
theorem eulerNumberMod_eq (hN : ∀ p ∈ I.pairs, p.1.Coprime N) : eulerNumberMod N I =
    -(I.b + (I.pairs.map fun p => (p.2 : ZMod N) * (p.1 : ZMod N)⁻¹).sum) := by
  rcases eq_or_ne N 1 with rfl | hN1
  · exact Subsingleton.elim _ _
  obtain ⟨d, s, hd, hs, hs'⟩ := exists_common_denominator hN1 I.pairs hN
  have h1 : symbolEulerNumber I * (d : ℤ) = (-(I.b * d + s) : ℤ) := by
    push_cast
    rw [← hs, symbolEulerNumber]
    ring
  have h0 : ((d : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast fun h0 : d = 0 => hN1 (by rwa [h0, Nat.coprime_zero_left] at hd)
  have h2 : (symbolEulerNumber I).den ∣ d := by
    have h3 := Rat.den_dvd (-(I.b * d + s)) d
    rw [Rat.divInt_eq_div, ← h1, mul_div_cancel_right₀ _ h0] at h3
    exact_mod_cast h3
  refine ((ZMod.isUnit_iff_coprime _ _).2 hd).mul_right_cancel ?_
  have h3 := eulerNumberMod_mul_eq (hd.coprime_dvd_left h2) h1
  push_cast at h3
  rw [h3, ← hs']
  ring

end Published3.Seifert
