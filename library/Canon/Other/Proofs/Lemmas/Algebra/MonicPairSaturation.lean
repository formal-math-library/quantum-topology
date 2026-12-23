import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Divisibility.Units
import Mathlib.RingTheory.Ideal.Span

/-!
# Saturation of the ideal of two polynomials, the first one monic

If the ideal of `p` and `q` in `R[X]`, with `p` monic, contains the constant `r`, it is saturated
with respect to every constant relatively prime to `r`. Modulo a linear polynomial, a power of
its leading coefficient times any polynomial is a constant.

## Main results

* `Polynomial.mem_span_pair_of_C_mul_mem`
* `Polynomial.exists_dvd_C_pow_mul_sub_C`
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If `r` lies in the ideal of a monic `p` and of `q`, a non-zero constant relatively prime to
`r` can be cancelled from an element of this ideal. -/
theorem mem_span_pair_of_C_mul_mem [IsDomain R] [DecompositionMonoid R] {p q g : R[X]}
    (hp : p.Monic) {r t : R} (hr : C r ∈ Ideal.span {p, q}) (ht : t ≠ 0) (hrt : IsRelPrime t r)
    (hg : C t * g ∈ Ideal.span {p, q}) : g ∈ Ideal.span {p, q} := by
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hg
  have hmod : r • (b %ₘ p) = t • ((d * g) %ₘ p) := by
    rw [← smul_modByMonic, ← smul_modByMonic, smul_eq_C_mul, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hp ⟨c * b - d * a, by linear_combination -b * hcd + d * hab⟩
  obtain ⟨b', hb'⟩ : C t ∣ b %ₘ p := C_dvd_iff_dvd_coeff _ _ |>.2 fun i => by
    refine hrt.dvd_of_dvd_mul_left ⟨((d * g) %ₘ p).coeff i, ?_⟩
    simpa using congrArg (fun f => f.coeff i) hmod
  have hdiv := modByMonic_add_div b p
  have hz : t • ((g - b' * q) %ₘ p) = 0 := by
    rw [← smul_modByMonic, smul_eq_C_mul, modByMonic_eq_zero_iff_dvd hp]
    exact ⟨a + (b /ₘ p) * q, by linear_combination -hab - q * hdiv + q * hb'⟩
  obtain ⟨e, he⟩ := (modByMonic_eq_zero_iff_dvd hp).1 ((smul_eq_zero.1 hz).resolve_left ht)
  exact Ideal.mem_span_pair.2 ⟨e, b', by linear_combination -he⟩

/-- Modulo `C a * X + C b`, a power of `a` times a polynomial is a constant. -/
theorem exists_dvd_C_pow_mul_sub_C (a b : R) (g : R[X]) :
    ∃ (k : ℕ) (h : R), C a * X + C b ∣ C (a ^ k) * g - C h := by
  induction g using Polynomial.induction_on' with
  | monomial n c =>
    refine ⟨n, (-b) ^ n * c, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, C_pow, C_neg,
      show C a ^ n * (C c * X ^ n) - (-C b) ^ n * C c =
        C c * ((C a * X) ^ n - (-C b) ^ n) by ring]
    exact dvd_mul_of_dvd_right (by simpa using sub_dvd_pow_sub_pow (C a * X) (-C b) n) _
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨k₁, c₁, e₁⟩ := h₁
    obtain ⟨k₂, c₂, e₂⟩ := h₂
    refine ⟨k₁ + k₂, a ^ k₂ * c₁ + a ^ k₁ * c₂, ?_⟩
    rw [show C (a ^ (k₁ + k₂)) * (g₁ + g₂) - C (a ^ k₂ * c₁ + a ^ k₁ * c₂) =
      C (a ^ k₂) * (C (a ^ k₁) * g₁ - C c₁) +
        C (a ^ k₁) * (C (a ^ k₂) * g₂ - C c₂) by
        simp only [C_add, C_mul, pow_add]; ring]
    exact dvd_add (dvd_mul_of_dvd_right e₁ _) (dvd_mul_of_dvd_right e₂ _)

end Polynomial
