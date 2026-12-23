import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# A function with derivative one is not a zero divisor

In a Noetherian ring containing `ℚ`, if an additive map satisfying the Leibniz rule preserves an
ideal `J` and takes `a` to `1` modulo `J`, then `a` is not a zero divisor modulo `J`.

## Main results

* `Ideal.mem_of_mul_mem_of_leibniz`
-/

namespace Ideal

variable {R : Type*} [CommRing R] [Algebra ℚ R] {J : Ideal R} {a : R} (δ : R →+ R)
  (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (hJ : ∀ x ∈ J, δ x ∈ J) (ha : δ a - 1 ∈ J)

include hδ hJ ha

/-- An element killed modulo `J` is divisible by every power. -/
theorem exists_sub_pow_mul_mem {q : R} (hq : a * q ∈ J) : ∀ m : ℕ, ∃ r, q - a ^ m * r ∈ J
  | 0 => ⟨q, by simp⟩
  | m + 1 => by
    obtain ⟨r, hr⟩ := exists_sub_pow_mul_mem hq m
    have h1 : a ^ (m + 1) * r ∈ J := by
      have := sub_mem hq (J.mul_mem_left a hr)
      rwa [← mul_sub, sub_sub_cancel, ← mul_assoc, ← pow_succ'] at this
    have hpow : ∀ i : ℕ, δ (a ^ (i + 1)) - (i + 1 : R) * a ^ i ∈ J := by
      intro i
      induction i with
      | zero => simpa using ha
      | succ i ih =>
        rw [pow_succ a (i + 1), hδ]
        have e : δ (a ^ (i + 1)) * a + a ^ (i + 1) * δ a - (((i + 1 : ℕ) : R) + 1) * a ^ (i + 1) =
            (δ (a ^ (i + 1)) - (i + 1 : R) * a ^ i) * a + a ^ (i + 1) * (δ a - 1) := by
          push_cast
          ring
        rw [e]
        exact add_mem (J.mul_mem_right _ ih) (J.mul_mem_left _ ha)
    have hu : algebraMap ℚ R (1 / (m + 1)) * (m + 1 : R) = 1 := by
      have : ((m + 1 : R)) = algebraMap ℚ R (m + 1) := by simp
      rw [this, ← map_mul, one_div_mul_cancel (Nat.cast_add_one_ne_zero m), map_one]
    refine ⟨-algebraMap ℚ R (1 / (m + 1)) * δ r, ?_⟩
    have e : q - a ^ (m + 1) * (-algebraMap ℚ R (1 / (m + 1)) * δ r) =
        (q - a ^ m * r) + algebraMap ℚ R (1 / (m + 1)) *
          (δ (a ^ (m + 1) * r) - (δ (a ^ (m + 1)) - (m + 1 : R) * a ^ m) * r) +
          (1 - algebraMap ℚ R (1 / (m + 1)) * (m + 1 : R)) * (a ^ m * r) := by
      rw [hδ]
      ring
    rw [e, hu, sub_self, zero_mul, add_zero]
    exact add_mem hr (J.mul_mem_left _ (sub_mem (hJ _ h1) (J.mul_mem_right _ (hpow m))))

/-- **An element with derivative one is not a zero divisor modulo the ideal.** -/
theorem mem_of_mul_mem_of_leibniz [IsNoetherianRing R] {q : R} (hq : a * q ∈ J) : q ∈ J := by
  let π := Ideal.Quotient.mk J
  have hmem : π q ∈ (⨅ i : ℕ, span {π a} ^ i • ⊤ : Submodule (R ⧸ J) (R ⧸ J)) := by
    refine (Submodule.mem_iInf _).2 fun i => ?_
    obtain ⟨r, hr⟩ := exists_sub_pow_mul_mem δ hδ hJ ha hq i
    rw [smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton']
    exact ⟨π r, by rw [← map_pow, ← map_mul, mul_comm]; exact (Quotient.eq.2 hr).symm⟩
  obtain ⟨⟨s, hs⟩, hsq⟩ := (mem_iInf_smul_pow_eq_bot_iff (span {π a}) (π q)).1 hmem
  obtain ⟨t, rfl⟩ := mem_span_singleton'.1 hs
  rw [smul_eq_mul, mul_assoc, ← map_mul, Quotient.eq_zero_iff_mem.2 hq, mul_zero] at hsq
  exact Quotient.eq_zero_iff_mem.1 hsq.symm

end Ideal
