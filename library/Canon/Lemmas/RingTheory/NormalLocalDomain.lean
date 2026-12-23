/-
Normal local rings are domains.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Normal local rings are domains

A reduced Noetherian local ring that is integrally closed in its total ring of fractions is a
domain: with two minimal prime ideals the total ring of fractions would have an idempotent other
than `0` and `1`, which is integral.

## Main results

* `IsIntegrallyClosed.isDomain_of_isLocalRing`
-/

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R]

/-- In a reduced ring an element of every minimal prime ideal is zero. -/
private theorem eq_zero_of_forall_mem_minimalPrimes [IsReduced R] {x : R}
    (h : ∀ p ∈ minimalPrimes R, x ∈ p) : x = 0 := by
  have hx : x ∈ sInf (minimalPrimes R) := Ideal.mem_sInf.2 fun {p} hp => h p hp
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hx
  obtain ⟨n, hn⟩ := hx
  exact eq_zero_of_pow_eq_zero hn

/-- In a reduced ring an element outside every minimal prime ideal is no zero divisor. -/
private theorem mem_nonZeroDivisors_of_notMem_minimalPrimes [IsReduced R] {x : R}
    (h : ∀ p ∈ minimalPrimes R, x ∉ p) : x ∈ R⁰ :=
  mem_nonZeroDivisors_iff_right.2 fun _ hy => eq_zero_of_forall_mem_minimalPrimes fun p hp =>
    ((Ideal.IsMinimalPrime.isPrime hp).mem_or_mem (hy ▸ p.zero_mem)).resolve_right (h p hp)

variable (R) in
/-- A reduced Noetherian local ring that is integrally closed in its total ring of fractions is a
domain. -/
theorem IsIntegrallyClosed.isDomain_of_isLocalRing [IsLocalRing R] [IsNoetherianRing R]
    [IsReduced R] [IsIntegrallyClosed R] : IsDomain R := by
  classical
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R))
    (J := IsLocalRing.maximalIdeal R) bot_le
  have hpp := Ideal.IsMinimalPrime.isPrime hp
  let S := (minimalPrimes.finite_of_isNoetherianRing R).toFinset.erase p
  have hS : ∀ q, q ∈ S ↔ q ≠ p ∧ q ∈ minimalPrimes R := fun q => by simp [S]
  have hmin : ∀ {q q' : Ideal R}, q ∈ minimalPrimes R → q' ∈ minimalPrimes R → q ≤ q' → q = q' :=
    fun hq hq' h => le_antisymm h (hq'.2 hq.1 h)
  obtain ⟨a, ha, hap⟩ : ∃ a ∈ S.inf id, a ∉ p := by
    by_contra! h
    obtain ⟨q, hq, hqp⟩ := hpp.inf_le'.1 (show S.inf id ≤ p from h)
    exact ((hS q).1 hq).1 (hmin ((hS q).1 hq).2 hp hqp)
  obtain ⟨b, hb, hbS⟩ : ∃ b ∈ p, ∀ q ∈ S, b ∉ q := by
    by_contra! h
    obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime (s := S) (f := id) p p
      (fun q hq _ _ => Ideal.IsMinimalPrime.isPrime ((hS q).1 hq).2)).1
        (fun x hx => by simpa using h x hx)
    exact ((hS q).1 hq).1 (hmin hp ((hS q).1 hq).2 hpq).symm
  have haS : ∀ q ∈ S, a ∈ q := fun q hq => Finset.inf_le (f := id) hq ha
  have hab : a * b = 0 := eq_zero_of_forall_mem_minimalPrimes fun q hq => by
    by_cases h : q = p
    · exact h ▸ p.mul_mem_left a hb
    · exact q.mul_mem_right b (haS q ((hS q).2 ⟨h, hq⟩))
  have hreg : a + b ∈ R⁰ := mem_nonZeroDivisors_of_notMem_minimalPrimes fun q hq hq' => by
    by_cases h : q = p
    · subst h
      exact hap ((q.add_mem_iff_left hb).1 hq')
    · have hqS := (hS q).2 ⟨h, hq⟩
      exact hbS q hqS ((q.add_mem_iff_right (haS q hqS)).1 hq')
  -- the quotient `a / (a + b)` is idempotent
  let K := FractionRing R
  let e : K := IsLocalization.mk' K a ⟨a + b, hreg⟩
  have hspec : e * algebraMap R K (a + b) = algebraMap R K a := IsLocalization.mk'_spec K a _
  have hunit : IsUnit (algebraMap R K (a + b)) := IsLocalization.map_units K ⟨a + b, hreg⟩
  have he : e * e = e := by
    refine hunit.mul_right_cancel (hunit.mul_right_cancel ?_)
    calc e * e * algebraMap R K (a + b) * algebraMap R K (a + b)
        = e * algebraMap R K (a + b) * (e * algebraMap R K (a + b)) := by ring
      _ = algebraMap R K (a * (a + b)) := by
        rw [hspec, ← map_mul, mul_add, hab, add_zero]
      _ = e * algebraMap R K (a + b) * algebraMap R K (a + b) := by rw [hspec, map_mul]
  obtain ⟨r, hr⟩ : ∃ r, algebraMap R K r = e := by
    refine (isIntegrallyClosed_iff K).1 inferInstance ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by simp)
    · simp [pow_two, he]
  have hrr : r * r = r := IsFractionRing.injective R K (by rw [map_mul, hr, he])
  have hra : r * (a + b) = a := IsFractionRing.injective R K (by rw [map_mul, hr, hspec])
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h | h
  · obtain rfl : r = 1 := h.mul_left_cancel (by rw [hrr, mul_one])
    have hb0 : b = 0 := by simpa using hra
    have hbot : p = ⊥ := (Submodule.eq_bot_iff p).2 fun x hx =>
      eq_zero_of_forall_mem_minimalPrimes fun q hq => by
        by_cases hqp : q = p
        · exact hqp ▸ hx
        · exact absurd (hb0 ▸ q.zero_mem) (hbS q ((hS q).2 ⟨hqp, hq⟩))
    subst hbot
    exact IsDomain.of_bot_isPrime R
  · obtain rfl : r = 0 := h.mul_left_cancel (by rw [sub_mul, hrr, one_mul, sub_self, mul_zero])
    exact absurd (by rw [← hra, zero_mul]; exact p.zero_mem) hap
