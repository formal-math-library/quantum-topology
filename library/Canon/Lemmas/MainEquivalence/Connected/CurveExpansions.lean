/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LoopAtlas.Discs
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.ClassGroup

/-!
# Expansions of the functions of an affine curve at all its points

A smooth affine curve over an algebraically closed field has an expansion at each of its points.
These approximate all power series at finitely many points and see divisibility. As ideal classes
are divisible, there is a function whose orders are divisible by a given number, but for the order
one at a given point.

## Main results

* `MainEquivalence.exists_forall_pow_dvd_sub`
* `MainEquivalence.pow_dvd_of_forall_dvd`
* `MainEquivalence.exists_map_eq_pow_mul`
-/

open IsDedekindDomain
open scoped PowerSeries WithZero nonZeroDivisors

universe u

namespace MainEquivalence

variable {k A : Type u} [Field k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  {φ : HeightOneSpectrum A → (A →ₐ[k] k⟦X⟧)}
  (hφ : ∀ v (n : ℕ) a, PowerSeries.X ^ n ∣ φ v a ↔ a ∈ v.asIdeal ^ n)

include hφ

/-- The expansions at finitely many points approximate all power series. -/
theorem exists_forall_pow_dvd_sub {S : Set (HeightOneSpectrum A)} (hS : S.Finite)
    (f : HeightOneSpectrum A → k⟦X⟧) (n : ℕ) : ∃ a, ∀ v ∈ S, PowerSeries.X ^ n ∣ φ v a - f v := by
  choose a ha using fun v ↦ exists_pow_dvd_sub (hφ v) (f v) n
  obtain ⟨c, hc⟩ := exists_forall_sub_mem_ideal (s := hS.toFinset)
    HeightOneSpectrum.asIdeal (fun _ ↦ n) (fun v _ ↦ v.prime)
    (fun v _ w _ h h' ↦ h (HeightOneSpectrum.ext h')) fun v ↦ a v
  refine ⟨c, fun v hv ↦ ?_⟩
  rw [← sub_add_sub_cancel _ (φ v (a v)), ← map_sub]
  exact dvd_add ((hφ _ _ _).2 (hc v (hS.mem_toFinset.2 hv))) (ha v)

/-- Divisibility by a power of `b` is seen by the expansions at the zeros of `b`. -/
theorem pow_dvd_of_forall_dvd {b : A} (hb : b ≠ 0) {a : A} {n : ℕ}
    (h : ∀ v : HeightOneSpectrum A, b ∈ v.asIdeal → φ v b ^ n ∣ φ v a) : b ^ n ∣ a := by
  have h₁ (v : HeightOneSpectrum A) (j : ℕ) (hj : b ^ n ∈ v.asIdeal ^ j) : a ∈ v.asIdeal ^ j := by
    by_cases hv : b ∈ v.asIdeal
    · exact (hφ v j a).1 (((hφ v j _).2 hj).trans (map_pow (φ v) b n ▸ h v hv))
    · obtain rfl : j = 0 := by
        by_contra hj'
        exact hv (v.isPrime.mem_of_pow_mem n (Ideal.pow_le_self hj' hj))
      simp
  have h₂ : b ^ n ≠ 0 := pow_ne_zero n hb
  let K := FractionRing A
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
    (algebraMap A K a / algebraMap A K (b ^ n)) fun v ↦ by
      rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, div_le_one₀ (zero_lt_iff.2
          (v.intValuation_ne_zero _ h₂)), v.intValuation_if_neg h₂,
        v.intValuation_le_pow_iff_mem]
      exact h₁ v _ ((v.intValuation_le_pow_iff_mem _ _).1 (v.intValuation_if_neg h₂).le)
  refine ⟨c, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hc, mul_div_cancel₀]
  simpa using h₂

/-- The expansions are injective. -/
theorem map_ne_zero_of_expansion (v : HeightOneSpectrum A) {b : A} (hb : b ≠ 0) : φ v b ≠ 0 := by
  intro h
  refine hb ?_
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain v.asIdeal v.isPrime.ne_top,
    Ideal.mem_iInf]
  exact fun n ↦ (hφ v n b).1 (h ▸ dvd_zero _)

/-- **A function with given orders modulo `n`**: one at `v` and zero at all other points. -/
theorem exists_map_eq_pow_mul [DecidableEq (HeightOneSpectrum A)] [IsAlgClosed k]
    [Algebra.FiniteType k A] {n : ℕ} (hn : (n : k) ≠ 0) (v : HeightOneSpectrum A) :
    ∃ z : A, z ≠ 0 ∧ ∀ w, ∃ (l : ℕ) (u : k⟦X⟧ˣ),
      φ w z = (PowerSeries.X : k⟦X⟧) ^ ((if w = v then 1 else 0) + n * l) * u := by
  have hv0 : v.asIdeal ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨e, he⟩ := StatementNotions.CurveField.Divisible.exists_pow_eq_classGroup k hn
    (ClassGroup.mk0 ⟨v.asIdeal, hv0⟩)⁻¹
  obtain ⟨⟨J, hJ⟩, rfl⟩ := ClassGroup.mk0_surjective e
  have hJ0 : J ≠ 0 := nonZeroDivisors.ne_zero hJ
  have h1 : ClassGroup.mk0 (⟨v.asIdeal, hv0⟩ * ⟨J, hJ⟩ ^ n) = 1 := by
    rw [map_mul, map_pow, he, mul_inv_cancel]
  obtain ⟨z, hz⟩ := (ClassGroup.mk0_eq_one_iff (mul_mem hv0 (pow_mem hJ n))).1 h1
  replace hz : v.asIdeal * J ^ n = Ideal.span {z} := hz
  have hz0 : z ≠ 0 := fun h ↦ mul_ne_zero v.ne_bot (pow_ne_zero n hJ0) (by simpa [h] using hz)
  refine ⟨z, hz0, fun w ↦ ?_⟩
  have hdvd (m : ℕ) : PowerSeries.X ^ m ∣ φ w z ↔ w.asIdeal ^ m ∣ v.asIdeal * J ^ n := by
    rw [hφ, hz, Ideal.dvd_span_singleton]
  have hfin : FiniteMultiplicity w.asIdeal (v.asIdeal * J ^ n) :=
    .of_prime_left w.prime (mul_ne_zero v.ne_bot (pow_ne_zero n hJ0))
  have h2 : multiplicity w.asIdeal v.asIdeal = if w = v then 1 else 0 := by
    split_ifs with h
    · rw [h, multiplicity_self]
    · refine multiplicity_eq_zero.2 fun h' ↦ h (HeightOneSpectrum.ext ?_)
      exact (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.1 h')).symm
  have h3 : multiplicity w.asIdeal (v.asIdeal * J ^ n) =
      (if w = v then 1 else 0) + n * multiplicity w.asIdeal J := by
    rw [multiplicity_mul w.prime hfin,
      (FiniteMultiplicity.of_prime_left w.prime hJ0).multiplicity_pow w.prime, h2]
  obtain ⟨c, hc⟩ := (hdvd _).2 (pow_multiplicity_dvd w.asIdeal (v.asIdeal * J ^ n))
  have hc0 : IsUnit c := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h
    refine hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ((hdvd _).1 ?_)
    rw [hc, pow_succ]
    exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 h)
  exact ⟨multiplicity w.asIdeal J, hc0.unit, by rw [← h3, hc, hc0.unit_spec]⟩

end MainEquivalence
