import Canon.NumberTheory.Cyclotomic.Regular
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

open NumberField

/-- A rational prime is not a unit in the ring of integers of a number field `K`: its norm is
`p ^ [K : ℚ]`. -/
theorem NumberField.RingOfIntegers.not_isUnit_natCast_of_prime (K : Type*) [Field K]
    [NumberField K] {p : ℕ} (hp : p.Prime) : ¬ IsUnit (p : 𝓞 K) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ : 𝓞 K →* ℤ)
  rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
    isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at h
  rcases h with h | h <;> [exact hp.one_lt.ne' (by exact_mod_cast h); omega]

set_option backward.isDefEq.respectTransparency false in
/-- `ℤ[ζ_3]` is a principal ideal domain (Mathlib's `three_pid` at `CyclotomicField 3 ℚ`). -/
theorem NumberField.RingOfIntegers.isPrincipalIdealRing_cyclotomicField_three :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) :=
  IsCyclotomicExtension.Rat.three_pid _

set_option backward.isDefEq.respectTransparency false in
/-- `ℤ[ζ_5]` is a principal ideal domain (Mathlib's `five_pid` at `CyclotomicField 5 ℚ`). -/
theorem NumberField.RingOfIntegers.isPrincipalIdealRing_cyclotomicField_five :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 5 ℚ)) :=
  IsCyclotomicExtension.Rat.five_pid _

/-- Test (every prime `p < 37` is regular), instance `p = 3`: `3 ∤ h(ℚ(ζ_3)) = 1`.
Catalogue: nt-def-regular-prime. -/
theorem Nat.isRegularPrime_three : Nat.IsRegularPrime 3 := by
  refine ⟨Nat.prime_three, ?_⟩
  rw [classNumber_eq_one_iff.mpr (RingOfIntegers.isPrincipalIdealRing_cyclotomicField_three)]
  norm_num

/-- Test (every prime `p < 37` is regular), instance `p = 5`: `5 ∤ h(ℚ(ζ_5)) = 1`.
Catalogue: nt-def-regular-prime. -/
theorem Nat.isRegularPrime_five : Nat.IsRegularPrime 5 := by
  refine ⟨Nat.prime_five, ?_⟩
  rw [classNumber_eq_one_iff.mpr (RingOfIntegers.isPrincipalIdealRing_cyclotomicField_five)]
  norm_num

/-- Non-instance: `4` is not a regular prime, although `4 ∤ h(ℚ(ζ_4)) = h(ℚ(i)) = 1`; only
primes are regular.
Catalogue: nt-def-regular-prime. -/
theorem Nat.not_isRegularPrime_four : ¬ Nat.IsRegularPrime 4 := fun h =>
  (by decide : ¬ Nat.Prime 4) h.1

/-- Degenerate case (unit rank `t = 0`): Leopoldt's conjecture holds for every number field of
unit rank `0` and every prime `p`; then `E` is finite, so a unit `≠ 1` is not `≡ 1 mod p^m` for
`m` large.
Catalogue: nt-def-leopoldt-s-conjecture. -/
theorem NumberField.leopoldtConjecture_of_rank_eq_zero (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (h : Units.rank K = 0) : LeopoldtConjecture K p := by
  classical
  have htors : ∀ u : (𝓞 K)ˣ, u ∈ Units.torsion K := by
    intro u
    obtain ⟨⟨ζ, e⟩, hζ, -⟩ := Units.exist_unique_eq_mul_prod K u
    rw [hζ, Finset.prod_eq_one fun i _ => absurd i.isLt (by omega), mul_one]
    exact ζ.2
  have : Finite (𝓞 K)ˣ :=
    Finite.of_injective (fun u => (⟨u, htors u⟩ : Units.torsion K)) fun _ _ huv =>
      congrArg Subtype.val huv
  have := Fintype.ofFinite (𝓞 K)ˣ
  have hfin : ∀ u : (𝓞 K)ˣ, u ≠ 1 → ∃ m, ¬ (p : 𝓞 K) ^ m ∣ (u : 𝓞 K) - 1 := by
    intro u hu
    have hne : (u : 𝓞 K) - 1 ≠ 0 := sub_ne_zero.mpr fun h' => hu (Units.ext h')
    obtain ⟨m, hm⟩ := FiniteMultiplicity.of_not_isUnit
      (RingOfIntegers.not_isUnit_natCast_of_prime K hp.out) hne
    exact ⟨m + 1, hm⟩
  let f : (𝓞 K)ˣ → ℕ := fun u => if hu : u = 1 then 0 else (hfin u hu).choose
  intro n
  refine ⟨Finset.univ.sup f, fun u hu => ⟨1, ?_⟩⟩
  by_contra hne
  rw [one_pow] at hne
  have hle : f u ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ u)
  simp only [f, dif_neg hne] at hle
  exact (hfin u hne).choose_spec ((pow_dvd_pow _ hle).trans hu)

/-- Leopoldt's conjecture holds for `ℚ` at every prime `p` (`E = {±1}`;
for `p = 2`, `-1 ≡ 1 mod 2` but `-1` is not a square, so the modulus `p^m` must grow).
Catalogue: nt-def-leopoldt-s-conjecture. -/
theorem NumberField.leopoldtConjecture_rat (p : ℕ) [Fact p.Prime] : LeopoldtConjecture ℚ p := by
  refine leopoldtConjecture_of_rank_eq_zero ℚ p ?_
  simp [Units.rank]

