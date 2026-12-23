import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace TameKummerTower

open Polynomial IntermediateField Module

variable {R : Type*} [CommRing R] [IsDomain R]

/-- No element of `Frac R` has as `k`-th power (`k ≥ 2`) an irreducible `ϖ ∈ R`:
it would be integral over the integrally closed `R`, hence in `R`. -/
theorem pow_ne_irreducible [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {k : ℕ}
    (hk : 2 ≤ k) (b : FractionRing R) : b ^ k ≠ algebraMap R (FractionRing R) ϖ := by
  intro hb
  have hint : IsIntegral R b := IsIntegral.of_pow (by omega) (hb ▸ isIntegral_algebraMap)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← map_pow] at hb
  have hr := IsFractionRing.injective R (FractionRing R) hb
  have hϖ' : ϖ = r * r ^ (k - 1) := by rw [← hr, ← pow_succ']; congr 1; omega
  rcases hϖ.isUnit_or_isUnit hϖ' with h | h
  · exact hϖ.not_isUnit (hr ▸ h.pow k)
  · exact hϖ.not_isUnit (hr ▸ ((isUnit_pow_iff (by omega)).mp h).pow k)

variable (R) {ℓ : ℕ} (hℓ : 0 < ℓ) (ϖ : R)

/-- The compatible system of `ℓ`-power roots of `ϖ` in `K̄`: `ρ 0 = ϖ`, `ρ (n + 1) ^ ℓ = ρ n`. -/
def rootSeq : ℕ → AlgebraicClosure (FractionRing R)
  | 0 => algebraMap R _ ϖ
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (rootSeq n) hℓ)

/-- `ρ (n + 1) ^ ℓ = ρ n`. -/
theorem rootSeq_succ_pow (n : ℕ) : rootSeq R hℓ ϖ (n + 1) ^ ℓ = rootSeq R hℓ ϖ n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (rootSeq R hℓ ϖ n) hℓ)

/-- `ρ n ^ ℓⁿ = ϖ`. -/
theorem rootSeq_pow (n : ℕ) :
    rootSeq R hℓ ϖ n ^ ℓ ^ n = algebraMap R (AlgebraicClosure (FractionRing R)) ϖ := by
  induction n with
  | zero => simp [rootSeq]
  | succ n ih => rw [pow_succ', pow_mul, rootSeq_succ_pow, ih]

/-- The Kummer tower `K(ϖ^{1/ℓ^∞}) = ⨆ₙ K(ρ n)` inside `K̄`. -/
def tower : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)) :=
  ⨆ n, (FractionRing R)⟮rootSeq R hℓ ϖ n⟯

/-- The steps `K(ρ n)` increase. -/
theorem monotone_adjoin :
    Monotone fun n => (FractionRing R)⟮rootSeq R hℓ ϖ n⟯ := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := pow_mem (mem_adjoin_simple_self (FractionRing R) (rootSeq R hℓ ϖ (n + 1))) ℓ
  rw [rootSeq_succ_pow] at h
  exact adjoin_simple_le_iff.mpr h

/-- `ρ n` lies in the tower. -/
theorem rootSeq_mem_tower (n : ℕ) : rootSeq R hℓ ϖ n ∈ tower R hℓ ϖ :=
  (le_iSup (fun n => (FractionRing R)⟮rootSeq R hℓ ϖ n⟯) n) (mem_adjoin_simple_self _ _)

/-- Every element of the tower lies in some step `K(ρ n)`. -/
theorem exists_mem_adjoin {x : AlgebraicClosure (FractionRing R)} (hx : x ∈ tower R hℓ ϖ) :
    ∃ n, x ∈ (FractionRing R)⟮rootSeq R hℓ ϖ n⟯ := by
  rw [tower, ← SetLike.mem_coe, coe_iSup_of_directed (monotone_adjoin R hℓ ϖ).directed_le,
    Set.mem_iUnion] at hx
  exact hx

variable {R} {ϖ}

/-- For an odd prime `ℓ` the step `K(ρ n)` has degree `ℓⁿ` over `K`
(`X^{ℓⁿ} - ϖ` is irreducible: `ϖ` is no `ℓ`-th power in `K`). -/
theorem finrank_adjoin [IsDiscreteValuationRing R] (hϖ : Irreducible ϖ) (hp : ℓ.Prime) (h2 : ℓ ≠ 2)
    (n : ℕ) :
    finrank (FractionRing R) (FractionRing R)⟮rootSeq R hℓ ϖ n⟯ = ℓ ^ n := by
  have hirr : Irreducible (X ^ ℓ ^ n - C (algebraMap R (FractionRing R) ϖ)) :=
    X_pow_sub_C_irreducible_of_prime_pow hp h2 n (pow_ne_irreducible hϖ hp.two_le)
  have hmon : (X ^ ℓ ^ n - C (algebraMap R (FractionRing R) ϖ)).Monic :=
    monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero)
  have hroot :
      aeval (rootSeq R hℓ ϖ n) (X ^ ℓ ^ n - C (algebraMap R (FractionRing R) ϖ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, rootSeq_pow,
      ← IsScalarTower.algebraMap_apply, sub_self]
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _),
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon, natDegree_X_pow_sub_C]

/-- The tower misses the square roots of `ϖ` (`ℓ` an odd prime): `K(√ϖ)` has degree `2`, which
divides no `ℓⁿ`. -/
theorem sq_not_mem_tower [IsDiscreteValuationRing R] (hϖ : Irreducible ϖ) (hp : ℓ.Prime)
    (h2 : ℓ ≠ 2) (y : AlgebraicClosure (FractionRing R))
    (hy : y ^ 2 = algebraMap R (AlgebraicClosure (FractionRing R)) ϖ) : y ∉ tower R hℓ ϖ := by
  intro hmem
  obtain ⟨N, hN⟩ := exists_mem_adjoin R hℓ ϖ hmem
  have hirr : Irreducible (X ^ 2 - C (algebraMap R (FractionRing R) ϖ)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (pow_ne_irreducible hϖ le_rfl)
  have hroot : aeval y (X ^ 2 - C (algebraMap R (FractionRing R) ϖ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hy, ← IsScalarTower.algebraMap_apply, sub_self]
  have hdeg : finrank (FractionRing R) (FractionRing R)⟮y⟯ = 2 := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ two_ne_zero),
      natDegree_X_pow_sub_C]
  have hdvd := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr hN)
  rw [hdeg, finrank_adjoin hℓ hϖ hp h2] at hdvd
  exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm

end TameKummerTower
