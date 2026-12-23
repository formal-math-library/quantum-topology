import Canon.NumberTheory.ClassFieldTheory.Modulus
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

noncomputable section

open NumberField IsDedekindDomain

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.Modulus

/-- The prime ideal `(5)` of `ℤ`. -/
theorem span_five_isPrime : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_five)

/-- The finite prime `(5)` of `𝒪_ℚ`, transported from `(5) ⊆ ℤ` along `𝒪_ℚ ≃ ℤ`. -/
def primeFive : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.map Rat.ringOfIntegersEquiv.symm (Ideal.span {(5 : ℤ)})
  isPrime := by
    have := span_five_isPrime
    exact Ideal.map_isPrime_of_equiv _
  ne_bot := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective Rat.ringOfIntegersEquiv.symm.injective,
      Ideal.span_singleton_eq_bot]
    norm_num

/-- The modulus `m = 5·∞` of `ℚ`: `m(5) = 1`, `m(p) = 0` for the other finite primes, and the
real place `∞` divides `m`.
Catalogue: nt-def-modulus-2. -/
def modFiveInf : NumberField.Modulus ℚ where
  finite := Finsupp.single primeFive 1
  infinite := {Rat.infinitePlace}
  isReal_of_mem w hw := by
    rw [Finset.mem_singleton.mp hw]
    exact Rat.isReal_infinitePlace

/-- `5·∞` is not the trivial modulus: it has the real place in its support. -/
theorem modFiveInf_ne_one : modFiveInf ≠ 1 := fun h => by
  have := congrArg NumberField.Modulus.infinite h
  exact Finset.singleton_ne_empty _ this

/-- `5·∞` has nonzero exponent at `(5)`. -/
theorem modFiveInf_finite_primeFive : modFiveInf.finite primeFive = 1 := by
  simp [modFiveInf]

end NT.Witnesses.NumberTheory.ClassFieldTheory.Modulus

