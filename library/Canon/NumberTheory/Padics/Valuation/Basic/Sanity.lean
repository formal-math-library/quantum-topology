import Canon.NumberTheory.Padics.Valuation.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

open scoped NNReal
open IsDedekindDomain

namespace PadicsValuationSanity

/-- Non-instance: `ℤ` is not a valuation ring of `ℚ` (neither `2/3` nor `3/2` lies in `ℤ`). -/
theorem bot_not_isRealValuationRing : ¬ (⊥ : Subring ℚ).IsRealValuationRing := by
  rintro ⟨φ, hφ⟩
  have key : ∀ q : ℚ, φ q ≤ 1 → ∃ n : ℤ, (n : ℚ) = q := fun q hq =>
    Subring.mem_bot.1 (hφ ▸ (Valuation.mem_integer_iff φ q).2 hq)
  rcases le_total (φ (2 / 3)) 1 with h | h
  · obtain ⟨n, hn⟩ := key _ h
    have : (3 * n : ℚ) = 2 := by rw [hn]; norm_num
    have : 3 * n = 2 := by exact_mod_cast this
    omega
  · have h' : φ (3 / 2) ≤ 1 := by
      rw [show (3 / 2 : ℚ) = (2 / 3)⁻¹ by norm_num, map_inv₀]
      exact inv_le_one_of_one_le₀ h
    obtain ⟨n, hn⟩ := key _ h'
    have : (2 * n : ℚ) = 3 := by rw [hn]; norm_num
    have : 2 * n = 3 := by exact_mod_cast this
    omega

/-- Degenerate case: the trivial valuation makes `ℚ` itself a valuation ring of `ℚ`. -/
theorem top_isRealValuationRing : (⊤ : Subring ℚ).IsRealValuationRing :=
  ⟨1, eq_top_iff.2 fun x _ => (Valuation.mem_integer_iff _ x).2 (Valuation.one_apply_le_one x)⟩

/-- Agreement with Mathlib: the real valuation at `λ` is, as a map to `ℝ`, Mathlib's absolute
value `HeightOneSpectrum.adicAbv` at base `λ⁻¹`. -/
theorem realValuation_eq_adicAbv {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (l : ℝ≥0)
    (hl₀ : 0 < l) (hl₁ : l < 1) (x : K) :
    (v.realValuation K l hl₀ hl₁ x : ℝ) = v.adicAbv ((one_lt_inv₀ hl₀).2 hl₁) x :=
  rfl

variable (p : ℕ) [hp : Fact p.Prime]

/-- The height-one prime `(p)` of `ℤ`. -/
def primeIdeal : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out)
  ne_bot := by simpa using hp.out.ne_zero

variable (l : ℝ≥0) (hl₀ : 0 < l) (hl₁ : l < 1)

/-- `ν_p(p^n) = n` and the `p`-adic valuation with parameter `λ` sends `p^n` to `λ^n`. -/
theorem realValuation_prime_pow (n : ℕ) :
    padicValRat p ((p : ℚ) ^ n) = n ∧
      (primeIdeal p).realValuation ℚ l hl₀ hl₁ ((p : ℚ) ^ n) = l ^ n := by
  refine ⟨by simp [padicValRat.pow, padicValRat.self hp.out.one_lt], ?_⟩
  have hv : (primeIdeal p).valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    have h := (primeIdeal p).valuation_of_algebraMap (K := ℚ) (p : ℤ)
    rw [show (p : ℚ) = algebraMap ℤ ℚ (p : ℤ) by simp, h]
    exact HeightOneSpectrum.intValuation_singleton _ (by exact_mod_cast hp.out.ne_zero) rfl
  rw [map_pow, HeightOneSpectrum.realValuation, Valuation.map_apply, hv,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp, zpow_neg_one, inv_inv]

/-- Characterisation: an integer prime to `p` has `p`-adic valuation `1`. -/
theorem realValuation_intCast_of_not_dvd (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    (primeIdeal p).realValuation ℚ l hl₀ hl₁ (m : ℚ) = 1 := by
  have h : (primeIdeal p).valuation ℚ (m : ℚ) = 1 := by
    rw [← eq_intCast (algebraMap ℤ ℚ), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    simpa [primeIdeal, Ideal.mem_span_singleton] using hm
  rw [HeightOneSpectrum.realValuation, Valuation.map_apply, h, map_one]

/-- `ℚ_p` is the field of fractions of `ℤ_p`. -/
theorem padic_isFractionRing : IsFractionRing ℤ_[p] ℚ_[p] := inferInstance

/-- A `p`-adic integer has a finite digit expansion (it equals its truncation
`appr x n = a_0 + a_1 p + ⋯ + a_{n-1} p^{n-1}` for some `n`) iff it is a natural number. -/
theorem padicInt_finite_expansion_iff (x : ℤ_[p]) :
    (∃ n : ℕ, ((x.appr n : ℕ) : ℤ_[p]) = x) ↔ ∃ N : ℕ, (N : ℤ_[p]) = x := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, hn⟩
  · rintro ⟨N, rfl⟩
    refine ⟨N, ?_⟩
    have h := PadicInt.appr_spec N (N : ℤ_[p])
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, map_natCast,
      sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.lt_pow_self hp.out.one_lt),
      Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)] at h
    rw [← h]

/-- Check of Webb's `Z_p`, `Q_p`: `ℤ_p` is a discrete valuation ring with maximal ideal `(p)`,
and `ℚ_p` is its field of fractions. -/
theorem padicInt_dvr_maximalIdeal :
    IsDiscreteValuationRing ℤ_[p] ∧
      IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} ∧
      IsFractionRing ℤ_[p] ℚ_[p] :=
  ⟨inferInstance, PadicInt.maximalIdeal_eq_span_p, inferInstance⟩

/-- The family `H_{±1} = 2`, `H_α = 3` otherwise, indexed by `ℤ`. -/
def testH (α : ℤ) : ℤ := if α = 1 ∨ α = -1 then 2 else 3

/-- Every `H_α` of the test family is non-zero in `A = ℤ` (the standing assumption of AJS §9). -/
theorem testH_ne_zero (α : ℤ) : algebraMap ℤ ℤ (testH α) ≠ 0 := by
  unfold testH; split_ifs <;> simp

/-- `1/2 ∈ A_0 = ℤ[1/6]`: every `H_α` is inverted. -/
theorem inv_two_mem_rootsInverted :
    (2 : ℚ)⁻¹ ∈ Localization.rootsInverted ℚ testH testH_ne_zero :=
  ⟨1, 2, Submonoid.subset_closure ⟨1, by simp [testH]⟩, by simp⟩

/-- The family `H = ![2, 3]` over two positive roots `ι = Fin 2`, in `B = ℤ`. -/
def posH : Fin 2 → ℤ := ![2, 3]

/-- Every `H_α` of `posH` is non-zero in `A = ℤ`. -/
theorem posH_ne_zero (α : Fin 2) : algebraMap ℤ ℤ (posH α) ≠ 0 := by
  fin_cases α <;> simp [posH]

/-- `1/3 ∈ A^0 = ℤ[1/3]`: the `H_α` with `α ≠ 0` (here `H_1 = 3`) are inverted. -/
theorem inv_three_mem_rootsInvertedExcept :
    (3 : ℚ)⁻¹ ∈ Localization.rootsInvertedExcept ℚ posH posH_ne_zero 0 :=
  ⟨1, 3, Submonoid.subset_closure ⟨1, by decide, by simp [posH]⟩, by simp⟩

/-- Non-instance: `1/2 ∉ A^0 = ℤ[1/3]`: `H_0 = 2` is not inverted in `A^0`. -/
theorem inv_two_not_mem_rootsInvertedExcept :
    (2 : ℚ)⁻¹ ∉ Localization.rootsInvertedExcept ℚ posH posH_ne_zero 0 := by
  rintro ⟨a, s, hs, h⟩
  have hodd : Odd s := by
    clear h
    induction hs using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨α, h1, rfl⟩ := hx
      fin_cases α
      · exact absurd rfl h1
      · simp [posH, Int.odd_iff]
    | one => exact odd_one
    | mul x y _ _ hx hy => exact hx.mul hy
  obtain ⟨k, rfl⟩ := hodd
  have hk : ((2 * k + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  simp only [algebraMap_int_eq, eq_intCast] at h
  have key : ((2 * k + 1 : ℤ) : ℚ) = ((2 * a : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_ofNat, ← div_eq_mul_inv] at *
    field_simp at h
    linarith
  have : 2 * k + 1 = 2 * a := by exact_mod_cast key
  omega

/-- Degenerate case: with no roots (`ι` empty) nothing is inverted and `A_0 = A`. -/
theorem rootsInverted_of_isEmpty {B A K ι : Type*} [CommRing B] [CommRing A] [IsDomain A]
    [Algebra B A] [Field K] [Algebra A K] [IsFractionRing A K] [IsEmpty ι] (H : ι → B)
    (hH : ∀ α, algebraMap B A (H α) ≠ 0) : Localization.rootsInverted K H hH = ⊥ := by
  ext x
  rw [Algebra.mem_bot]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    rw [Set.range_eq_empty, Submonoid.closure_empty, Submonoid.mem_bot] at hs
    exact ⟨a, by simp [hs]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, 1, one_mem _, by simp⟩

end PadicsValuationSanity
