import Canon.NumberTheory.Cyclotomic.Kummer
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

open NumberField Algebra

/-- The ideal class group of `ℤ[ζ_n] = Algebra.adjoin ℤ {ζ}` (for `ζ` a primitive `n`-th
root of unity in an `n`-th cyclotomic field `K`) is finite, of order the class number `h` of `K`.
Catalogue: nt-def-ideal-class-group. -/
theorem classGroup_adjoin_zeta_test (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Finite (ClassGroup (Algebra.adjoin ℤ ({ζ} : Set K))) ∧
      Nat.card (ClassGroup (Algebra.adjoin ℤ ({ζ} : Set K))) = classNumber K := by
  let e := ClassGroup.mulEquiv hζ.adjoinEquivRingOfIntegers.toRingEquiv
  refine ⟨Finite.of_equiv _ e.toEquiv.symm, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- Characterisation (UF ⇒ UF_ℓ): every unique factorisation domain has property UF_ℓ for every
`ℓ`.
Catalogue: nt-def-property-uf. -/
theorem PropertyUF.of_uniqueFactorizationMonoid (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (ℓ : ℕ) : PropertyUF R ℓ := by
  classical
  let := UniqueFactorizationMonoid.toGCDMonoid R
  intro a b z hab h
  exact ⟨exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hab.isRelPrime) h,
    exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hab.symm.isRelPrime)
      (by rw [mul_comm]; exact h)⟩

/-- Non-instance: `ℤ[√-5]` does not have property UF_2. Here `(2 + √-5)(2 - √-5) = 3²`, and the
two factors are coprime, since `(-√-5)(2 + √-5) - 2(2 - √-5) = 1`. But `2 + √-5` is not a unit
times a square: a square `c²` associated to it would have norm `N(c)² = 9`, so
`N(c) = x² + 5y² = 3`, which is impossible.
Catalogue: nt-def-property-uf. -/
theorem not_propertyUF_zsqrtd_neg_five : ¬ PropertyUF (ℤ√(-5)) 2 := by
  intro h
  obtain ⟨⟨⟨r, i⟩, u, hu⟩, -⟩ :=
    h ⟨2, 1⟩ ⟨2, -1⟩ 3 ⟨⟨0, -1⟩, -2, by decide⟩ (by decide)
  have hn := congrArg Zsqrtd.norm hu
  have hu1 : (u : ℤ√(-5)).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit
  rw [Zsqrtd.norm_mul, pow_two, Zsqrtd.norm_mul, hu1, mul_one] at hn
  have h9 : Zsqrtd.norm (⟨2, 1⟩ : ℤ√(-5)) = 9 := by decide
  rw [h9] at hn
  simp only [Zsqrtd.norm_def] at hn
  have hN0 : 0 ≤ r * r - -5 * i * i := by nlinarith [mul_self_nonneg r, mul_self_nonneg i]
  have hN : r * r - -5 * i * i = 3 := by nlinarith
  have hi : i * i < 1 := by nlinarith [mul_self_nonneg r]
  have hi0 : i * i = 0 := by
    have := mul_self_nonneg i
    generalize i * i = t at *
    omega
  have hr : r * r = 3 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hr2 : -1 ≤ r := by nlinarith
  interval_cases r <;> omega

/-- Degenerate case (exponent `ℓ = 0`): every commutative ring has property UF_0. If `a * b = 1`,
then `a` and `b` are units, hence associated to `c ^ 0 = 1`.
Catalogue: nt-def-property-uf. -/
theorem PropertyUF.zero (R : Type*) [CommRing R] : PropertyUF R 0 := by
  intro a b z _ h
  rw [pow_zero] at h
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> rw [pow_zero]
  · exact (associated_one_iff_isUnit.mpr (IsUnit.of_mul_eq_one b h)).symm
  · exact (associated_one_iff_isUnit.mpr (IsUnit.of_mul_eq_one_right a h)).symm

/-- Degenerate case (exponent `ℓ = 1`): every commutative ring has property UF_1, with `c = a`
and `c = b`.
Catalogue: nt-def-property-uf. -/
theorem PropertyUF.one (R : Type*) [CommRing R] : PropertyUF R 1 := by
  intro a b _ _ _
  exact ⟨⟨a, by rw [pow_one]⟩, ⟨b, by rw [pow_one]⟩⟩

/-- Degenerate case (local rings, in particular fields): every local ring has property UF_ℓ for
every `ℓ`. If `u * a + v * b = 1`, one of `u * a`, `v * b` is a unit, so `a` (say) is a unit,
associated to `1 ^ ℓ`, and `b` is associated to `a * b = z ^ ℓ`. This separates the `IsCoprime`
reading of `gcd(a, b) = 1` from the `IsRelPrime` one, under which it fails at the `A₁`
singularity `k⟦x,y,z⟧/(xy - z²)` with `a = x`, `b = y`.
Catalogue: nt-def-property-uf. -/
theorem PropertyUF.of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R] (ℓ : ℕ) :
    PropertyUF R ℓ := by
  have key : ∀ a b z : R, IsUnit a → a * b = z ^ ℓ →
      (∃ c : R, Associated (c ^ ℓ) a) ∧ ∃ c : R, Associated (c ^ ℓ) b := by
    intro a b z ha h
    refine ⟨⟨1, by rw [one_pow]; exact (associated_one_iff_isUnit.mpr ha).symm⟩, ⟨z, ?_⟩⟩
    rw [← h]
    exact associated_unit_mul_left b a ha
  intro a b z ⟨u, v, huv⟩ h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one huv with hu | hv
  · exact key a b z (isUnit_of_mul_isUnit_right hu) h
  · exact (key b a z (isUnit_of_mul_isUnit_right hv) (by rw [mul_comm]; exact h)).symm

/-- Characterisation (the source's `h⁺` is the class number of the real subfield): if `K/F` is a
CM extension (`F` totally real, `K` totally complex, `[K : F] = 2`), then `h⁺(K) = h(F)`.
Catalogue: nt-def-relative-class-number. -/
theorem classNumberPlus_eq_classNumber_of_isQuadraticExtension (F K : Type*) [Field F]
    [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [IsQuadraticExtension F K] :
    classNumberPlus K = classNumber F := by
  let e := ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv (CMExtension.equivMaximalRealSubfield F K))
  exact (Fintype.card_congr e.toEquiv).symm

/-- Degenerate case: for an imaginary quadratic field `K` (a CM field of degree 2), `K⁺ = ℚ`, so
`h⁺ = 1` and `h⁻ = h`.
Catalogue: nt-def-relative-class-number. -/
theorem classNumberPlus_relativeClassNumber_of_finrank_eq_two (K : Type*) [Field K]
    [NumberField K] [IsCMField K] (h : Module.finrank ℚ K = 2) :
    classNumberPlus K = 1 ∧ relativeClassNumber K = classNumber K := by
  have : IsQuadraticExtension ℚ K := { finrank_eq_two' := h }
  have hp : classNumberPlus K = 1 := by
    rw [classNumberPlus_eq_classNumber_of_isQuadraticExtension ℚ K, Rat.classNumber_eq]
  refine ⟨hp, ?_⟩
  rw [relativeClassNumber_eq, hp, Nat.div_one]

/-- For `ℓ = 3`, `h₃⁺ = 1` and `h₃⁻ = 1`, where `ℚ(ζ₃)` is CM by
`IsCyclotomicExtension.Rat.isCMField`.
Catalogue: nt-def-relative-class-number. -/
theorem classNumberPlus_relativeClassNumber_cyclotomic_three (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    classNumberPlus K = 1 ∧
      letI : IsCMField K :=
        IsCyclotomicExtension.Rat.isCMField K ⟨3, Set.mem_singleton 3, by norm_num⟩
      relativeClassNumber K = 1 := by
  let : IsCMField K :=
    IsCyclotomicExtension.Rat.isCMField K ⟨3, Set.mem_singleton 3, by norm_num⟩
  have hdeg : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (by norm_num)), Nat.totient_prime Nat.prime_three]
  obtain ⟨hp, hm⟩ := classNumberPlus_relativeClassNumber_of_finrank_eq_two K hdeg
  have h1 : classNumber K = 1 :=
    classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.three_pid K)
  exact ⟨hp, hm.trans h1⟩
