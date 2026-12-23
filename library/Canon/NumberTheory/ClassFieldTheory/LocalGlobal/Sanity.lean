import Canon.NumberTheory.ClassFieldTheory.LocalGlobal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

universe u

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField
open scoped TensorProduct

/-- If `x ≡ y` modulo the maximal ideal of a valuation with `w x, w y ≤ 1`, then `x ^ m ≡ y ^ m`. -/
theorem valuation_pow_sub_pow_lt_one {R Γ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ]
    (w : Valuation R Γ) {x y : R} (hx : w x ≤ 1) (hy : w y ≤ 1) (hxy : w (x - y) < 1) (m : ℕ) :
    w (x ^ m - y ^ m) < 1 := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, map_zero]
    exact lt_of_le_of_lt zero_le hxy
  | succ m ih =>
    have e : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + y ^ m * (x - y) := by ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) ih
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hy m)) hxy

/-- The norm of a maximal ideal `𝔭` of `𝓞_K` is prime to every `n ∉ 𝔭`. -/
theorem absNorm_coprime_of_natCast_notMem {K : Type*} [Field K] [NumberField K]
    {p : Ideal (𝓞 K)} [p.IsMaximal] {n : ℕ} (hn : (n : 𝓞 K) ∉ p) :
    (Ideal.absNorm p).Coprime n := by
  let := Ideal.Quotient.field p
  have : Fintype (𝓞 K ⧸ p) := Fintype.ofFinite _
  obtain ⟨f, hℓ, hcard⟩ := FiniteField.card (𝓞 K ⧸ p) (ringChar (𝓞 K ⧸ p))
  have hN : Ideal.absNorm p = ringChar (𝓞 K ⧸ p) ^ (f : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
  rw [hN, Nat.coprime_pow_left_iff f.pos, Nat.Prime.coprime_iff_not_dvd hℓ]
  intro hdvd
  apply hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ p) (ringChar (𝓞 K ⧸ p)) n).mpr hdvd

/-- A prime of `ℚ` containing the rational prime `p` has norm `p`. -/
theorem absNorm_eq_of_natCast_mem_rat {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 ℚ))
    (h : (p : 𝓞 ℚ) ∈ v.asIdeal) : Ideal.absNorm v.asIdeal = p := by
  have hd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have hn : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
    simp
  rw [hn] at hd
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · exact absurd (Ideal.absNorm_eq_one_iff.mp h1) v.isPrime.ne_top
  · exact h1

/-- `ℂ/ℝ` is Galois. -/
theorem isGalois_real_complex : IsGalois ℝ ℂ := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- `Gal(ℂ/ℝ)` is cyclic. -/
theorem isCyclic_real_complex : IsCyclic (ℂ ≃ₐ[ℝ] ℂ) := by
  have := isGalois_real_complex
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex])

/-- A field has no places over itself: a valuation subring containing the field is everything. -/
theorem isEmpty_place_self (k : Type*) [Field k] : IsEmpty (FunctionField.Place k k) :=
  ⟨fun v => v.2.1 (by
    ext x
    exact ⟨fun _ => by simp, fun _ => by simpa using v.2.2 x⟩)⟩

/-- `p` is not a square in `ℚ_p`: the valuation of a square is even. -/
theorem padic_sq_ne_self (p : ℕ) [Fact p.Prime] (b : ℚ_[p]) : b ^ 2 ≠ p := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h.symm
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_p] at hv
  omega

/-- `ℚ_p` is uncountable. -/
theorem not_countable_padic (p : ℕ) [Fact p.Prime] : ¬ Countable ℚ_[p] := by
  intro h
  have := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  rw [← Cardinal.mk_le_aleph0_iff] at h
  exact absurd (this.trans h) (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- Every completion of `ℚ` at a finite place is uncountable (it is `ℚ_p`). -/
theorem not_countable_adicCompletion_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    ¬ Countable (v.adicCompletion ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  intro h
  exact not_countable_padic _
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).surjective.countable

/-- The prime of `𝓞 ℚ` corresponding to `3` is the place `3`. -/
theorem primesEquiv_symm_three :
    (Rat.HeightOneSpectrum.primesEquiv
      (Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩ : HeightOneSpectrum (𝓞 ℚ)) :
        ℕ) = 3 :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

/-- `3` is not a square in the completion `ℚ_3` of `ℚ` at the place `3`. -/
theorem sq_ne_three_adicCompletion_rat (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3) (b : v.adicCompletion ℚ) :
    b ^ 2 ≠ algebraMap ℚ _ 3 := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  intro h
  rw [map_ofNat] at h
  have h' := congrArg (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) h
  rw [map_pow, map_ofNat] at h'
  have h3 : (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℕ) :
      ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) = 3 := by
    rw [congrArg (fun n : ℕ => (n : ℚ_[Rat.HeightOneSpectrum.primesEquiv v])) hv, Nat.cast_ofNat]
  exact padic_sq_ne_self _ _ (h'.trans h3.symm)

/-- If `a ^ m ≡ 1 mod 3 ^ (v_3(m) + 2)` with `m ≠ 0`, then `a ≡ ±1 mod 9` (lifting the exponent). -/
theorem mod_nine_of_pow_modEq_one {a m : ℕ} (hm : m ≠ 0)
    (h : a ^ m ≡ 1 [MOD 3 ^ (padicValNat 3 m + 2)]) : a % 9 = 1 ∨ a % 9 = 8 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : a ^ m % 3 = 1 :=
    Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _)) h
  have ha3 : ¬ 3 ∣ a := fun hd => by
    have := Nat.mod_eq_zero_of_dvd (dvd_pow hd hm)
    omega
  have hb3 : a ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : a % 3 <;> omega
  have h9 : a ^ 2 % 9 = 1 := by
    rcases Nat.lt_or_ge 1 (a ^ 2) with hb1 | hb1
    · have hbm : (a ^ 2) ^ m ≡ 1 [MOD 3 ^ (padicValNat 3 m + 2)] := by
        rw [← pow_mul, mul_comm, pow_mul]
        simpa using Nat.ModEq.pow 2 h
      have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hbm.symm
      have hne : (a ^ 2) ^ m - 1 ≠ 0 := by
        have := Nat.one_lt_pow hm hb1
        omega
      have hle := (padicValNat_dvd_iff_le hne).mp hd
      rw [← one_pow m, padicValNat.pow_sub_pow (p := 3) (by decide) hb1 (by omega) (by omega) hm]
        at hle
      have h9 : 3 ^ 2 ∣ a ^ 2 - 1 := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
      omega
    · omega
  rw [Nat.pow_mod] at h9
  have : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases h : a % 9 <;> omega

/-- `(e^{2πi/3^{v+2}})^{3^v} = e^{2πi/9}`. -/
theorem exp_pow_three (v : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (3 ^ (v + 2) : ℕ)) ^ 3 ^ v =
      Complex.exp (2 * Real.pi * Complex.I / 9) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- The norm of `1 ⊗ y` from `L ⊗_K F` to `L` is the image of the norm of `y` from `F` to `K`. -/
theorem norm_one_tmul {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [FiniteDimensional K F] (y : F) :
    Algebra.norm L ((1 : L) ⊗ₜ[K] y) = algebraMap K L (Algebra.norm K y) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_baseChange]
  congr 1
  exact (Algebra.baseChange_lmul (A := L) y).symm

/-- Degenerate exponent: for `n = 0` every prime lies in `S(a, b, …)`, since `ord_𝔭(0) = ∞`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
theorem exceptionalPrimes_zero {K : Type*} [Field K] [NumberField K] (s : Finset K) :
    exceptionalPrimes (K := K) 0 s = Set.univ :=
  Set.eq_univ_of_forall fun v => Or.inl (by simp)

/-- Over `ℚ` with `n = 2`, the primes of `S` (no elements listed) are exactly those dividing `2`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
theorem mem_exceptionalPrimes_two_empty (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ exceptionalPrimes (K := ℚ) 2 ∅ ↔ (2 : 𝓞 ℚ) ∈ v.asIdeal := by
  show (v.valuation ℚ ((2 : ℕ) : ℚ) ≠ 1 ∨ ∃ a ∈ (∅ : Finset ℚ), v.valuation ℚ a ≠ 1) ↔ _
  rw [or_iff_left (by simp), ← map_natCast (algebraMap (𝓞 ℚ) ℚ), Ne,
    valuation_eq_one_iff_notMem, not_not, Nat.cast_ofNat]

/-- A pole counts: the prime `(3)` of `ℚ` lies in `S(1/3)` (for `n = 2`), since `ord_3(1/3) = -1`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
theorem mem_exceptionalPrimes_inv_three (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) : v ∈ exceptionalPrimes (K := ℚ) 2 {(3 : ℚ)⁻¹} := by
  refine Or.inr ⟨(3 : ℚ)⁻¹, Finset.mem_singleton_self _, ?_⟩
  rw [map_inv₀, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3, Ne, inv_eq_one, valuation_eq_one_iff_notMem,
    not_not]
  exact hv

/-- The prime `(3)` of `ℚ` is not in `S(2)` for `n = 2`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
theorem notMem_exceptionalPrimes_two_two (v : HeightOneSpectrum (𝓞 ℚ))
    (h3 : (3 : 𝓞 ℚ) ∈ v.asIdeal) : v ∉ exceptionalPrimes (K := ℚ) 2 {(2 : ℚ)} := by
  have h2 : (2 : 𝓞 ℚ) ∉ v.asIdeal := fun h2 => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have := v.asIdeal.sub_mem h3 h2
    norm_num at this
    exact this))
  rintro (h | ⟨b, hb, h⟩)
  · rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), Ne, valuation_eq_one_iff_notMem, Nat.cast_ofNat] at h
    exact h h2
  · rw [Finset.mem_singleton] at hb
    subst hb
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, Ne, valuation_eq_one_iff_notMem] at h
    exact h h2

/-- Unpacking `𝔭 ∉ S(a)`: `ord_𝔭(n) = 0` and `ord_𝔭(a) = 0`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-the-set-of-primes-s-a-b. -/
theorem valuation_eq_one_of_notMem_exceptionalPrimes {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {a : K} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ exceptionalPrimes n {a}) :
    v.valuation K (n : K) = 1 ∧ v.valuation K a = 1 := by
  simp only [exceptionalPrimes, Set.mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, not_or,
    ne_eq, not_not] at hv
  exact hv

/-- Guard: when `μ_n ⊆ K` and `𝔭 ∉ S(a)`, exactly one `n`-th root of unity `ζ` satisfies
`ζ ≡ a^{(N𝔭 - 1)/n} mod 𝔭`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-power-residue-symbol. -/
theorem powerResidueSymbol_existsUnique {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (hK : ∃ ζ : K, IsPrimitiveRoot ζ n) (a : K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ exceptionalPrimes n {a}) :
    ∃! ζ : rootsOfUnity n (𝓞 K), v.valuation K (algebraMap (𝓞 K) K ((ζ : (𝓞 K)ˣ) : 𝓞 K) -
      a ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1 := by
  obtain ⟨hn1, ha1⟩ := valuation_eq_one_of_notMem_exceptionalPrimes hv
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn1
  have : NeZero n := ⟨hn0⟩
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hnp : (n : 𝓞 K) ∉ v.asIdeal := by
    rw [← valuation_eq_one_iff_notMem (K := K), map_natCast]
    exact hn1
  have hcop := absNorm_coprime_of_natCast_notMem hnp
  have hN1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  obtain ⟨ζ₀, hζ₀⟩ := hK
  have hζ : IsPrimitiveRoot hζ₀.toInteger n := hζ₀.toInteger_isPrimitiveRoot
  let := Ideal.Quotient.field v.asIdeal
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hζbar : IsPrimitiveRoot (Ideal.Quotient.mk v.asIdeal hζ₀.toInteger) n :=
    hζ.idealQuotient_mk hN1 hcop
  have hcard : Ideal.absNorm v.asIdeal = Fintype.card (𝓞 K ⧸ v.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hdvd : n ∣ Ideal.absNorm v.asIdeal - 1 := by
    rw [hcard, ← hζbar.pow_eq_one_iff_dvd]
    exact FiniteField.pow_card_sub_one_eq_one _ (hζbar.ne_zero hn0)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (K := K) ha1.le 1
    rw [Units.val_one] at hx
    have hxv : v.valuation K (algebraMap (𝓞 K) K x) = 1 := by
      rw [← ha1]
      exact (v.valuation K).map_eq_of_sub_lt (by rw [ha1]; exact hx)
    have hx0 : Ideal.Quotient.mk v.asIdeal x ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← valuation_lt_one_iff_mem (K := K), hxv]
      exact lt_irrefl 1
    have hpow : (Ideal.Quotient.mk v.asIdeal x ^ ((Ideal.absNorm v.asIdeal - 1) / n)) ^ n = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hdvd, hcard]
      exact FiniteField.pow_card_sub_one_eq_one _ hx0
    obtain ⟨k, -, hk⟩ := hζbar.eq_pow_of_pow_eq_one hpow
    refine ⟨hζ.toRootsOfUnity ^ k, ?_⟩
    have h1 : v.valuation K (algebraMap (𝓞 K) K
        (hζ₀.toInteger ^ k - x ^ ((Ideal.absNorm v.asIdeal - 1) / n))) < 1 := by
      rw [valuation_lt_one_iff_mem (K := K), ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
        map_pow, hk, sub_self]
    have h2 := valuation_pow_sub_pow_lt_one (v.valuation K) hxv.le ha1.le hx
      ((Ideal.absNorm v.asIdeal - 1) / n)
    rw [map_sub, map_pow, map_pow] at h1
    have h3 := (v.valuation K).map_add_lt h1 h2
    rw [sub_add_sub_cancel] at h3
    simpa [hζ.val_toRootsOfUnity_coe] using h3
  · intro ζ₁ ζ₂ h₁ h₂
    rw [Valuation.map_sub_swap] at h₂
    have h := (v.valuation K).map_add_lt h₁ h₂
    rw [sub_add_sub_cancel, ← map_sub (algebraMap (𝓞 K) K), valuation_lt_one_iff_mem (K := K)] at h
    apply Ideal.rootsOfUnityMapQuot_injective n hN1 hcop
    apply Units.ext
    exact Ideal.Quotient.eq.mpr h

/-- The power residue symbol satisfies its defining congruence `(a/𝔭) ≡ a^{(N𝔭 - 1)/n} mod 𝔭`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-power-residue-symbol. -/
theorem powerResidueSymbol_spec {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (hK : ∃ ζ : K, IsPrimitiveRoot ζ n) (a : K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ exceptionalPrimes n {a}) :
    v.valuation K (algebraMap (𝓞 K) K ((powerResidueSymbol n hK a v hv : (𝓞 K)ˣ) : 𝓞 K) -
      a ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1 :=
  Classical.epsilon_spec (powerResidueSymbol_existsUnique n hK a v hv).exists

/-- Any `n`-th root of unity satisfying the defining congruence is the power residue symbol.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-power-residue-symbol. -/
theorem powerResidueSymbol_eq_of_valuation_lt_one {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (hK : ∃ ζ : K, IsPrimitiveRoot ζ n) (a : K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ exceptionalPrimes n {a}) (ζ : rootsOfUnity n (𝓞 K))
    (hζ : v.valuation K (algebraMap (𝓞 K) K ((ζ : (𝓞 K)ˣ) : 𝓞 K) -
      a ^ ((Ideal.absNorm v.asIdeal - 1) / n)) < 1) :
    powerResidueSymbol n hK a v hv = ζ :=
  (powerResidueSymbol_existsUnique n hK a v hv).unique (powerResidueSymbol_spec n hK a v hv) hζ

/-- Test (Legendre symbol): over `ℚ` with `n = 2` and `𝔭 = (3)`, `(2/3) = -1 = (2/3)_Legendre`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-power-residue-symbol. -/
theorem powerResidueSymbol_two_three (v : HeightOneSpectrum (𝓞 ℚ)) (h3 : (3 : 𝓞 ℚ) ∈ v.asIdeal)
    (hK : ∃ ζ : ℚ, IsPrimitiveRoot ζ 2) (hv : v ∉ exceptionalPrimes 2 {(2 : ℚ)}) :
    algebraMap (𝓞 ℚ) ℚ ((powerResidueSymbol 2 hK 2 v hv : (𝓞 ℚ)ˣ) : 𝓞 ℚ) =
      (@legendreSym 3 ⟨Nat.prime_three⟩ 2 : ℚ) := by
  have hN : Ideal.absNorm v.asIdeal = 3 :=
    absNorm_eq_of_natCast_mem_rat Nat.prime_three v (by rw [Nat.cast_ofNat]; exact h3)
  let η : rootsOfUnity 2 (𝓞 ℚ) := ⟨-1, by rw [mem_rootsOfUnity]; exact neg_one_sq⟩
  have hη : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ ((η : (𝓞 ℚ)ˣ) : 𝓞 ℚ) -
      (2 : ℚ) ^ ((Ideal.absNorm v.asIdeal - 1) / 2)) < 1 := by
    have e : algebraMap (𝓞 ℚ) ℚ ((η : (𝓞 ℚ)ˣ) : 𝓞 ℚ) -
        (2 : ℚ) ^ ((Ideal.absNorm v.asIdeal - 1) / 2) = algebraMap (𝓞 ℚ) ℚ (-3) := by
      rw [hN, map_neg, map_ofNat]
      norm_num [η]
    rw [e, valuation_lt_one_iff_mem (K := ℚ)]
    exact neg_mem h3
  rw [powerResidueSymbol_eq_of_valuation_lt_one 2 hK 2 v hv η hη]
  have hL : @legendreSym 3 ⟨Nat.prime_three⟩ 2 = -1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [legendreSym.at_two (by norm_num)]
    rfl
  rw [hL]
  norm_num [η]

/-- Agreement with `Classical.epsilon`: over `ℚ` at `𝔭 = (3)`, `(2/𝔭)` is the choice of an
`n`-th root of unity `ζ` with `ζ ≡ 2^{(3 - 1)/2} = 2 mod 𝔭`.
Original citation: Milne (2020), Class Field Theory, p. 244.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-def-power-residue-symbol. -/
theorem powerResidueSymbol_eq_epsilon_rat (v : HeightOneSpectrum (𝓞 ℚ))
    (h3 : (3 : 𝓞 ℚ) ∈ v.asIdeal) (hK : ∃ ζ : ℚ, IsPrimitiveRoot ζ 2)
    (hv : v ∉ exceptionalPrimes 2 {(2 : ℚ)}) :
    powerResidueSymbol 2 hK 2 v hv = Classical.epsilon fun ζ : rootsOfUnity 2 (𝓞 ℚ) =>
      v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ ((ζ : (𝓞 ℚ)ˣ) : 𝓞 ℚ) - 2) < 1 := by
  have hN : Ideal.absNorm v.asIdeal = 3 :=
    absNorm_eq_of_natCast_mem_rat Nat.prime_three v (by rw [Nat.cast_ofNat]; exact h3)
  unfold powerResidueSymbol
  rw [hN]
  norm_num

/-- `K^{×n} ⊆ P(n, S)` for every `S`.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
theorem pow_range_le_localPowerSubgroup {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (S : Set (HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K)) :
    (powMonoidHom n : Kˣ →* Kˣ).range ≤ localPowerSubgroup n S := by
  rintro _ ⟨b, rfl⟩
  exact ⟨fun v _ => ⟨algebraMap K _ b, by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
    map_pow]⟩, fun w _ => ⟨algebraMap K _ b, by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
    map_pow]⟩⟩

/-- Non-instance: `-1 ∉ P(2, S)` over `ℚ` for `S` the finite primes, because `-1` is not a
square at the real place.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
theorem neg_one_notMem_localPowerSubgroup_rat :
    (-1 : ℚˣ) ∉ localPowerSubgroup 2 (Set.range Sum.inl) := by
  rintro ⟨-, h⟩
  obtain ⟨b, hb⟩ := h Rat.infinitePlace (by simp)
  have hb' := congrArg (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) hb
  simp only [map_pow, Units.val_neg, Units.val_one, map_neg, map_one] at hb'
  nlinarith [sq_nonneg (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace b)]

/-- `2 ∈ P(2, S)` over `ℚ` for `S` the finite primes, although `2 ∉ ℚ^{×2}`: the only condition
left is at the real place, where `2 = (√2)^2`.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
theorem two_mem_localPowerSubgroup_rat :
    Units.mk0 (2 : ℚ) two_ne_zero ∈ localPowerSubgroup 2 (Set.range Sum.inl) := by
  refine ⟨fun v hv => absurd ⟨v, rfl⟩ hv, fun w _ => ?_⟩
  obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
  let φ := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  refine ⟨φ.symm (Real.sqrt 2), φ.injective ?_⟩
  rw [map_pow, RingEquiv.apply_symm_apply, Real.sq_sqrt zero_le_two, Units.val_mk0, map_ofNat,
    map_ofNat]

/-- Non-instance at a finite place: `3 ∉ P(2, ∅)` over `ℚ`. `3` is a square at the real place, but
not in `ℚ_3`, where the valuation of a square is even.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
theorem three_notMem_localPowerSubgroup_rat :
    Units.mk0 (3 : ℚ) three_ne_zero ∉ localPowerSubgroup 2 ∅ := by
  rintro ⟨h, -⟩
  obtain ⟨b, hb⟩ := h (Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩)
    (Set.notMem_empty _)
  exact sq_ne_three_adicCompletion_rat _ primesEquiv_symm_three b hb

/-- Degenerate exponent: `P(0, S) = 1` when some place is outside `S`, since `b ^ 0 = a` says
`a = 1`.
Original citation: Milne (2020), Class Field Theory, Remark 1.5(a).
See more: Wang, Grunwald-Wang theorem, an effective version, arXiv:1401.0389, §2.1, Proposition 2.1.
Catalogue: nt-def-the-group-p-n-s-of-elements-that-are-local-nth-powers-outsid. -/
theorem localPowerSubgroup_zero {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K)} (hS : S ≠ Set.univ) :
    localPowerSubgroup 0 S = ⊥ := by
  obtain ⟨p, hp⟩ := Set.ne_univ_iff_exists_notMem S |>.mp hS
  refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha => Units.ext ?_
  rcases p with v | w
  · obtain ⟨b, hb⟩ := ha.1 v hp
    rw [pow_zero, ← map_one (algebraMap K _)] at hb
    exact (FaithfulSMul.algebraMap_injective K _ hb).symm
  · obtain ⟨b, hb⟩ := ha.2 w hp
    rw [pow_zero, ← map_one (algebraMap K _)] at hb
    exact (FaithfulSMul.algebraMap_injective K _ hb).symm

/-- Test (holds): `2 ≠ 0` holds over `ℚ`, so it satisfies the local-global principle.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry (Fall 2013), Lecture 9, Theorem 9.10;
Nguyễn, Non-abelian descent types, arXiv:2401.00340; Stein, Algebraic Number Theory, a Computational
Approach (2012), 14.2.4.
Catalogue: nt-def-local-global-principle. -/
theorem satisfiesLocalGlobalPrinciple_two_ne_zero :
    SatisfiesLocalGlobalPrinciple ℚ (fun L _ _ => (2 : L) ≠ 0) :=
  fun _ => two_ne_zero

/-- Test (fails, the usual kind): ⸢`L` is uncountable⸣ holds over every completion of `ℚ`,
finite (`ℚ_p`) and infinite (`ℝ`), but not over `ℚ`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry (Fall 2013), Lecture 9, Theorem 9.10;
Nguyễn, Non-abelian descent types, arXiv:2401.00340; Stein, Algebraic Number Theory, a Computational
Approach (2012), 14.2.4.
Catalogue: nt-def-local-global-principle. -/
theorem not_satisfiesLocalGlobalPrinciple_not_countable :
    ¬ SatisfiesLocalGlobalPrinciple ℚ (fun L _ _ => ¬ Countable L) := by
  intro h
  refine h ⟨fun v => not_countable_adicCompletion_rat v, fun w hc => ?_⟩ inferInstance
  obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
  have : Countable ℝ :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).surjective.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- Local ⇒ global only: ⸢`L` is countable⸣ satisfies the principle vacuously, because it fails
over `ℚ_∞ = ℝ`, although it holds over `ℚ`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry (Fall 2013), Lecture 9, Theorem 9.10;
Nguyễn, Non-abelian descent types, arXiv:2401.00340; Stein, Algebraic Number Theory, a Computational
Approach (2012), 14.2.4.
Catalogue: nt-def-local-global-principle. -/
theorem satisfiesLocalGlobalPrinciple_countable :
    SatisfiesLocalGlobalPrinciple ℚ (fun L _ _ => Countable L) := by
  rintro ⟨-, h⟩
  have hc := h Rat.infinitePlace
  have : Countable ℝ :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).surjective.countable
  exact absurd Set.countable_univ Cardinal.not_countable_real

/-- A finite place decides: the property that `3` is a square holds over `ℝ` and fails over `ℚ`,
but it satisfies the principle, because it also fails over `ℚ_3`.
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry (Fall 2013), Lecture 9, Theorem 9.10;
Nguyễn, Non-abelian descent types, arXiv:2401.00340; Stein, Algebraic Number Theory, a Computational
Approach (2012), 14.2.4.
Catalogue: nt-def-local-global-principle. -/
theorem satisfiesLocalGlobalPrinciple_sq_eq_three :
    SatisfiesLocalGlobalPrinciple ℚ (fun L _ _ => ∃ x : L, x ^ 2 = 3) := by
  rintro ⟨h, -⟩
  obtain ⟨b, hb⟩ := h (Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩)
  exact absurd (hb.trans (map_ofNat _ 3).symm)
    (sq_ne_three_adicCompletion_rat _ primesEquiv_symm_three b)

/-- Test (holds): the Hasse principle holds for `ℂ/ℂ`, since every finite extension of `ℂ` is
`ℂ` and the norm is the identity.
See more: milne-adt, §A, unnumbered, prose before Proposition A.13.
Catalogue: nt-def-hasse-principle-2. -/
theorem satisfiesHassePrinciple_complex : FunctionField.SatisfiesHassePrinciple ℂ ℂ := by
  intro F _ _ _ _ _ a _
  have hb : Function.Bijective (algebraMap ℂ F) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hrank : Module.finrank ℂ F = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId ℂ F) hb).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  exact ⟨algebraMap ℂ F a, by rw [Algebra.norm_algebraMap, hrank, pow_one]⟩

/-- Test (fails): the Hasse principle fails for `ℝ/ℝ`. `ℝ` has no places over itself, so `-1` is
locally a norm everywhere from the cyclic extension `ℂ/ℝ`, but `-1` is not a norm `|z|^2`.
See more: milne-adt, §A, unnumbered, prose before Proposition A.13.
Catalogue: nt-def-hasse-principle-2. -/
theorem not_satisfiesHassePrinciple_real : ¬ FunctionField.SatisfiesHassePrinciple ℝ ℝ := by
  intro h
  have := isGalois_real_complex
  have := isCyclic_real_complex
  have := isEmpty_place_self ℝ
  obtain ⟨y, hy⟩ := h ℂ (-1) (fun v => isEmptyElim v)
  rw [Algebra.norm_complex_apply, Units.val_neg, Units.val_one] at hy
  linarith [Complex.normSq_nonneg y]

/-- Characterisation through the local-norm clause: a global norm is a local norm everywhere
(`1 ⊗ y` has norm `N(y)`), so the Hasse principle says that being a local norm at every place is
equivalent to being a global norm.
See more: milne-adt, §A, unnumbered, prose before Proposition A.13.
Catalogue: nt-def-hasse-principle-2. -/
theorem satisfiesHassePrinciple_iff (k K : Type u) [Field k] [Field K] [Algebra k K] :
    FunctionField.SatisfiesHassePrinciple k K ↔
      ∀ (F : Type u) [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
        [IsCyclic (F ≃ₐ[K] F)] (a : Kˣ),
        ((∀ v : FunctionField.Place k K, ∃ x : v.Completion ⊗[K] F,
          Algebra.norm v.Completion x = algebraMap K v.Completion a) ↔
          ∃ y : F, Algebra.norm K y = a) := by
  refine ⟨fun h F _ _ _ _ _ a => ⟨h F a, ?_⟩, fun h F _ _ _ _ _ a => (h F a).mp⟩
  rintro ⟨y, hy⟩ v
  exact ⟨1 ⊗ₜ y, by rw [norm_one_tmul, hy]⟩

