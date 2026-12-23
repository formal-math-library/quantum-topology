import Canon.NumberTheory.Automorphic.ArithmeticCohomology.Generic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.Int

noncomputable section

open Polynomial IsDedekindDomain NumberField

namespace GenericMaximalIdealSanity

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `𝔽̄_5`. -/
abbrev K5 : Type := AlgebraicClosure (ZMod 5)

/-- The maximal ideal `(5) ⊂ ℤ`. -/
abbrev m5 : Ideal ℤ := Ideal.span {(5 : ℤ)}

theorem m5_isMaximal : m5.IsMaximal := by
  have h := Int.ideal_span_isMaximal_of_prime 5
  simp only [Nat.cast_ofNat] at h
  exact h

theorem intCast_K5_eq_zero_of_mem (a : ℤ) (h : a ∈ m5) : (Int.castRingHom K5) a = 0 := by
  rw [Ideal.mem_span_singleton] at h
  rw [eq_intCast, CharP.intCast_eq_zero_iff K5 5]
  exact_mod_cast h

/-- The embedding `ℤ/(5) ↪ 𝔽̄_5`. -/
def residueEmb : ℤ ⧸ m5 →+* K5 :=
  Ideal.Quotient.lift m5 (Int.castRingHom K5) intCast_K5_eq_zero_of_mem

/-- The embedding `ℤ/(0) = ℤ → 𝔽̄_5` (for the non-maximal ideal `0`). -/
def botEmb : ℤ ⧸ (⊥ : Ideal ℤ) →+* K5 :=
  Ideal.Quotient.lift ⊥ (Int.castRingHom K5) fun a h => by
    rw [Ideal.mem_bot.mp h, map_zero]

theorem natCast_K5_ne_zero {n : ℕ} (h : ¬ 5 ∣ n) : (n : K5) ≠ 0 := by
  rwa [Ne, CharP.cast_eq_zero_iff K5 5]

theorem five_K5 : (5 : K5) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K5 5

theorem heckePolynomial_two {K : Type*} [CommRing K] (q : ℕ) (t : ℕ → K) :
    heckePolynomial 2 q t = X ^ 2 - C (t 1) * X + C ((q : K) * t 2) := by
  simp only [heckePolynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, mul_one,
    Nat.choose_one_right, map_mul, map_neg, map_one, map_pow, neg_one_mul, even_two,
    Even.neg_one_pow, one_mul, Nat.choose]
  ring

theorem roots_heckePolynomial_two (m : Ideal ℤ) (ι : ℤ ⧸ m →+* K5) (q : ℕ) (t : ℕ → ℤ)
    (a b : K5) (h1 : ι (Ideal.Quotient.mk m (t 1)) = a + b)
    (h2 : (q : K5) * ι (Ideal.Quotient.mk m (t 2)) = a * b) :
    (heckePolynomial 2 q fun i => ι (Ideal.Quotient.mk m (t i))).roots = {a} + {b} := by
  rw [heckePolynomial_two, h1, h2,
    show X ^ 2 - C (a + b) * X + C (a * b) = (X - C a) * (X - C b) by
      simp only [map_add, map_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]

theorem residueEmb_mk (a : ℤ) : residueEmb (Ideal.Quotient.mk m5 a) = (a : K5) := by
  rw [residueEmb, Ideal.Quotient.lift_mk, eq_intCast]

/-- A place of `ℚ` above `5`. -/
theorem exists_heightOneSpectrum_rat_five :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), ((5 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  have hu : ¬ IsUnit ((5 : ℕ) : 𝓞 ℚ) := fun h => by
    have h' := h.map Rat.ringOfIntegersEquiv
    rw [map_natCast, Int.isUnit_iff] at h'
    omega
  have h0 : ((5 : ℕ) : 𝓞 ℚ) ≠ 0 := fun h => by
    have h' := congrArg Rat.ringOfIntegersEquiv h
    rw [map_natCast, map_zero] at h'
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _
    fun h => hu (Ideal.span_singleton_eq_top.mp h)
  have hmem : ((5 : ℕ) : 𝓞 ℚ) ∈ M := hle (Ideal.mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun hb => h0 (by rw [hb] at hmem; exact Ideal.mem_bot.mp hmem)⟩, hmem⟩

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `𝔽̄_3`. -/
abbrev K3 : Type := AlgebraicClosure (ZMod 3)

/-- The maximal ideal `(3) ⊂ ℤ`. -/
abbrev m3 : Ideal ℤ := Ideal.span {(3 : ℤ)}

theorem m3_isMaximal : m3.IsMaximal := by
  have h := Int.ideal_span_isMaximal_of_prime 3
  simp only [Nat.cast_ofNat] at h
  exact h

theorem intCast_K3_eq_zero_of_mem (a : ℤ) (h : a ∈ m3) : (Int.castRingHom K3) a = 0 := by
  rw [Ideal.mem_span_singleton] at h
  rw [eq_intCast, CharP.intCast_eq_zero_iff K3 3]
  exact_mod_cast h

/-- The embedding `ℤ/(3) ↪ 𝔽̄_3`. -/
def residueEmb3 : ℤ ⧸ m3 →+* K3 :=
  Ideal.Quotient.lift m3 (Int.castRingHom K3) intCast_K3_eq_zero_of_mem

theorem residueEmb3_mk (a : ℤ) : residueEmb3 (Ideal.Quotient.mk m3 a) = (a : K3) := by
  rw [residueEmb3, Ideal.Quotient.lift_mk, eq_intCast]

theorem three_K3 : (3 : K3) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K3 3

theorem two_K3_ne_zero : (2 : K3) ≠ 0 := by
  have h : ((2 : ℕ) : K3) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff K3 3]; norm_num
  exact_mod_cast h

theorem roots_heckePolynomial_two_field {K : Type*} [Field K] (m : Ideal ℤ) (ι : ℤ ⧸ m →+* K)
    (q : ℕ) (t : ℕ → ℤ) (a b : K) (h1 : ι (Ideal.Quotient.mk m (t 1)) = a + b)
    (h2 : (q : K) * ι (Ideal.Quotient.mk m (t 2)) = a * b) :
    (heckePolynomial 2 q fun i => ι (Ideal.Quotient.mk m (t i))).roots = {a} + {b} := by
  rw [heckePolynomial_two, h1, h2,
    show X ^ 2 - C (a + b) * X + C (a * b) = (X - C a) * (X - C b) by
      simp only [map_add, map_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]

/-- The residue field of `ℚ` at a place above `5` has `5` elements (`q_v = 5`). -/
theorem natCard_quotient_rat_five (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((5 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = 5 := by
  have hJ : Ideal.span {((5 : ℕ) : ℤ)} = v.asIdeal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
    refine (Int.ideal_span_isMaximal_of_prime 5).eq_of_le
      (Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, ← map_natCast Rat.ringOfIntegersEquiv]
    exact Ideal.mem_map_of_mem _ hv
  rw [Nat.card_congr ((Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv hJ).toEquiv.trans
    (Int.quotientSpanNatEquivZMod 5).toEquiv), Nat.card_zmod]

/-- Hecke operators `T₁ = 0`, `T₂ = 4`: at `q = 11` the Hecke polynomial mod `5` is
`X² + 44 ≡ (X − 1)(X − 4)`. -/
def tEleven (i : ℕ) : ℤ := if i = 1 then 0 else 4

/-- Hecke operators `T₁ = 4`, `T₂ = 4`: at `q = 2` the Hecke polynomial mod `5` is
`X² − 4X + 8 ≡ (X − 1)(X − 3)`. -/
def tRatio (_ : ℕ) : ℤ := 4

/-- Hecke operators `T₁ = 2`, `T₂ = 3`: at `q = 2` the Hecke polynomial mod `5` is
`X² − 2X + 6 ≡ (X − 1)²`. -/
def tRepeated (i : ℕ) : ℤ := i + 1

/-- `(5) ⊂ ℤ` is generic at a place with `q = 11` when the Hecke polynomial reduces to
`(X − 1)(X − 4)` over `𝔽̄_5`: the ratios `4, 4⁻¹ = 4` avoid `{1, 11 ≡ 1}` — although
`q ≡ 1 (mod 5)`, a root is never compared with itself. -/
theorem isDecomposedGenericAt_eleven : m5.IsDecomposedGenericAt residueEmb 2 11 tEleven := by
  have hr := roots_heckePolynomial_two m5 residueEmb 11 tEleven 1 4
    (by
      rw [residueEmb_mk]; simp only [tEleven, if_true, Int.cast_zero]
      linear_combination -five_K5)
    (by rw [residueEmb_mk]; simp only [tEleven, OfNat.ofNat_ne_one, if_false]; push_cast
        linear_combination 8 * five_K5)
  have h14 : (1 : K5) ≠ 4 := fun h => natCast_K5_ne_zero (n := 3) (by norm_num)
    (by push_cast; linear_combination -h)
  refine ⟨?_, ?_, m5_isMaximal⟩
  · rw [hr, Multiset.singleton_add, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨h14, Multiset.nodup_singleton _⟩
  · rw [hr]
    simp only [Multiset.mem_add, Multiset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact fun h => natCast_K5_ne_zero (n := 43) (by norm_num)
        (by push_cast; linear_combination -h)
    · exact fun h => natCast_K5_ne_zero (n := 7) (by norm_num) (by push_cast; linear_combination -h)
    · exact absurd rfl hxy

/-- Non-instance: `(5)` is not generic at `q = 2` when the Hecke polynomial reduces to
`(X − 1)(X − 3)`: `1 / 3 = 2 = q` in `𝔽_5`. -/
theorem not_isDecomposedGenericAt_ratio : ¬ m5.IsDecomposedGenericAt residueEmb 2 2 tRatio := by
  have hr := roots_heckePolynomial_two m5 residueEmb 2 tRatio 1 3
    (by rw [residueEmb_mk]; simp only [tRatio, Int.cast_ofNat]; ring)
    (by rw [residueEmb_mk]; simp only [tRatio, Int.cast_ofNat]; push_cast
        linear_combination five_K5)
  rintro ⟨-, h, -⟩
  rw [hr] at h
  refine h 1 (by simp only [Multiset.mem_add, Multiset.mem_singleton, true_or]) 3
    (by simp only [Multiset.mem_add, Multiset.mem_singleton, or_true])
    (fun h13 => natCast_K5_ne_zero (n := 2) (by norm_num)
      (by push_cast; linear_combination -h13)) ?_
  push_cast
  linear_combination -five_K5

/-- Hecke operators `T₁ = 0`, `T₂ = 2`: at `q = 4` the Hecke polynomial mod `5` is
`X² + 8 ≡ X² − 2`, irreducible over `𝔽_5`, with the roots `±√2` in `𝔽̄_5`. -/
def tNegOne (i : ℕ) : ℤ := if i = 1 then 0 else 2

/-- Non-instance: `(5)` is not generic at `q = 4` when the Hecke polynomial reduces to `X² − 2`:
its roots `±√2` lie in `𝔽̄_5`, not in `𝔽_5`, and their ratio is `−1 = 4 = q`. Over `𝔽_5` itself
the polynomial has no roots and the condition would hold vacuously; this is the case that
separates an algebraically closed coefficient field from a non-closed one. -/
theorem not_isDecomposedGenericAt_ratio_neg_one :
    ¬ m5.IsDecomposedGenericAt residueEmb 2 4 tNegOne := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K5) two_pos
  have hr := roots_heckePolynomial_two m5 residueEmb 4 tNegOne s (-s)
    (by rw [residueEmb_mk]; simp only [tNegOne, if_true, Int.cast_zero]; ring)
    (by
      rw [residueEmb_mk]; simp only [tNegOne, OfNat.ofNat_ne_one, if_false]; push_cast
      linear_combination hs + 2 * five_K5)
  have hs0 : s ≠ 0 := fun h0 => natCast_K5_ne_zero (n := 2) (by norm_num)
    (by push_cast; rw [← hs, h0]; ring)
  have hsn : s ≠ -s := fun h => hs0 (by
    have h2 : ((2 : ℕ) : K5) * s = 0 := by push_cast; linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (natCast_K5_ne_zero (n := 2) (by norm_num)))
  rintro ⟨-, h, -⟩
  rw [hr] at h
  refine h s (by simp only [Multiset.mem_add, Multiset.mem_singleton, true_or]) (-s)
    (by simp only [Multiset.mem_add, Multiset.mem_singleton, or_true]) hsn ?_
  push_cast
  linear_combination s * five_K5

/-- Non-instance: `(5)` is not generic when the Hecke polynomial reduces to `(X − 1)²`: the ratio
`1 / 1 = 1` of the two (equal) roots is excluded. -/
theorem not_isDecomposedGenericAt_repeated :
    ¬ m5.IsDecomposedGenericAt residueEmb 2 2 tRepeated := by
  have hr := roots_heckePolynomial_two m5 residueEmb 2 tRepeated 1 1
    (by rw [residueEmb_mk]; simp only [tRepeated]; push_cast; ring)
    (by rw [residueEmb_mk]; simp only [tRepeated]; push_cast; linear_combination five_K5)
  rintro ⟨h, -, -⟩
  rw [hr, Multiset.singleton_add, Multiset.nodup_cons] at h
  exact h.1 (Multiset.mem_singleton_self 1)

/-- Non-instance: the non-maximal ideal `0 ⊂ ℤ` is not generic, although its Hecke polynomial
`X² + 44` also has the roots `1, 4` over `𝔽̄_5`. -/
theorem not_isDecomposedGenericAt_bot :
    ¬ (⊥ : Ideal ℤ).IsDecomposedGenericAt botEmb 2 11 tEleven := by
  rintro ⟨-, -, h⟩
  exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr h)

/-- Hecke operators `T₁ = 0`, `T₂ = 1` at every place of `ℚ`: at a place `v ∣ 5`, where
`q_v = 5`, the Hecke polynomial mod `3` is `X² + 5 ≡ X² − 1 = (X − 1)(X + 1)`. -/
def tAboveFive (_ : HeightOneSpectrum (𝓞 ℚ)) (i : ℕ) : ℤ := if i = 1 then 0 else 1

/-- Test (non-instance, in the source's regime: `ℓ = 3 ≠ p = 5`, nonzero roots): over `ℚ`,
`(3) ⊂ ℤ` is not generic above `5` when `T₁ = 0`, `T₂ = 1`: at the place `v ∣ 5` the residue
field has `q_v = 5` elements, the Hecke polynomial reduces to `(X − 1)(X + 1)` over `𝔽̄_3`, and
the roots `1`, `−1 = 2 = 5 · 1 = q_v · 1` have ratio `q_v`. With `q_v` read as `1` the Hecke
polynomial would be `X² + 1`, with roots `±√−1` of ratio `−1 ∉ {1}`, and `(3)` would be generic. -/
theorem not_isDecomposedGenericAbove_rat_five :
    ¬ m3.IsDecomposedGenericAbove ℚ residueEmb3 2 5 tAboveFive := by
  obtain ⟨v, hv⟩ := exists_heightOneSpectrum_rat_five
  intro h
  obtain ⟨-, h, -⟩ := h.2.2.2 v hv
  rw [natCard_quotient_rat_five v hv] at h
  have hr := roots_heckePolynomial_two_field m3 residueEmb3 5 (tAboveFive v) 1 (-1)
    (by rw [residueEmb3_mk]; simp only [tAboveFive, if_true, Int.cast_zero]; ring)
    (by
      rw [residueEmb3_mk]; simp only [tAboveFive, OfNat.ofNat_ne_one, if_false]; push_cast
      linear_combination 2 * three_K3)
  rw [hr] at h
  refine h (-1) (by simp only [Multiset.mem_add, Multiset.mem_singleton, or_true]) 1
    (by simp only [Multiset.mem_add, Multiset.mem_singleton, true_or])
    (fun h11 => two_K3_ne_zero (by linear_combination -h11)) ?_
  push_cast
  linear_combination -2 * three_K3

/-- A place above a prime number `p` lies over the ideal `(p)` of `ℤ`. -/
theorem liesOver_of_natCast_mem {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have := v.isPrime
  refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible).eq_of_le
      (inferInstance : (v.asIdeal.under ℤ).IsPrime).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
  rw [SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap]
  simpa using hv

/-- The residue fields above a prime that splits completely have `p` elements. -/
theorem natCard_quotient_of_splitsCompletelyIn {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (h : (Ideal.span {(p : ℤ)}).SplitsCompletelyIn (𝓞 F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    Nat.card (𝓞 F ⧸ v.asIdeal) = p := by
  have := v.isPrime
  have := liesOver_of_natCast_mem hp v hv
  have h1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.asIdeal
  rw [(h v.asIdeal ⟨v.isPrime, this⟩).2, pow_one, Int.natAbs_natCast, Ideal.absNorm_apply,
    Submodule.cardQuot_apply] at h1
  exact h1.symm

/-- The source's form of the condition: `p` is a prime other than `ℓ` that splits completely in
`F`, and at every `v ∣ p` the ratios of the roots avoid `1` and `p`. -/
theorem isDecomposedGenericAbove_iff {T : Type*} [CommRing T] (𝔪 : Ideal T) {k : Type*} [Field k]
    [IsAlgClosed k] (F : Type*) [Field F] [NumberField F] (ι : T ⧸ 𝔪 →+* k) (n p : ℕ)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → T) :
    𝔪.IsDecomposedGenericAbove F ι n p t ↔
      p.Prime ∧ ringChar k ≠ p ∧ (Ideal.span {(p : ℤ)}).SplitsCompletelyIn (𝓞 F) ∧
        ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
          𝔪.IsDecomposedGenericAt ι n p (t v) := by
  have key (hp : p.Prime) : (p : k) ≠ 0 ↔ ringChar k ≠ p := by
    rw [Ne, ringChar.spec, Nat.dvd_prime hp, not_or]
    exact ⟨fun h => h.2, fun h => ⟨CharP.ringChar_ne_one, h⟩⟩
  refine and_congr_right fun hp => and_congr (key hp) (and_congr_right fun hs => ?_)
  refine forall₂_congr fun v hv => ?_
  rw [natCard_quotient_of_splitsCompletelyIn hp hs v hv]

/-- `p = ℓ` is excluded: over a field of characteristic `p` nothing is generic above `p`. -/
theorem not_isDecomposedGenericAbove_of_charP {T : Type*} [CommRing T] (𝔪 : Ideal T) {k : Type*}
    [Field k] [IsAlgClosed k] (F : Type*) [Field F] [NumberField F] (ι : T ⧸ 𝔪 →+* k) (n p : ℕ)
    [CharP k p] (t : HeightOneSpectrum (𝓞 F) → ℕ → T) : ¬ 𝔪.IsDecomposedGenericAbove F ι n p t :=
  fun h => h.2.1 (CharP.cast_eq_zero k p)

/-- `p` is a prime number: nothing is generic above `1`, although no place lies above `1`. -/
theorem not_isDecomposedGenericAbove_one {T : Type*} [CommRing T] (𝔪 : Ideal T) {k : Type*}
    [Field k] [IsAlgClosed k] (F : Type*) [Field F] [NumberField F] (ι : T ⧸ 𝔪 →+* k) (n : ℕ)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → T) : ¬ 𝔪.IsDecomposedGenericAbove F ι n 1 t :=
  fun h => Nat.not_prime_one h.1

/-- `ℤ` has the prime ideal `(3)`. -/
theorem isPrime_span_three : (Ideal.span {((3 : ℕ) : ℤ)}).IsPrime :=
  (PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Nat.prime_three).irreducible).isPrime

/-- `5` splits completely in `ℚ(i)`. -/
theorem splitsCompletelyIn_five :
    (Ideal.span {((5 : ℕ) : ℤ)}).SplitsCompletelyIn (𝓞 (CyclotomicField 4 ℚ)) := by
  intro P hP
  have := hP.1
  have := hP.2
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 5 _ P (m := 4) (by decide),
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 5 _ P (m := 4) (by decide),
    show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one]
  exact ⟨rfl, rfl⟩

/-- Hecke operators `T₁ = 2`, `T₂ = 1` at every place: at `q = 5` the Hecke polynomial mod `3` is
`X² - 2X + 5`, with the roots `1 ± i` in `𝔽_9`. -/
def tSplit (i : ℕ) : ℤ := if i = 1 then 2 else 1

/-- `(3) ⊂ ℤ` is generic above `5` over the imaginary quadratic field `ℚ(i)`, in which `5`
splits, when the roots of the Hecke polynomial at both places above `5` are `1 ± i ∈ 𝔽_9`: their
ratios `±i` avoid `1` and `5 = -1`. -/
theorem isDecomposedGenericAbove_cyclotomicFour :
    m3.IsDecomposedGenericAbove (CyclotomicField 4 ℚ) residueEmb3 2 5 fun _ => tSplit := by
  refine ⟨Nat.prime_five, fun h => two_K3_ne_zero ?_, splitsCompletelyIn_five, fun v hv => ?_⟩
  · push_cast at h
    linear_combination h - three_K3
  rw [natCard_quotient_of_splitsCompletelyIn Nat.prime_five splitsCompletelyIn_five v hv]
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K3) two_pos
  have hr := roots_heckePolynomial_two_field m3 residueEmb3 5 tSplit (1 + i) (1 - i)
    (by rw [residueEmb3_mk]; simp only [tSplit, if_true, Int.cast_ofNat]; ring)
    (by
      rw [residueEmb3_mk]; simp only [tSplit, OfNat.ofNat_ne_one, if_false]; push_cast
      linear_combination hi + three_K3)
  have hi0 : i ≠ 0 := fun h0 => two_K3_ne_zero (by
    rw [h0] at hi
    linear_combination 2 * hi)
  have h1 : 1 + i ≠ 1 - i := fun h => hi0
    ((mul_eq_zero.mp (by linear_combination h : (2 : K3) * i = 0)).resolve_left two_K3_ne_zero)
  have h2 : (2 : K3) ≠ 0 := two_K3_ne_zero
  refine ⟨?_, ?_, m3_isMaximal⟩
  · rw [hr, Multiset.singleton_add, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨h1, Multiset.nodup_singleton _⟩
  · rw [hr]
    simp only [Multiset.mem_add, Multiset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact fun h => h2 (by push_cast at h; linear_combination h + (2 - 2 * i) * three_K3)
    · exact fun h => h2 (by push_cast at h; linear_combination h + (2 + 2 * i) * three_K3)
    · exact absurd rfl hxy

/-- Hecke operators `T₁ = 0`, `T₂ = 3`: at `q = 3` the Hecke polynomial mod `5` is
`X² + 9 = (X - 1)(X - 4)`. -/
def tRamified (i : ℕ) : ℤ := if i = 1 then 0 else 3

/-- `(5) ⊂ ℤ` is decomposed generic at a place with `q = 3` for the Hecke operators `tRamified`. -/
theorem isDecomposedGenericAt_three : m5.IsDecomposedGenericAt residueEmb 2 3 tRamified := by
  have hr := roots_heckePolynomial_two m5 residueEmb 3 tRamified 1 4
    (by
      rw [residueEmb_mk]; simp only [tRamified, if_true, Int.cast_zero]
      linear_combination -five_K5)
    (by rw [residueEmb_mk]; simp only [tRamified, OfNat.ofNat_ne_one, if_false]; push_cast
        linear_combination five_K5)
  have h14 : (1 : K5) ≠ 4 := fun h => natCast_K5_ne_zero (n := 3) (by norm_num)
    (by push_cast; linear_combination -h)
  refine ⟨?_, ?_, m5_isMaximal⟩
  · rw [hr, Multiset.singleton_add, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨h14, Multiset.nodup_singleton _⟩
  · rw [hr]
    simp only [Multiset.mem_add, Multiset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact fun h => natCast_K5_ne_zero (n := 11) (by norm_num)
        (by push_cast; linear_combination -h)
    · exact fun h => natCast_K5_ne_zero (n := 1) (by norm_num) (by push_cast; linear_combination h)
    · exact absurd rfl hxy

/-- The one place of `ℚ(ζ₃)` above the ramified prime `3` has `q_v = 3`. -/
theorem natCard_quotient_cyclotomicThree (v : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)))
    (hv : ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) ∈ v.asIdeal) :
    Nat.card (𝓞 (CyclotomicField 3 ℚ) ⧸ v.asIdeal) = 3 := by
  have := v.isPrime
  have := liesOver_of_natCast_mem Nat.prime_three v hv
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have h1 := Ideal.natAbs_pow_inertiaDeg ((3 : ℕ) : ℤ) v.asIdeal
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime 3 _ v.asIdeal, pow_one, Int.natAbs_natCast,
    Ideal.absNorm_apply, Submodule.cardQuot_apply] at h1
  exact h1.symm

/-- Non-instance: the prime `3` ramifies in `ℚ(ζ₃)`, so `(5) ⊂ ℤ` is not generic above it, although
the condition on the roots of the Hecke polynomial holds at the one place above `3`. -/
theorem not_isDecomposedGenericAbove_cyclotomicThree :
    (∀ v : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
      ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) ∈ v.asIdeal → m5.IsDecomposedGenericAt residueEmb 2
        (Nat.card (𝓞 (CyclotomicField 3 ℚ) ⧸ v.asIdeal)) tRamified) ∧
      ¬ m5.IsDecomposedGenericAbove (CyclotomicField 3 ℚ) residueEmb 2 3 fun _ => tRamified := by
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · rw [natCard_quotient_cyclotomicThree v hv]
    exact isDecomposedGenericAt_three
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have := isPrime_span_three
  obtain ⟨⟨P, hP⟩⟩ := (inferInstance :
    Nonempty ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))))
  have := hP.1
  have := hP.2
  have h1 := (h.2.2.1 P hP).1
  rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime 3 _ P] at h1
  exact absurd h1 (by decide)

/-- Non-instance: `3` stays prime in `ℚ(i)`, so nothing is generic above it. -/
theorem not_isDecomposedGenericAbove_cyclotomicFour {T : Type*} [CommRing T] (𝔪 : Ideal T)
    {k : Type*} [Field k] [IsAlgClosed k] (ι : T ⧸ 𝔪 →+* k) (n : ℕ)
    (t : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) → ℕ → T) :
    ¬ 𝔪.IsDecomposedGenericAbove (CyclotomicField 4 ℚ) ι n 3 t := by
  intro h
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have := isPrime_span_three
  obtain ⟨⟨P, hP⟩⟩ := (inferInstance :
    Nonempty ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 (CyclotomicField 4 ℚ))))
  have := hP.1
  have := hP.2
  have h1 := (h.2.2.1 P hP).2
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 _ P (m := 4) (by decide),
    orderOf_eq_one_iff] at h1
  exact absurd h1 (by decide)

end GenericMaximalIdealSanity
