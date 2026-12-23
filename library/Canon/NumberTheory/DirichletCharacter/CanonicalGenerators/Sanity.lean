import Canon.NumberTheory.DirichletCharacter.CanonicalGenerators
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Simproc.Factors

namespace DirichletCharacter.GeneratorSanity

open ZMod

/-- The Dirichlet character of modulus 5 with values in `ZMod 13` sending `2 ↦ 8 = 2 ^ 3`. -/
def chi5 : DirichletCharacter (ZMod 13) 5 where
  toFun a :=
    match a with
    | 0 => 0
    | 1 => 1
    | 2 => 8
    | 3 => 5
    | 4 => 12
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The unit `2` of `ZMod 13`, of order 12. -/
def zeta13 : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

theorem orderOf_two_zmod5 : orderOf (2 : ZMod 5) = 4 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem orderOf_eight_zmod13 : orderOf (8 : ZMod 13) = 4 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem orderOf_twelve_zmod13 : orderOf (12 : ZMod 13) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

theorem orderOf_seven_zmod8 : orderOf (7 : ZMod 8) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

theorem orderOf_five_zmod8 : orderOf (5 : ZMod 8) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

theorem orderOf_neg_one_int : orderOf (-1 : ℤ) = 2 :=
  orderOf_eq_prime (by norm_num) (by norm_num)

theorem orderOf_zeta13 : orderOf zeta13 = 12 := by
  rw [← orderOf_units]
  exact (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem totient_fortyNine : Nat.totient 49 = 42 := by decide +kernel

theorem totient_twentyFive : Nat.totient 25 = 20 := by decide +kernel

open scoped Classical in
theorem minPrimitiveRoot_eq_of {q g : ℕ} (hg2 : 2 ≤ g) (hgq : g < q)
    (hg : IsPrimitiveRoot (g : ZMod q) q.totient)
    (hlt : ∀ n, 2 ≤ n → n < g → ¬ IsPrimitiveRoot (n : ZMod q) q.totient) :
    minPrimitiveRoot q = g := by
  unfold minPrimitiveRoot
  rw [dif_pos ⟨g, hg2, hgq, hg⟩, Nat.find_eq_iff]
  exact ⟨⟨hg2, hgq, hg⟩, fun n hn ⟨h2, _, h⟩ => hlt n h2 hn h⟩

open scoped Classical in
theorem discreteLog_eq_of {R : Type*} [Monoid R] (ζ : Rˣ) (x : R) (k : ℕ)
    (hk : (ζ : R) ^ k = x) (hlt : ∀ j < k, ¬ (ζ : R) ^ j = x) :
    ζ.discreteLog x = (k : ZMod (orderOf ζ)) := by
  unfold Units.discreteLog
  rw [dif_pos ⟨k, hk⟩, (Nat.find_eq_iff _).mpr ⟨hk, hlt⟩]

theorem discreteLog_zeta13_eight :
    zeta13.discreteLog (8 : ZMod 13) = ((3 : ℕ) : ZMod (orderOf zeta13)) :=
  discreteLog_eq_of _ _ 3 (by decide) (by decide)

theorem discreteLog_zeta13_inv_eight :
    zeta13⁻¹.discreteLog (8 : ZMod 13) = ((9 : ℕ) : ZMod (orderOf zeta13⁻¹)) :=
  discreteLog_eq_of _ _ 9 (by decide) (by decide)

/-- Degenerate case: the discrete logarithm of `1` is `0` for every base `ζ`. -/
theorem discreteLog_one {R : Type*} [Monoid R] (ζ : Rˣ) : ζ.discreteLog 1 = 0 := by
  rw [discreteLog_eq_of ζ 1 0 (pow_zero _) fun j hj => absurd hj (Nat.not_lt_zero j),
    Nat.cast_zero]

open scoped Classical in
/-- Degenerate case (junk value): `0` is not a power of the unit `2` of `ZMod 13`, so its discrete
logarithm is `0`. -/
theorem discreteLog_zeta13_zero : zeta13.discreteLog (0 : ZMod 13) = 0 := by
  have h : ¬ ∃ k : ℕ, ((zeta13 : ZMod 13)) ^ k = 0 := by
    rintro ⟨k, hk⟩
    have h1 : ((zeta13 : ZMod 13)) ^ k * ((zeta13⁻¹ : (ZMod 13)ˣ) : ZMod 13) ^ k = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hk, zero_mul] at h1
    exact absurd h1 (by decide)
  unfold Units.discreteLog
  rw [dif_neg h]

/-- The map `a ↦ 1` for `gcd(a, N) = 1`, `0` otherwise, is a Dirichlet character of
modulus `N` over `R`, for every `ζ` and `N`. -/
theorem isCharacterMap_trivial {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ) (N : ℕ) :
    IsCharacterMap ζ N (fun a => if Int.gcd a N = 1 then 1 else 0) := by
  refine ⟨1, fun a => ?_⟩
  dsimp only
  have key : IsUnit (a : ZMod N) ↔ Int.gcd a N = 1 := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  by_cases h : IsUnit (a : ZMod N)
  · rw [dif_pos h, if_pos (key.mp h)]
    simp
  · rw [dif_neg h, if_neg (mt key.mpr h)]

/-- Test (non-instance): a map with `ε(1) = 1` and `ε(5) = -1`, so not a function of
`a mod 4`, is not a Dirichlet character of modulus 4. -/
theorem not_isCharacterMap_of_not_periodic :
    ¬ IsCharacterMap (-1 : ℤˣ) 4
      (fun a => if a = 5 then -1 else if Int.gcd a 4 = 1 then 1 else 0) := by
  rintro ⟨f, hf⟩
  have h15 : ((5 : ℤ) : ZMod 4) = ((1 : ℤ) : ZMod 4) := by decide
  have h1 := hf 1
  have h5 := hf 5
  rw [h15, ← h1] at h5
  norm_num at h5

/-- Agreement: a Mathlib Dirichlet character with values in `⟨ζ⟩`, read as a map `ℤ → R`, is a
Dirichlet character in the sense of Definition 4.1. -/
theorem isCharacterMap_of_mem_valuedInZPowers {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ)
    {N : ℕ} (χ : DirichletCharacter R N) (hχ : χ ∈ valuedInZPowers ζ N) :
    IsCharacterMap ζ N (fun a => χ a) := by
  refine ⟨(MulChar.mulEquivToUnitHom χ).codRestrict (Subgroup.zpowers ζ) hχ, fun a => ?_⟩
  split_ifs with h
  · simp [MulChar.coe_equivToUnitHom]
  · exact χ.map_nonunit h

/-- Mathlib's character `χ₈` lies in `D(8, ℤ)` for `ζ = -1`. -/
theorem chi8_mem_valuedInZPowers : χ₈ ∈ valuedInZPowers (-1 : ℤˣ) 8 := by
  have hall : ∀ x : ℤˣ, x ∈ Subgroup.zpowers (-1 : ℤˣ) := fun x => by
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  show ∀ u : (ZMod 8)ˣ, MulChar.mulEquivToUnitHom χ₈ u ∈ Subgroup.zpowers (-1)
  exact fun u => hall _

/-- Degenerate case: with `ζ = 1`, `D(N,R)` is the trivial group. -/
theorem valuedInZPowers_one {R : Type*} [CommMonoidWithZero R] (N : ℕ) :
    valuedInZPowers (1 : Rˣ) N = ⊥ := by
  ext χ
  rw [Subgroup.mem_bot]
  constructor
  · intro h
    apply MulChar.mulEquivToUnitHom.injective
    rw [map_one]
    refine MonoidHom.ext fun u => ?_
    have hu : MulChar.mulEquivToUnitHom χ u ∈ Subgroup.zpowers (1 : Rˣ) := h u
    rwa [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hu
  · rintro rfl
    exact one_mem _

/-- Test (worked example): the minimal generator of `(ℤ/49ℤ)ˣ` is `3`. -/
theorem minPrimitiveRoot_fortyNine : minPrimitiveRoot 49 = 3 := by
  refine minPrimitiveRoot_eq_of (by norm_num) (by norm_num) ?_ fun n h2 h3 hn => ?_
  · rw [totient_fortyNine, Nat.cast_ofNat]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
      (by decide +kernel : ∀ l, l < 42 → 0 < l → (3 : ZMod 49) ^ l ≠ 1) l hl h0
  · obtain rfl : n = 2 := by omega
    rw [totient_fortyNine, Nat.cast_ofNat] at hn
    have h21 := (hn.pow_eq_one_iff_dvd 21).mp (by decide)
    omega

/-- Test (worked example): the minimal generator of `(ℤ/25ℤ)ˣ` is `2`. -/
theorem minPrimitiveRoot_twentyFive : minPrimitiveRoot 25 = 2 := by
  refine minPrimitiveRoot_eq_of (by norm_num) (by norm_num) ?_ fun n h2 h3 _ => by omega
  rw [totient_twentyFive, Nat.cast_ofNat]
  exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
    (by decide +kernel : ∀ l, l < 20 → 0 < l → (2 : ZMod 25) ^ l ≠ 1) l hl h0

/-- The minimal generator of `(ℤ/5ℤ)ˣ` is `2`. -/
theorem minPrimitiveRoot_five : minPrimitiveRoot 5 = 2 := by
  refine minPrimitiveRoot_eq_of (by norm_num) (by norm_num) ?_ fun n h2 h3 _ => by omega
  rw [Nat.totient_prime (by norm_num), Nat.cast_ofNat]
  exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
    (by decide : ∀ l, l < 4 → 0 < l → (2 : ZMod 5) ^ l ≠ 1) l hl h0

/-- The minimal generator of `(ℤ/3ℤ)ˣ` is `2`. -/
theorem minPrimitiveRoot_three : minPrimitiveRoot 3 = 2 := by
  refine minPrimitiveRoot_eq_of (by norm_num) (by norm_num) ?_ fun n h2 h3 _ => by omega
  rw [Nat.totient_prime Nat.prime_three, Nat.cast_ofNat]
  exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
    (by decide : ∀ l, l < 2 → 0 < l → (2 : ZMod 3) ^ l ≠ 1) l hl h0

/-- The CRT lift of `-1 mod 4` to `ZMod 100` that is `1 mod 25` is `51`. -/
theorem crtLift_hundred_four : crtLift 100 4 3 = 51 := by decide +kernel

/-- The CRT lift of `2 mod 25` to `ZMod 200` that is `1 mod 8` is `177`. -/
theorem crtLift_twoHundred_twentyFive : crtLift 200 25 2 = 177 := by decide +kernel

/-- Degenerate case: `(ℤ/1ℤ)ˣ` is trivial and has no canonical generators. -/
theorem canonicalUnitGenerators_one : canonicalUnitGenerators 1 = [] := by
  simp [canonicalUnitGenerators]

/-- Degenerate case: `(ℤ/2ℤ)ˣ` is the trivial cyclic group `C₀ = ⟨1⟩`; `2 ∥ 2` contributes the
single canonical generator `1`. -/
theorem canonicalUnitGenerators_two : canonicalUnitGenerators 2 = [1] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 2 = [2] by simp]
  decide +kernel

/-- For `N = 6 = 2 · 3` with `2 ∥ 6`, the prime `2` contributes the trivial generator `1` and the
prime `3` contributes the lift `5` of `2 mod 3`, so the canonical generators are `[1, 5]`. -/
theorem canonicalUnitGenerators_six : canonicalUnitGenerators 6 = [1, 5] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 6 = [2, 3] by simp]
  show [crtLift 6 2 1, crtLift 6 3 (minPrimitiveRoot 3)] = _
  rw [minPrimitiveRoot_three]
  decide +kernel

/-- The canonical generators of `(ℤ/8ℤ)ˣ` are `-1 = 7` and then `5`. -/
theorem canonicalUnitGenerators_eight : canonicalUnitGenerators 8 = [7, 5] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 8 = [2, 2, 2] by simp]
  decide +kernel

/-- The canonical generator of `(ℤ/5ℤ)ˣ` is `2`. -/
theorem canonicalUnitGenerators_five : canonicalUnitGenerators 5 = [2] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 5 = [5] by simp]
  show [crtLift 5 5 (minPrimitiveRoot 5)] = _
  rw [minPrimitiveRoot_five]
  decide +kernel

/-- Test (worked example): the canonical generators of `(ℤ/100ℤ)ˣ` are `[51, 77]`. -/
theorem canonicalUnitGenerators_hundred : canonicalUnitGenerators 100 = [51, 77] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 100 = [2, 2, 5, 5] by simp]
  show [crtLift 100 4 3, crtLift 100 25 (minPrimitiveRoot 25)] = _
  rw [minPrimitiveRoot_twentyFive]
  decide +kernel

/-- Test (worked example): the canonical generators of `(ℤ/200ℤ)ˣ` are `[151, 101, 177]`. -/
theorem canonicalUnitGenerators_twoHundred :
    canonicalUnitGenerators 200 = [151, 101, 177] := by
  rw [canonicalUnitGenerators, show Nat.primeFactorsList 200 = [2, 2, 2, 5, 5] by simp]
  show [crtLift 200 8 7, crtLift 200 8 5, crtLift 200 25 (minPrimitiveRoot 25)] = _
  rw [minPrimitiveRoot_twentyFive]
  decide +kernel

/-- Test (worked example): Algorithm 4.4 outputs `3` for `(ℤ/49ℤ)ˣ`. -/
theorem minGeneratorByPowering_fortyNine : minGeneratorByPowering 49 = 3 := by
  have hpf : Nat.primeFactors 42 = [2, 3, 7].toFinset := by simp [Nat.primeFactors]
  rw [minGeneratorByPowering, totient_fortyNine, hpf]
  decide +kernel

/-- Algorithm 4.4 outputs `2` for `(ℤ/25ℤ)ˣ`, agreeing with `minPrimitiveRoot 25`. -/
theorem minGeneratorByPowering_twentyFive : minGeneratorByPowering 25 = 2 := by
  have hpf : Nat.primeFactors 20 = [2, 5].toFinset := by simp [Nat.primeFactors]
  rw [minGeneratorByPowering, totient_twentyFive, hpf]
  decide +kernel

/-- Algorithm 4.4 outputs `2` for `(ℤ/3ℤ)ˣ`, the smallest odd prime power. -/
theorem minGeneratorByPowering_three : minGeneratorByPowering 3 = 2 := by
  have hpf : Nat.primeFactors 2 = [2].toFinset := by simp [Nat.primeFactors]
  rw [minGeneratorByPowering, Nat.totient_prime Nat.prime_three, hpf]
  decide +kernel

/-- Degenerate case (junk value): for `q = 2` the search range `2 ≤ g < q` is empty, and
Algorithm 4.4 outputs `0`. -/
theorem minGeneratorByPowering_two : minGeneratorByPowering 2 = 0 := by
  rw [minGeneratorByPowering, Nat.sub_self, List.range'_zero, List.find?_nil, Option.getD_none]

/-- The values of `χ₈` at the canonical generators `[7, 5]` of `(ℤ/8ℤ)ˣ` are `[1, -1]`. -/
theorem generatorValues_chi8 : generatorValues χ₈ = [1, -1] := by
  rw [generatorValues, canonicalUnitGenerators_eight]
  decide +kernel

/-- The value of `chi5` at the canonical generator `2` of `(ℤ/5ℤ)ˣ` is `8`. -/
theorem generatorValues_chi5 : generatorValues chi5 = [8] := by
  rw [generatorValues, canonicalUnitGenerators_five]
  decide +kernel

/-- Degenerate case: a character of modulus 1 is represented by the empty list. -/
theorem generatorValues_one {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R 1) :
    generatorValues χ = [] := by
  simp [generatorValues, canonicalUnitGenerators_one]

/-- With `ζ = 2` in `ZMod 13`, `chi5(2) = 8 = ζ ^ 3`, so the exponent vector is `[3]`. -/
theorem generatorLogs_chi5 : generatorLogs zeta13 chi5 = [3] := by
  rw [generatorLogs, generatorValues_chi5, List.map_cons, List.map_nil,
    discreteLog_zeta13_eight, Nat.cast_ofNat]

/-- With `ζ = 2⁻¹ = 7` in `ZMod 13`, `chi5(2) = 8 = ζ ^ 9`, so the exponent vector is `[9]`. -/
theorem generatorLogs_chi5_inv : generatorLogs zeta13⁻¹ chi5 = [9] := by
  rw [generatorLogs, generatorValues_chi5, List.map_cons, List.map_nil,
    discreteLog_zeta13_inv_eight, Nat.cast_ofNat]

/-- Group law: `(chi5 * chi5)(2) = 64 = 12 = ζ ^ 6` with `ζ = 2`, so the exponent vector of the
square is `[6] = [3 + 3]`. -/
theorem generatorLogs_chi5_sq : generatorLogs zeta13 (chi5 * chi5) = [6] := by
  have h : zeta13.discreteLog ((chi5 * chi5) 2) = ((6 : ℕ) : ZMod (orderOf zeta13)) := by
    rw [MulChar.mul_apply, show chi5 2 * chi5 2 = 12 by decide +kernel]
    exact discreteLog_eq_of _ _ 6 (by decide) (by decide)
  rw [generatorLogs, generatorValues, canonicalUnitGenerators_five, List.map_cons, List.map_nil,
    List.map_cons, List.map_nil, h, Nat.cast_ofNat]

/-- Degenerate case: the trivial character of modulus 5 has exponent vector `[0]`, for every `R`
and `ζ`. -/
theorem generatorLogs_one_five {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ) :
    generatorLogs ζ (1 : DirichletCharacter R 5) = [0] := by
  have hu : IsUnit (2 : ZMod 5) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [generatorLogs, generatorValues, canonicalUnitGenerators_five, List.map_cons, List.map_nil,
    List.map_cons, List.map_nil, MulChar.one_apply hu, discreteLog_one]

/-- Degenerate case: a character of modulus 1 has the empty exponent vector. -/
theorem generatorLogs_modulus_one {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ)
    (χ : DirichletCharacter R 1) : generatorLogs ζ χ = [] := by
  rw [generatorLogs, generatorValues_one, List.map_nil]

/-- The local-order vector read as the list of pairs `(dᵢ, bᵢ.val)` over the canonical
generators. -/
theorem ofFn_localOrderVector {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ) {N : ℕ}
    (χ : DirichletCharacter R N) :
    List.ofFn (fun i => ((orderOf (canonicalUnitGenerators N)[i]).gcd (orderOf ζ),
      (localOrderVector ζ χ i).val)) =
      (canonicalUnitGenerators N).map fun g => ((orderOf g).gcd (orderOf ζ),
        (ζ.discreteLog (χ g)).val / (orderOf ζ / (orderOf g).gcd (orderOf ζ)) %
          (orderOf g).gcd (orderOf ζ)) := by
  simp only [localOrderVector, ZMod.val_natCast]
  exact List.ofFn_getElem_eq_map _ fun g => ((orderOf g).gcd (orderOf ζ),
    (ζ.discreteLog (χ g)).val / (orderOf ζ / (orderOf g).gcd (orderOf ζ)) %
      (orderOf g).gcd (orderOf ζ))

/-- With `ζ = 2` of order 12 and the generator `2` of order 4, `chi5(2) = ζ ^ (1 · 12 / 4)`, so
the local-order vector is the single entry `1 ∈ ℤ/4ℤ`. -/
theorem localOrderVector_chi5 :
    List.ofFn (fun i => ((orderOf (canonicalUnitGenerators 5)[i]).gcd (orderOf zeta13),
      (localOrderVector zeta13 chi5 i).val)) = [(4, 1)] := by
  have hv : (zeta13.discreteLog (chi5 2)).val = 3 := by
    rw [show chi5 2 = 8 by decide +kernel, discreteLog_zeta13_eight, ZMod.val_natCast,
      orderOf_zeta13]
  rw [ofFn_localOrderVector, canonicalUnitGenerators_five, List.map_cons, List.map_nil, hv,
    orderOf_two_zmod5, orderOf_zeta13]
  decide +kernel

/-- With `ζ = 2⁻¹` of order 12, `chi5(2) = ζ ^ (3 · 12 / 4)`, so the local-order vector is the
single entry `3 ∈ ℤ/4ℤ`. -/
theorem localOrderVector_chi5_inv :
    List.ofFn (fun i => ((orderOf (canonicalUnitGenerators 5)[i]).gcd (orderOf zeta13⁻¹),
      (localOrderVector zeta13⁻¹ chi5 i).val)) = [(4, 3)] := by
  have hv : (zeta13⁻¹.discreteLog (chi5 2)).val = 9 := by
    rw [show chi5 2 = 8 by decide +kernel, discreteLog_zeta13_inv_eight, ZMod.val_natCast,
      orderOf_inv, orderOf_zeta13]
  rw [ofFn_localOrderVector, canonicalUnitGenerators_five, List.map_cons, List.map_nil, hv,
    orderOf_two_zmod5, orderOf_inv, orderOf_zeta13]
  decide +kernel

/-- Degenerate case: the trivial character of modulus 5 has local-order vector `0`, for every
`R` and `ζ`. -/
theorem localOrderVector_one_five {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ) :
    localOrderVector ζ (1 : DirichletCharacter R 5) = 0 := by
  have hu : ∀ g ∈ canonicalUnitGenerators 5, IsUnit g := by
    rw [canonicalUnitGenerators_five]
    intro g hg
    rw [List.mem_singleton] at hg
    exact hg ▸ isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), by decide⟩
  funext i
  have h1 : (1 : DirichletCharacter R 5) (canonicalUnitGenerators 5)[i] = 1 :=
    MulChar.one_apply (hu _ (List.getElem_mem _))
  simp only [localOrderVector, h1, discreteLog_one, ZMod.val_zero, Nat.zero_div, Nat.cast_zero,
    Pi.zero_apply]

/-- Degenerate case: `(ℤ/2ℤ)ˣ` is trivial, so the local-order vector of a character of modulus 2
is the single entry `0 ∈ ZMod 1`, at the generator `1` of order 1. -/
theorem localOrderVector_two {R : Type*} [CommMonoidWithZero R] (ζ : Rˣ)
    (χ : DirichletCharacter R 2) :
    List.ofFn (fun i => ((orderOf (canonicalUnitGenerators 2)[i]).gcd (orderOf ζ),
      (localOrderVector ζ χ i).val)) = [(1, 0)] := by
  rw [ofFn_localOrderVector, canonicalUnitGenerators_two, List.map_cons, List.map_nil,
    orderOf_one, Nat.gcd_one_left, Nat.mod_one]

/-- Agreement: Algorithm 4.11 applied to the generator values of `χ₈` returns `χ₈(a)` for every
`0 ≤ a < 8`, including `0` at even `a`. -/
theorem evalFromGeneratorValues_chi8 :
    ∀ a : ℕ, a < 8 → evalFromGeneratorValues 8 (generatorValues χ₈) a = χ₈ a := by
  rw [generatorValues_chi8]
  simp only [evalFromGeneratorValues, canonicalUnitGenerators_eight]
  decide +kernel

/-- Agreement: Algorithm 4.11 applied to the generator values of `chi5` returns `chi5(a)` for
every `0 ≤ a < 5`. -/
theorem evalFromGeneratorValues_chi5 :
    ∀ a : ℕ, a < 5 → evalFromGeneratorValues 5 (generatorValues chi5) a = chi5 a := by
  rw [generatorValues_chi5]
  simp only [evalFromGeneratorValues, canonicalUnitGenerators_five]
  decide +kernel

/-- Algorithm 4.14 on the values `[12, 8]` in `ZMod 13`, of orders 2 and 4, returns
`lcm(2, 4) = 4`. -/
theorem orderFromGeneratorValues_mixed : orderFromGeneratorValues [(12 : ZMod 13), 8] = 4 := by
  norm_num [orderFromGeneratorValues, orderOf_eight_zmod13, orderOf_twelve_zmod13]

/-- Algorithm 4.14 on the values `[-1, -1]` in `ℤ` returns `2`. -/
theorem orderFromGeneratorValues_neg_one : orderFromGeneratorValues [(-1 : ℤ), -1] = 2 := by
  norm_num [orderFromGeneratorValues, orderOf_neg_one_int]

/-- Algorithm 4.14 returns `2` as the order of `χ₈`. -/
theorem orderFromGeneratorValues_chi8 : orderFromGeneratorValues (generatorValues χ₈) = 2 := by
  norm_num [generatorValues_chi8, orderFromGeneratorValues, orderOf_neg_one_int]

/-- Degenerate case: Algorithm 4.14 returns `1` as the order of a character of modulus 1. -/
theorem orderFromGeneratorValues_modulus_one {R : Type*} [CommMonoidWithZero R]
    (χ : DirichletCharacter R 1) : orderFromGeneratorValues (generatorValues χ) = 1 := by
  rw [generatorValues_one, orderFromGeneratorValues, List.map_nil, List.foldr_nil]

/-- Agreement: Algorithm 4.13 on the generator values of `χ₈` returns the table of `χ₈`. -/
theorem tabulateFromGeneratorValues_chi8 :
    tabulateFromGeneratorValues 8 (generatorValues χ₈) = (List.range 8).map fun a => χ₈ a := by
  rw [generatorValues_chi8]
  simp only [tabulateFromGeneratorValues, canonicalUnitGenerators_eight, List.map_cons,
    List.map_nil, orderOf_seven_zmod8, orderOf_five_zmod8]
  decide +kernel

/-- Agreement: Algorithm 4.13 on the generator values of `chi5` returns the table of `chi5`. -/
theorem tabulateFromGeneratorValues_chi5 :
    tabulateFromGeneratorValues 5 (generatorValues chi5) = (List.range 5).map fun a => chi5 a := by
  rw [generatorValues_chi5]
  simp only [tabulateFromGeneratorValues, canonicalUnitGenerators_five, List.map_cons,
    List.map_nil, orderOf_two_zmod5]
  decide +kernel

/-- Degenerate case: modulo 1 the table is `[ε(0)] = [1]`, since `gcd(0, 1) = 1`. -/
theorem tabulateFromGeneratorValues_one {R : Type*} [CommMonoidWithZero R] :
    tabulateFromGeneratorValues 1 ([] : List R) = [1] := by
  rw [tabulateFromGeneratorValues, canonicalUnitGenerators_one]
  rfl

end DirichletCharacter.GeneratorSanity
