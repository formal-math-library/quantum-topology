import Canon.NumberTheory.DirichletCharacter.Conductor
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Simproc.Factors

namespace DirichletCharacter.ConductorSanity

open DirichletCharacter ZMod Complex

/-- The Legendre symbol modulo 3 as a Dirichlet character with values in `ℤ`. -/
def chi3 : DirichletCharacter ℤ 3 where
  toFun a :=
    match a with
    | 0 => 0
    | 1 => 1
    | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The character `χ₄ · (•/3)` of modulus 12. -/
noncomputable def chi12 : DirichletCharacter ℤ 12 :=
  changeLevel (by norm_num : 4 ∣ 12) χ₄ * changeLevel (by norm_num : 3 ∣ 12) chi3

/-- `χ₄` seen at modulus 8 (conductor 4). -/
noncomputable def psi4 : DirichletCharacter ℤ 8 := changeLevel (by norm_num : 4 ∣ 8) χ₄

/-- The character modulo 5 with values in `ℤ[i]` sending the generator `2` to `i`. -/
def psi5Z : DirichletCharacter GaussianInt 5 where
  toFun a :=
    match a with
    | 0 => 0
    | 1 => 1
    | 2 => ⟨0, 1⟩
    | 3 => ⟨0, -1⟩
    | 4 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- Stein's `ε = [1, -1, ζ^5] ∈ D(200, ℂ)` (`ζ = e^{2πi/20}`): `χ₈` at `8 ∥ 200` times the
character modulo 5 with `2 ↦ i = ζ^5` (`2 mod 25` is the canonical generator `177`). -/
noncomputable def chi200 : DirichletCharacter ℂ 200 :=
  changeLevel (by norm_num : 8 ∣ 200) (χ₈.ringHomComp (Int.castRingHom ℂ)) *
    changeLevel (by norm_num : 5 ∣ 200) (psi5Z.ringHomComp GaussianInt.toComplex)

/-- `χ₄` with values in `ℂ`. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The Legendre symbol modulo 5 as a Dirichlet character with values in `ℤ`. -/
def chi5 : DirichletCharacter ℤ 5 where
  toFun a :=
    match a with
    | 0 => 0
    | 1 | 4 => 1
    | 2 | 3 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The Legendre symbol modulo 7 as a Dirichlet character with values in `ℤ`. -/
def chi7 : DirichletCharacter ℤ 7 where
  toFun a :=
    match a with
    | 0 => 0
    | 1 | 2 | 4 => 1
    | 3 | 5 | 6 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- Stein's `ε = [-1, -1, -1, -1, -1] ∈ D(840, ℂ)` (Example 4.27): `χ₈'` at `8 ∥ 840` (the
character `[-1, -1]` at `7, 5`) times the Legendre symbols modulo `3`, `5` and `7`. -/
noncomputable def eps840 : DirichletCharacter ℂ 840 :=
  changeLevel (by norm_num : 8 ∣ 840) (χ₈'.ringHomComp (Int.castRingHom ℂ)) *
    changeLevel (by norm_num : 3 ∣ 840) (chi3.ringHomComp (Int.castRingHom ℂ)) *
    changeLevel (by norm_num : 5 ∣ 840) (chi5.ringHomComp (Int.castRingHom ℂ)) *
    changeLevel (by norm_num : 7 ∣ 840) (chi7.ringHomComp (Int.castRingHom ℂ))

theorem chi12_apply (x : (ZMod 12)ˣ) :
    chi12 x = χ₄ (ZMod.cast (x : ZMod 12)) * chi3 (ZMod.cast (x : ZMod 12)) := by
  rw [chi12, MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd]

theorem chi200_natCast (k : ℕ) (hk : k.Coprime 200) :
    chi200 (k : ZMod 200) =
      ((χ₈ (k : ZMod 8) : ℤ) : ℂ) * GaussianInt.toComplex (psi5Z (k : ZMod 5)) := by
  have h := ZMod.coe_unitOfCoprime k hk
  rw [← h, chi200, MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd,
    MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, eq_intCast, h,
    ZMod.cast_natCast (by norm_num : 8 ∣ 200), ZMod.cast_natCast (by norm_num : 5 ∣ 200)]

/-- `chi200` is `[1, -1, i]` at the canonical generators `151, 101, 177` of `(ℤ/200ℤ)ˣ`. -/
theorem chi200_generators : chi200 ((151 : ℕ) : ZMod 200) = 1 ∧
    chi200 ((101 : ℕ) : ZMod 200) = -1 ∧ chi200 ((177 : ℕ) : ZMod 200) = I := by
  rw [chi200_natCast _ (by norm_num), chi200_natCast _ (by norm_num),
    chi200_natCast _ (by norm_num), show χ₈ ((151 : ℕ) : ZMod 8) = 1 by decide,
    show χ₈ ((101 : ℕ) : ZMod 8) = -1 by decide, show χ₈ ((177 : ℕ) : ZMod 8) = 1 by decide,
    show psi5Z ((151 : ℕ) : ZMod 5) = 1 by decide, show psi5Z ((101 : ℕ) : ZMod 5) = 1 by decide,
    show psi5Z ((177 : ℕ) : ZMod 5) = ⟨0, 1⟩ by decide]
  norm_num [GaussianInt.toComplex_def]

theorem ne_one_of_apply {R : Type*} [CommMonoidWithZero R] {n : ℕ} {χ : DirichletCharacter R n}
    (u : (ZMod n)ˣ) (h : χ u ≠ 1) : χ ≠ 1 := by
  rintro rfl; exact h (MulChar.one_apply_coe u)

theorem not_conductor_dvd {R : Type*} [CommMonoidWithZero R] {n d : ℕ} [NeZero n]
    (χ : DirichletCharacter R n) (hd : d ∣ n) (u : (ZMod n)ˣ) (hu : ZMod.unitsMap hd u = 1)
    (hχ : χ u ≠ 1) : ¬ χ.conductor ∣ d := by
  intro hc
  have hf : χ.FactorsThrough d := (mem_conductorSet_iff_conductor_dvd χ hd).mpr hc
  have hk := (factorsThrough_iff_ker_unitsMap (χ := χ) hd).mp hf (MonoidHom.mem_ker.mpr hu)
  rw [MonoidHom.mem_ker] at hk
  exact hχ (by rw [← MulChar.coe_toUnitHom, hk, Units.val_one])

theorem conductor_chi4 : conductor (χ₄ : DirichletCharacter ℤ 4) = 4 := by
  have h1 : conductor (χ₄ : DirichletCharacter ℤ 4) ≠ 1 := fun h =>
    ne_one_of_apply (⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) (by decide)
      (eq_one_iff_conductor_eq_one.mpr h)
  have h2 := not_conductor_dvd (χ₄ : DirichletCharacter ℤ 4) (by norm_num : 2 ∣ 4)
    ⟨3, 3, by decide, by decide⟩ (by decide) (by decide)
  have hmem : conductor (χ₄ : DirichletCharacter ℤ 4) ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨conductor_dvd_level _, by norm_num⟩
  rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact (h1 h).elim
  · exact (h2 (by rw [h])).elim
  · exact h

theorem conductor_chi8 : conductor (χ₈ : DirichletCharacter ℤ 8) = 8 := by
  have h1 : conductor (χ₈ : DirichletCharacter ℤ 8) ≠ 1 := fun h =>
    ne_one_of_apply (⟨3, 3, by decide, by decide⟩ : (ZMod 8)ˣ) (by decide)
      (eq_one_iff_conductor_eq_one.mpr h)
  have h4 := not_conductor_dvd (χ₈ : DirichletCharacter ℤ 8) (by norm_num : 4 ∣ 8)
    ⟨5, 5, by decide, by decide⟩ (by decide) (by decide)
  have hmem : conductor (χ₈ : DirichletCharacter ℤ 8) ∈ Nat.divisors 8 :=
    Nat.mem_divisors.mpr ⟨conductor_dvd_level _, by norm_num⟩
  rw [show Nat.divisors 8 = {1, 2, 4, 8} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact (h1 h).elim
  · exact (h4 (by rw [h]; norm_num)).elim
  · exact (h4 (by rw [h])).elim
  · exact h

theorem conductor_chi3 : conductor chi3 = 3 := by
  have h1 : conductor chi3 ≠ 1 := fun h =>
    ne_one_of_apply (⟨2, 2, by decide, by decide⟩ : (ZMod 3)ˣ) (by decide)
      (eq_one_iff_conductor_eq_one.mpr h)
  rcases (Nat.dvd_prime Nat.prime_three).mp (conductor_dvd_level chi3) with h | h
  · exact (h1 h).elim
  · exact h

theorem orderOf_of_sq {n : ℕ} {χ : DirichletCharacter ℤ n} (h2 : χ ^ 2 = 1) (u : (ZMod n)ˣ)
    (h : χ u ≠ 1) : orderOf χ = 2 :=
  orderOf_eq_prime h2 (ne_one_of_apply u h)

theorem orderOf_chi8 : orderOf (χ₈ : DirichletCharacter ℤ 8) = 2 :=
  orderOf_of_sq isQuadratic_χ₈.sq_eq_one ⟨3, 3, by decide, by decide⟩ (by decide)

theorem orderOf_chi3 : orderOf chi3 = 2 :=
  orderOf_of_sq (by unfold MulChar.IsQuadratic; decide : chi3.IsQuadratic).sq_eq_one
    ⟨2, 2, by decide, by decide⟩ (by decide)

theorem chi12_sq : chi12 ^ 2 = 1 := by
  rw [chi12, mul_pow, ← map_pow, ← map_pow, isQuadratic_χ₄.sq_eq_one,
    (by unfold MulChar.IsQuadratic; decide : chi3.IsQuadratic).sq_eq_one, map_one, map_one,
    one_mul]

theorem conductor_chi12 : conductor chi12 = 12 := by
  have h4 := not_conductor_dvd chi12 (by norm_num : 4 ∣ 12)
    (ZMod.unitOfCoprime 5 (by norm_num)) (by decide)
    (by rw [chi12_apply, ZMod.coe_unitOfCoprime]; decide)
  have h6 := not_conductor_dvd chi12 (by norm_num : 6 ∣ 12)
    (ZMod.unitOfCoprime 7 (by norm_num)) (by decide)
    (by rw [chi12_apply, ZMod.coe_unitOfCoprime]; decide)
  have hmem : conductor chi12 ∈ Nat.divisors 12 :=
    Nat.mem_divisors.mpr ⟨conductor_dvd_level _, by norm_num⟩
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exact (h4 (by rw [h]; norm_num)).elim
  · exact (h4 (by rw [h]; norm_num)).elim
  · exact (h6 (by rw [h]; norm_num)).elim
  · exact (h4 (by rw [h])).elim
  · exact (h6 (by rw [h])).elim
  · exact h

theorem chi12_seven : chi12 ((7 : ℤ) : ZMod 12) = -1 := by
  rw [show ((7 : ℤ) : ZMod 12) = ((ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 12)ˣ) : ZMod 12) by
    rw [ZMod.coe_unitOfCoprime]; decide, chi12_apply, ZMod.coe_unitOfCoprime]
  decide

theorem factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  rw [← Nat.primeFactorsList_count_eq,
    show Nat.primeFactorsList 12 = [2, 2, 3] by simp only [Nat.primeFactorsList_ofNat]]
  rfl

theorem factorization_eight_two : (8 : ℕ).factorization 2 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.factorization_pow_self Nat.prime_two]

theorem psi4_apply (u : (ZMod 8)ˣ) : psi4 u = χ₄ (ZMod.cast (u : ZMod 8)) :=
  changeLevel_eq_cast_of_dvd _ _ u

theorem orderOf_psi4 : orderOf psi4 = 2 :=
  orderOf_of_sq (by rw [psi4, ← map_pow, isQuadratic_χ₄.sq_eq_one, map_one])
    ⟨3, 3, by decide, by decide⟩ (by rw [psi4_apply]; decide)

theorem kroneckerSym_two (a : ℤ) : kroneckerSym a 2 = χ₈ (a : ZMod 8) := by
  rw [kroneckerSym, if_neg two_ne_zero,
    show Nat.primeFactorsList 2 = [2] by simp only [Nat.primeFactorsList_ofNat]]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte, mul_one]

theorem kroneckerSym_of_primeFactorsList (a : ℤ) (n : ℕ) (l : List ℕ) (hn : n ≠ 0)
    (hl : n.primeFactorsList = l) :
    kroneckerSym a n = (l.map fun p => if p = 2 then χ₈ (a : ZMod 8) else jacobiSym a p).prod := by
  rw [kroneckerSym, if_neg hn, hl]

theorem kroneckerSym_prime (a : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    kroneckerSym a p = jacobiSym a p := by
  rw [kroneckerSym_of_primeFactorsList a p [p] hp.ne_zero (Nat.primeFactorsList_prime hp)]
  rw [List.map_singleton, List.prod_singleton, if_neg h2]

theorem kroneckerSym_one (a : ℤ) : kroneckerSym a 1 = 1 := by
  rw [kroneckerSym, if_neg one_ne_zero, Nat.primeFactorsList_one, List.map_nil, List.prod_nil]

open scoped Classical in
theorem minPrimitiveRoot_five : minPrimitiveRoot 5 = 2 := by
  unfold minPrimitiveRoot
  have hg : IsPrimitiveRoot ((2 : ℕ) : ZMod 5) (5 : ℕ).totient := by
    rw [Nat.totient_prime (by norm_num), Nat.cast_ofNat]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
      (by decide : ∀ l, l < 4 → 0 < l → (2 : ZMod 5) ^ l ≠ 1) l hl h0
  rw [dif_pos ⟨2, le_rfl, by norm_num, hg⟩, Nat.find_eq_iff]
  exact ⟨⟨le_rfl, by norm_num, hg⟩, fun n hn ⟨h2, _⟩ => by omega⟩

theorem canonicalUnitGenerators_five : canonicalUnitGenerators 5 = [2] := by
  rw [canonicalUnitGenerators,
    show Nat.primeFactorsList 5 = [5] by simp only [Nat.primeFactorsList_ofNat]]
  show [crtLift 5 5 (minPrimitiveRoot 5)] = _
  rw [minPrimitiveRoot_five]
  decide +kernel

theorem canonicalUnitGenerators_eight : canonicalUnitGenerators 8 = [7, 5] := by
  rw [canonicalUnitGenerators,
    show Nat.primeFactorsList 8 = [2, 2, 2] by simp only [Nat.primeFactorsList_ofNat]]
  decide +kernel

theorem canonicalUnitGenerators_one : canonicalUnitGenerators 1 = [] := by
  rw [canonicalUnitGenerators, Nat.primeFactorsList_one]
  rfl

open scoped Classical in
theorem minPrimitiveRoot_twentyFive : minPrimitiveRoot 25 = 2 := by
  unfold minPrimitiveRoot
  have hg : IsPrimitiveRoot ((2 : ℕ) : ZMod 25) (25 : ℕ).totient := by
    rw [show (25 : ℕ).totient = 20 by decide +kernel, Nat.cast_ofNat]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide +kernel) fun l h0 hl =>
      (by decide +kernel : ∀ l, l < 20 → 0 < l → (2 : ZMod 25) ^ l ≠ 1) l hl h0
  rw [dif_pos ⟨2, le_rfl, by norm_num, hg⟩, Nat.find_eq_iff]
  exact ⟨⟨le_rfl, by norm_num, hg⟩, fun n hn ⟨h2, _⟩ => by omega⟩

theorem canonicalUnitGenerators_twoHundred :
    canonicalUnitGenerators 200 = [151, 101, 177] := by
  rw [canonicalUnitGenerators,
    show Nat.primeFactorsList 200 = [2, 2, 2, 5, 5] by simp only [Nat.primeFactorsList_ofNat]]
  show [crtLift 200 8 7, crtLift 200 8 5, crtLift 200 25 (minPrimitiveRoot 25)] = _
  rw [minPrimitiveRoot_twentyFive]
  decide +kernel

theorem cast_cast_of_dvd {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) (x : ZMod c) :
    (ZMod.cast (ZMod.cast x : ZMod b) : ZMod a) = ZMod.cast x :=
  congrArg (fun f => f x) (ZMod.castHom_comp h1 h2)

theorem chi200_apply_units (x : (ZMod 200)ˣ) :
    chi200 x = ((χ₈ (ZMod.cast (x : ZMod 200)) : ℤ) : ℂ) *
      GaussianInt.toComplex (psi5Z (ZMod.cast (x : ZMod 200))) := by
  rw [chi200, MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd,
    MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, eq_intCast]

theorem eps840_apply_units (x : (ZMod 840)ˣ) :
    eps840 x = ((χ₈' (ZMod.cast (x : ZMod 840)) * chi3 (ZMod.cast (x : ZMod 840)) *
      chi5 (ZMod.cast (x : ZMod 840)) * chi7 (ZMod.cast (x : ZMod 840)) : ℤ) : ℂ) := by
  rw [eps840, MulChar.mul_apply, MulChar.mul_apply, MulChar.mul_apply,
    changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd,
    changeLevel_eq_cast_of_dvd, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply,
    MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, eq_intCast]
  push_cast
  rfl

theorem eps840_natCast (k : ℕ) (hk : k.Coprime 840) :
    eps840 (k : ZMod 840) = ((χ₈' (k : ZMod 8) * chi3 (k : ZMod 3) * chi5 (k : ZMod 5) *
      chi7 (k : ZMod 7) : ℤ) : ℂ) := by
  have h := ZMod.coe_unitOfCoprime k hk
  rw [← h, eps840_apply_units, h, ZMod.cast_natCast (by norm_num : 8 ∣ 840),
    ZMod.cast_natCast (by norm_num : 3 ∣ 840), ZMod.cast_natCast (by norm_num : 5 ∣ 840),
    ZMod.cast_natCast (by norm_num : 7 ∣ 840)]

open scoped Classical in
theorem minPrimitiveRoot_three : minPrimitiveRoot 3 = 2 := by
  unfold minPrimitiveRoot
  have hg : IsPrimitiveRoot ((2 : ℕ) : ZMod 3) (3 : ℕ).totient := by
    rw [Nat.totient_prime Nat.prime_three, Nat.cast_ofNat]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
      (by decide : ∀ l, l < 2 → 0 < l → (2 : ZMod 3) ^ l ≠ 1) l hl h0
  rw [dif_pos ⟨2, le_rfl, by norm_num, hg⟩, Nat.find_eq_iff]
  exact ⟨⟨le_rfl, by norm_num, hg⟩, fun n hn ⟨h2, _⟩ => by omega⟩

open scoped Classical in
theorem minPrimitiveRoot_seven : minPrimitiveRoot 7 = 3 := by
  unfold minPrimitiveRoot
  have hg : IsPrimitiveRoot ((3 : ℕ) : ZMod 7) (7 : ℕ).totient := by
    rw [Nat.totient_prime (by norm_num), Nat.cast_ofNat]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l h0 hl =>
      (by decide : ∀ l, l < 6 → 0 < l → (3 : ZMod 7) ^ l ≠ 1) l hl h0
  rw [dif_pos ⟨3, by norm_num, by norm_num, hg⟩, Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num, hg⟩, fun n hn ⟨h2, _, h⟩ => ?_⟩
  obtain rfl : n = 2 := by omega
  rw [Nat.totient_prime (by norm_num)] at h
  exact absurd (h.pow_eq_one_iff_dvd 3).mp (by decide)

theorem canonicalUnitGenerators_eightHundredForty :
    canonicalUnitGenerators 840 = [631, 421, 281, 337, 241] := by
  rw [canonicalUnitGenerators,
    show Nat.primeFactorsList 840 = [2, 2, 2, 3, 5, 7] by simp only [Nat.primeFactorsList_ofNat]]
  show [crtLift 840 8 7, crtLift 840 8 5, crtLift 840 3 (minPrimitiveRoot 3),
    crtLift 840 5 (minPrimitiveRoot 5), crtLift 840 7 (minPrimitiveRoot 7)] = _
  rw [minPrimitiveRoot_three, minPrimitiveRoot_five, minPrimitiveRoot_seven]
  decide +kernel

theorem factorization_eightHundredForty_two : (840 : ℕ).factorization 2 = 3 := by
  rw [← Nat.primeFactorsList_count_eq,
    show Nat.primeFactorsList 840 = [2, 2, 2, 3, 5, 7] by simp only [Nat.primeFactorsList_ofNat]]
  rfl

/-- Test (Example 4.20): the conductor of `ε = [1, -1, ζ^5] ∈ D(200, ℂ)` is `40`.
Catalogue: nt-def-conductor-of-a-dirichlet-character-2. -/
theorem conductor_chi200 : conductor chi200 = 40 := by
  have h40 : conductor chi200 ∣ 40 := by
    have : chi200 = changeLevel (by norm_num : 40 ∣ 200)
        (changeLevel (by norm_num : 8 ∣ 40) (χ₈.ringHomComp (Int.castRingHom ℂ)) *
          changeLevel (by norm_num : 5 ∣ 40) (psi5Z.ringHomComp GaussianInt.toComplex)) := by
      rw [map_mul, ← changeLevel_trans, ← changeLevel_trans]; rfl
    rw [this, conductor_changeLevel]
    exact conductor_dvd_level _
  have h20 := not_conductor_dvd chi200 (by norm_num : 20 ∣ 200)
    (ZMod.unitOfCoprime 21 (by norm_num)) (by decide) (by
      rw [ZMod.coe_unitOfCoprime, chi200_natCast 21 (by norm_num),
        show χ₈ ((21 : ℕ) : ZMod 8) = -1 by decide, show psi5Z ((21 : ℕ) : ZMod 5) = 1 by decide]
      norm_num)
  have h8 := not_conductor_dvd chi200 (by norm_num : 8 ∣ 200)
    (ZMod.unitOfCoprime 9 (by norm_num)) (by decide) (by
      rw [ZMod.coe_unitOfCoprime, chi200_natCast 9 (by norm_num),
        show χ₈ ((9 : ℕ) : ZMod 8) = 1 by decide, show psi5Z ((9 : ℕ) : ZMod 5) = -1 by decide]
      norm_num)
  have hmem : conductor chi200 ∈ Nat.divisors 40 := Nat.mem_divisors.mpr ⟨h40, by norm_num⟩
  rw [show Nat.divisors 40 = {1, 2, 4, 5, 8, 10, 20, 40} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have h20' : ∀ d, d ∣ 20 → conductor chi200 ≠ d := fun d hd h => h20 (h ▸ hd)
  rcases hmem with h | h | h | h | h | h | h | h
  · exact (h20' 1 (by norm_num) h).elim
  · exact (h20' 2 (by norm_num) h).elim
  · exact (h20' 4 (by norm_num) h).elim
  · exact (h20' 5 (by norm_num) h).elim
  · exact (h8 (by rw [h])).elim
  · exact (h20' 10 (by norm_num) h).elim
  · exact (h20' 20 (by norm_num) h).elim
  · exact h

/-- Characterisation: at a unitary divisor `q` of `N`, the local factor evaluates `χ` at a unit
`x` that is `u mod q` and `1 mod N/q`.
Catalogue: nt-con-factorization-of-a-dirichlet-character-into-local-characters. -/
theorem localFactor_apply_units {R : Type*} [CommMonoidWithZero R] {N q : ℕ}
    (χ : DirichletCharacter R N) (h : q.Coprime (N / q) ∧ q ∣ N) (u : (ZMod q)ˣ) :
    ∃ x : (ZMod N)ˣ, (ZMod.cast (x : ZMod N) : ZMod q) = u ∧
      (ZMod.cast (x : ZMod N) : ZMod (N / q)) = 1 ∧ χ.localFactor q u = χ x := by
  have hN : N ∣ q * (N / q) := dvd_of_eq (Nat.mul_div_cancel' h.2).symm
  set y := (ZMod.chineseRemainder h.1).symm ((u : ZMod q), 1) with hy_def
  have hy : ZMod.chineseRemainder h.1 y = ((u : ZMod q), 1) := RingEquiv.apply_symm_apply _ _
  have e1 : (ZMod.castHom h.2 (ZMod q)).comp (ZMod.castHom hN (ZMod N)) =
      (RingHom.fst _ _).comp (ZMod.chineseRemainder h.1).toRingHom := RingHom.ext_zmod _ _
  have e2 : (ZMod.castHom (Nat.div_dvd_of_dvd h.2) (ZMod (N / q))).comp
      (ZMod.castHom hN (ZMod N)) =
      (RingHom.snd _ _).comp (ZMod.chineseRemainder h.1).toRingHom := RingHom.ext_zmod _ _
  refine ⟨Units.map ((ZMod.castHom hN (ZMod N)).toMonoidHom.comp
    ((ZMod.chineseRemainder h.1).symm.toMonoidHom.comp (MonoidHom.inl _ _))) u, ?_, ?_, ?_⟩
  · have := congrArg (fun f => f y) e1
    simp only [RingHom.comp_apply] at this
    exact this.trans (congrArg Prod.fst hy)
  · have := congrArg (fun f => f y) e2
    simp only [RingHom.comp_apply] at this
    exact this.trans (congrArg Prod.snd hy)
  · rw [localFactor, dif_pos h, MulChar.ofUnitHom_coe]
    rfl

theorem localFactor_self {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) : χ.localFactor N = χ := by
  have h : N.Coprime (N / N) ∧ N ∣ N := by
    rw [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne N))]
    exact ⟨Nat.coprime_one_right N, dvd_rfl⟩
  ext u
  obtain ⟨x, hx, -, hχ⟩ := localFactor_apply_units χ h u
  rw [hχ, ← hx, ZMod.cast_id]

theorem localFactor_chi200_eight (u : (ZMod 8)ˣ) :
    chi200.localFactor 8 u = ((χ₈ (u : ZMod 8) : ℤ) : ℂ) := by
  obtain ⟨x, hx1, hx2, hχ⟩ := localFactor_apply_units chi200 (by decide) u
  have hx2' : (ZMod.cast (x : ZMod 200) : ZMod 25) = 1 := hx2
  rw [hχ, chi200_apply_units, hx1,
    ← cast_cast_of_dvd (by norm_num : 5 ∣ 25) (by norm_num : 25 ∣ 200) (x : ZMod 200),
    hx2', ZMod.cast_one (by norm_num : 5 ∣ 25), map_one, map_one, mul_one]

theorem localFactor_chi200_twentyFive (u : (ZMod 25)ˣ) :
    chi200.localFactor 25 u = GaussianInt.toComplex (psi5Z (ZMod.cast (u : ZMod 25))) := by
  obtain ⟨x, hx1, hx2, hχ⟩ := localFactor_apply_units chi200 (by decide) u
  have hx2' : (ZMod.cast (x : ZMod 200) : ZMod 8) = 1 := hx2
  rw [hχ, chi200_apply_units, hx2',
    ← cast_cast_of_dvd (by norm_num : 5 ∣ 25) (by norm_num : 25 ∣ 200) (x : ZMod 200),
    hx1, map_one, Int.cast_one, one_mul]

/-- The local factor of `χ₄ · (•/3)` at `4 ∥ 12` is `χ₄`: its value at `3` is `-1`.
Catalogue: nt-con-factorization-of-a-dirichlet-character-into-local-characters. -/
theorem localFactor_chi12_four : chi12.localFactor 4 (3 : ZMod 4) = -1 := by
  obtain ⟨x, hx1, hx2, hχ⟩ := localFactor_apply_units chi12 (by decide)
    (⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ)
  have hx2' : (ZMod.cast (x : ZMod 12) : ZMod 3) = 1 := hx2
  rw [show (3 : ZMod 4) = ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) from rfl, hχ,
    chi12_apply, hx1, hx2']
  decide

/-- The local factor of `χ₄ · (•/3)` at `3 ∥ 12` is `(•/3)`: its value at `2` is `-1`.
Catalogue: nt-con-factorization-of-a-dirichlet-character-into-local-characters. -/
theorem localFactor_chi12_three : chi12.localFactor 3 (2 : ZMod 3) = -1 := by
  obtain ⟨x, hx1, hx2, hχ⟩ := localFactor_apply_units chi12 (by decide)
    (⟨2, 2, by decide, by decide⟩ : (ZMod 3)ˣ)
  have hx2' : (ZMod.cast (x : ZMod 12) : ZMod 4) = 1 := hx2
  rw [show (2 : ZMod 3) = ((⟨2, 2, by decide, by decide⟩ : (ZMod 3)ˣ) : ZMod 3) from rfl, hχ,
    chi12_apply, hx1, hx2']
  decide

/-- Degenerate case: `2 ∣ 12` is not a unitary divisor (`gcd(2, 12/2) = 2`), so the local factor
of `χ₄ · (•/3)` at `2` is the trivial character.
Catalogue: nt-con-factorization-of-a-dirichlet-character-into-local-characters. -/
theorem localFactor_chi12_two : chi12.localFactor 2 = 1 := by
  rw [localFactor, dif_neg (by decide)]

theorem localFactor_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} (q : ℕ) :
    (1 : DirichletCharacter R N).localFactor q = 1 := by
  by_cases h : q.Coprime (N / q) ∧ q ∣ N
  · refine MulChar.ext fun u => ?_
    obtain ⟨x, -, -, hχ⟩ := localFactor_apply_units (1 : DirichletCharacter R N) h u
    rw [hχ, MulChar.one_apply_coe, MulChar.one_apply_coe]
  · rw [localFactor, dif_neg h]

/-- `χ₈` (order 2, `χ₈(5) = -1`): `c = 2 ^ (1 + 1) · 2 = 8`, its conductor.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_chi8 :
    conductorByLocalOrders (χ₈ : DirichletCharacter ℤ 8) = 8 := by
  have hpf : Nat.primeFactorsList 8 = [2, 2, 2] := by simp only [Nat.primeFactorsList_ofNat]
  rw [conductorByLocalOrders, ← Nat.toFinset_factors, hpf,
    show [2, 2, 2].toFinset = ({2} : Finset ℕ) by decide, Finset.prod_singleton,
    ← Nat.primeFactorsList_count_eq, hpf, show [2, 2, 2].count 2 = 3 by decide,
    show (2 : ℕ) ^ 3 = 8 from rfl, localFactor_self]
  simp only [orderOf_chi8, padicValNat_self]
  rw [show χ₈ (5 : ZMod 8) = -1 by decide]
  norm_num

/-- `χ₄` at modulus 8 (order 2, value `1` at `5`): `c = 2 ^ (1 + 1) = 4`, not the modulus `8`.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_psi4 : conductorByLocalOrders psi4 = 4 := by
  have hpf : Nat.primeFactorsList 8 = [2, 2, 2] := by simp only [Nat.primeFactorsList_ofNat]
  rw [conductorByLocalOrders, ← Nat.toFinset_factors, hpf,
    show [2, 2, 2].toFinset = ({2} : Finset ℕ) by decide, Finset.prod_singleton,
    ← Nat.primeFactorsList_count_eq, hpf, show [2, 2, 2].count 2 = 3 by decide,
    show (2 : ℕ) ^ 3 = 8 from rfl, localFactor_self]
  simp only [orderOf_psi4, padicValNat_self]
  rw [show (5 : ZMod 8) = ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
    psi4_apply, show χ₄ (ZMod.cast (5 : ZMod 8) : ZMod 4) = 1 by decide]
  norm_num

/-- The odd prime `3`: `(•/3)` has order 2 and `v₃(2) = 0`, so `c = 3 ^ (0 + 1) = 3`.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_chi3 : conductorByLocalOrders chi3 = 3 := by
  rw [conductorByLocalOrders, Nat.prime_three.primeFactors, Finset.prod_singleton,
    Nat.prime_three.factorization_self, pow_one, localFactor_self]
  simp only [orderOf_chi3, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
  norm_num

theorem psi5Z_pow_four : psi5Z ^ 4 = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  revert u
  decide

theorem orderOf_localFactor_chi200_eight : orderOf (chi200.localFactor 8) = 2 := by
  have h5 : chi200.localFactor 8 (5 : ZMod 8) = -1 := by
    rw [show (5 : ZMod 8) = ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
      localFactor_chi200_eight, show χ₈ (5 : ZMod 8) = -1 by decide, Int.cast_neg, Int.cast_one]
  refine orderOf_eq_prime ?_ (ne_one_of_apply ⟨5, 5, by decide, by decide⟩ ?_)
  · refine MulChar.ext fun u => ?_
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, localFactor_chi200_eight, ← Int.cast_pow,
      ← MulChar.pow_apply_coe, isQuadratic_χ₈.sq_eq_one, MulChar.one_apply_coe, Int.cast_one]
  · rw [show (((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ)) : ZMod 8) = 5 from rfl, h5]
    norm_num

theorem orderOf_localFactor_chi200_twentyFive : orderOf (chi200.localFactor 25) = 4 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · refine fun h => ne_one_of_apply (χ := chi200.localFactor 25 ^ 2 ^ 1)
      ⟨2, 13, by decide, by decide⟩ ?_ h
    rw [MulChar.pow_apply_coe, localFactor_chi200_twentyFive,
      show psi5Z (ZMod.cast (2 : ZMod 25)) = ⟨0, 1⟩ by decide]
    norm_num [GaussianInt.toComplex_def]
  · refine MulChar.ext fun u => ?_
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, localFactor_chi200_twentyFive,
      ← ZMod.unitsMap_val (by norm_num : 5 ∣ 25), ← map_pow, ← MulChar.pow_apply_coe,
      show 2 ^ (1 + 1) = 4 from rfl, psi5Z_pow_four, MulChar.one_apply_coe, map_one]

/-- Example 4.20 through the algorithm: for `ε = [1, -1, ζ^5] ∈ D(200, ℂ)` the local factor at
`8` has order 2 and `ε₂(5) = -1`, giving `2 ^ (1 + 1) · 2 = 8`, and the local factor at `25` has
order 4, giving `5 ^ (0 + 1) = 5`; the product is `40`, the conductor.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_chi200 : conductorByLocalOrders chi200 = 40 := by
  have hpf : Nat.primeFactorsList 200 = [2, 2, 2, 5, 5] := by
    simp only [Nat.primeFactorsList_ofNat]
  have h2 : (200 : ℕ).factorization 2 = 3 := by rw [← Nat.primeFactorsList_count_eq, hpf]; rfl
  have h5 : (200 : ℕ).factorization 5 = 2 := by rw [← Nat.primeFactorsList_count_eq, hpf]; rfl
  have hv : chi200.localFactor 8 (5 : ZMod 8) = -1 := by
    rw [show (5 : ZMod 8) = ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
      localFactor_chi200_eight, show χ₈ (5 : ZMod 8) = -1 by decide, Int.cast_neg, Int.cast_one]
  rw [conductorByLocalOrders, ← Nat.toFinset_factors, hpf,
    show [2, 2, 2, 5, 5].toFinset = ({2, 5} : Finset ℕ) by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton, h2, h5,
    show (2 : ℕ) ^ 3 = 8 from rfl, show (5 : ℕ) ^ 2 = 25 from rfl]
  simp only [orderOf_localFactor_chi200_eight, orderOf_localFactor_chi200_twentyFive,
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 4), hv]
  norm_num

/-- Degenerate case: every local factor of the trivial character has order `1`, so the algorithm
gives `1` at every modulus `N`.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_one (N : ℕ) :
    conductorByLocalOrders (1 : DirichletCharacter ℤ N) = 1 := by
  rw [conductorByLocalOrders]
  exact Finset.prod_eq_one fun p _ => by simp only [localFactor_one, orderOf_one, ↓reduceIte]

/-- Degenerate case: at modulus `0` the product over `Nat.primeFactors 0 = ∅` is empty, so the
algorithm gives `1`, whereas Mathlib's `conductor` of a character of modulus `0` is `0`.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
theorem conductorByLocalOrders_level_zero (χ : DirichletCharacter ℤ 0) :
    conductorByLocalOrders χ = 1 := by
  rw [conductorByLocalOrders, Nat.primeFactors_zero, Finset.prod_empty]

/-- `(7/2) = 1` since `7 ≡ -1 (mod 8)`.
Catalogue: nt-def-kronecker-symbol-2. -/
theorem kroneckerSym_seven_two : kroneckerSym 7 2 = 1 := by
  rw [kroneckerSym, if_neg two_ne_zero,
    show Nat.primeFactorsList 2 = [2] by simp only [Nat.primeFactorsList_ofNat]]
  decide

/-- `(3/2) = (5/2) = -1` (`±3 mod 8`); a symbol reading `a mod 4` would give `(5/2) = 1`.
Catalogue: nt-def-kronecker-symbol-2. -/
theorem kroneckerSym_three_five_two : kroneckerSym 3 2 = -1 ∧ kroneckerSym 5 2 = -1 := by
  have h2 : Nat.primeFactorsList 2 = [2] := by simp only [Nat.primeFactorsList_ofNat]
  constructor
  · rw [kroneckerSym, if_neg two_ne_zero, h2]; decide
  · rw [kroneckerSym, if_neg two_ne_zero, h2]; decide

/-- Multiplicity counts: `(5/12) = (5/2)² · (5/3) = -1`.
Catalogue: nt-def-kronecker-symbol-2. -/
theorem kroneckerSym_five_twelve : kroneckerSym 5 12 = -1 := by
  rw [kroneckerSym, if_neg (by norm_num),
    show Nat.primeFactorsList 12 = [2, 2, 3] by simp only [Nat.primeFactorsList_ofNat]]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte]
  rw [show χ₈ ((5 : ℤ) : ZMod 8) = -1 by decide]
  norm_num

/-- Degenerate case (Cohen's convention): `(3/0) = 0` and `(-1/0) = 1`.
Catalogue: nt-def-kronecker-symbol-2. -/
theorem kroneckerSym_zero_right : kroneckerSym 3 0 = 0 ∧ kroneckerSym (-1) 0 = 1 := by
  decide

/-- `(a/ -1)` is `-1` exactly for `a < 0`: `(-3/ -1) = -1`, `(3/ -1) = 1`, `(0/ -1) = 1`.
Catalogue: nt-def-kronecker-symbol-3. -/
theorem kroneckerSymInt_neg_one : kroneckerSymInt (-3) (-1) = -1 ∧
    kroneckerSymInt 3 (-1) = 1 ∧ kroneckerSymInt 0 (-1) = 1 := by
  norm_num [kroneckerSymInt, kroneckerSym_one]

/-- `(-1/ -3) = (-1/ -1) · (-1/3) = (-1) · (-1) = 1`.
Catalogue: nt-def-kronecker-symbol-3. -/
theorem kroneckerSymInt_neg_one_neg_three : kroneckerSymInt (-1) (-3) = 1 := by
  norm_num [kroneckerSymInt, kroneckerSym_prime (-1) 3 Nat.prime_three (by norm_num)]

/-- `(•/5)` is the character `[(2/5)] = [-1]` of modulus 5.
Catalogue: nt-con-algorithm-to-represent-a-kronecker-symbol-as-a-dirichlet-cha. -/
theorem kroneckerSymGeneratorValues_five : kroneckerSymGeneratorValues 5 = (5, [-1]) := by
  show (5, (canonicalUnitGenerators 5).map fun g => kroneckerSym (g.val : ℤ) 5) = _
  rw [canonicalUnitGenerators_five]
  simp only [List.map_cons, List.map_nil]
  rw [show ((2 : ZMod 5).val : ℤ) = 2 from rfl,
    kroneckerSym_prime 2 5 (by norm_num) (by norm_num)]
  norm_num

/-- `(•/2)`: `2 ≡ 2 (mod 4)`, so `N = 4 · 2 = 8`, and the values at the canonical generators
`7, 5` of `(ℤ/8ℤ)ˣ` are `[(7/2), (5/2)] = [1, -1]`.
Catalogue: nt-con-algorithm-to-represent-a-kronecker-symbol-as-a-dirichlet-cha. -/
theorem kroneckerSymGeneratorValues_two : kroneckerSymGeneratorValues 2 = (8, [1, -1]) := by
  show (8, (canonicalUnitGenerators 8).map fun g => kroneckerSym (g.val : ℤ) 2) = _
  rw [canonicalUnitGenerators_eight]
  simp only [List.map_cons, List.map_nil, kroneckerSym_two]
  decide

/-- Test (Example 4.24): `(•/200)` is the character `[1, -1, 1]` of modulus `200`, its values
`(151/200) = 1`, `(101/200) = -1`, `(177/200) = 1` at the canonical generators.
Catalogue: nt-con-algorithm-to-represent-a-kronecker-symbol-as-a-dirichlet-cha. -/
theorem kroneckerSymGeneratorValues_twoHundred :
    kroneckerSymGeneratorValues 200 = (200, [1, -1, 1]) := by
  have hpf : Nat.primeFactorsList 200 = [2, 2, 2, 5, 5] := by
    simp only [Nat.primeFactorsList_ofNat]
  show (200, (canonicalUnitGenerators 200).map fun g => kroneckerSym (g.val : ℤ) 200) = _
  rw [canonicalUnitGenerators_twoHundred]
  simp only [List.map_cons, List.map_nil]
  rw [show ((151 : ZMod 200).val : ℤ) = 151 from rfl,
    show ((101 : ZMod 200).val : ℤ) = 101 from rfl,
    show ((177 : ZMod 200).val : ℤ) = 177 from rfl,
    kroneckerSym_of_primeFactorsList 151 200 _ (by norm_num) hpf,
    kroneckerSym_of_primeFactorsList 101 200 _ (by norm_num) hpf,
    kroneckerSym_of_primeFactorsList 177 200 _ (by norm_num) hpf]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte]
  rw [show χ₈ ((151 : ℤ) : ZMod 8) = 1 by decide, show χ₈ ((101 : ℤ) : ZMod 8) = -1 by decide,
    show χ₈ ((177 : ℤ) : ZMod 8) = 1 by decide]
  norm_num

/-- Degenerate case: for `n = 1` the modulus is `1`, `(ℤ/1ℤ)ˣ` has no canonical generators, and
the output is the trivial character `(1, [])`.
Catalogue: nt-con-algorithm-to-represent-a-kronecker-symbol-as-a-dirichlet-cha. -/
theorem kroneckerSymGeneratorValues_one : kroneckerSymGeneratorValues 1 = (1, []) := by
  show (1, (canonicalUnitGenerators 1).map fun g => kroneckerSym (g.val : ℤ) 1) = _
  rw [canonicalUnitGenerators_one, List.map_nil]

/-- `χ₄` at modulus 8 (conductor 4, odd): `a ↦ (a/4) · (-1/a)`, which is `-1` at `3`. Using the
modulus `8` instead of the conductor would give `(3/8) · (-1/3) = 1`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_psi4 : kroneckerSymOfQuadratic psi4 3 = -1 := by
  have hc : conductor psi4 = 4 := by rw [psi4, conductor_changeLevel, conductor_chi4]
  have hm : psi4 (-1) = -1 := by
    rw [show (-1 : ZMod 8) = ((⟨7, 7, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
      psi4_apply]
    decide
  rw [kroneckerSymOfQuadratic, factorization_eight_two, show (2 : ℕ) ^ 3 = 8 from rfl,
    localFactor_self, hc, if_neg (by rw [hm]; decide)]
  show kroneckerSym 3 4 * kroneckerSymInt (-1) 3 = -1
  rw [kroneckerSym_of_primeFactorsList 3 4 [2, 2] (by norm_num)
    (by simp only [Nat.primeFactorsList_ofNat])]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte]
  rw [show χ₈ ((3 : ℤ) : ZMod 8) = -1 by decide]
  norm_num [kroneckerSymInt, kroneckerSym_prime (-1) 3 Nat.prime_three (by norm_num)]

/-- `χ₈` (conductor 8, even): `a ↦ (a/8)`, which is `(3/2)³ = -1` at `3`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_chi8 :
    kroneckerSymOfQuadratic (χ₈ : DirichletCharacter ℤ 8) 3 = -1 := by
  rw [kroneckerSymOfQuadratic, factorization_eight_two, show (2 : ℕ) ^ 3 = 8 from rfl,
    localFactor_self, conductor_chi8, if_pos (by decide)]
  show kroneckerSym 3 8 = -1
  rw [kroneckerSym_of_primeFactorsList 3 8 [2, 2, 2] (by norm_num)
    (by simp only [Nat.primeFactorsList_ofNat])]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte]
  rw [show χ₈ ((3 : ℤ) : ZMod 8) = -1 by decide]
  norm_num

/-- `(•/3)` (conductor 3, odd): `a ↦ (a/3)`, which is `-1` at `2`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_chi3 : kroneckerSymOfQuadratic chi3 2 = -1 := by
  have h1 : chi3.localFactor 1 (-1) = 1 := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.map_one]
  rw [kroneckerSymOfQuadratic,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), pow_zero, conductor_chi3,
    if_pos h1]
  show kroneckerSym 2 3 = -1
  rw [kroneckerSym_prime 2 3 Nat.prime_three (by norm_num)]
  norm_num

/-- The example (`χ₄ · (•/3)`, conductor `12`, `χ(-1) = 1`, odd part `3 ≡ 3 (mod 4)`):
the `2`-local factor `χ₄` is odd, so the output is `a ↦ (a/12) · (-1/a)`, and at `7` it is
`(7/12) · (-1/7) = 1 · (-1) = -1 = χ(7)`. A test on `χ(-1)` would give `(7/12) = 1`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_chi12 : kroneckerSymOfQuadratic chi12 7 = -1 := by
  have hm : chi12.localFactor 4 (-1) = -1 := by
    rw [show (-1 : ZMod 4) = 3 by decide, localFactor_chi12_four]
  rw [kroneckerSymOfQuadratic, factorization_twelve_two, show (2 : ℕ) ^ 2 = 4 from rfl,
    conductor_chi12, if_neg (by rw [hm]; decide)]
  show kroneckerSym 7 12 * kroneckerSymInt (-1) 7 = -1
  rw [kroneckerSym_of_primeFactorsList 7 12 [2, 2, 3] (by norm_num)
    (by simp only [Nat.primeFactorsList_ofNat])]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ↓reduceIte]
  rw [show χ₈ ((7 : ℤ) : ZMod 8) = 1 by decide]
  norm_num [kroneckerSymInt, kroneckerSym_prime (-1) 7 (by norm_num) (by norm_num)]

/-- Degenerate case: the trivial character of modulus `12` has conductor `1` and trivial
`2`-local factor, so the output is `a ↦ (a/1) = 1`; with the factor `(-1/a)` it would be `-1`
at `a = -1`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_one :
    kroneckerSymOfQuadratic (1 : DirichletCharacter ℤ 12) = fun _ => 1 := by
  rw [kroneckerSymOfQuadratic, factorization_twelve_two, localFactor_one, conductor_one,
    if_pos (MulChar.one_apply isUnit_one.neg)]
  funext a
  exact kroneckerSym_one a

/-- `eps840` is Stein's `ε = [-1, -1, -1, -1, -1]`: its values at the canonical generators
`631, 421, 281, 337, 241` of `(ℤ/840ℤ)ˣ` are all `-1`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem generatorValues_eps840 : generatorValues eps840 = [-1, -1, -1, -1, -1] := by
  rw [generatorValues, canonicalUnitGenerators_eightHundredForty]
  simp only [List.map_cons, List.map_nil]
  rw [← Nat.cast_ofNat (R := ZMod 840) (n := 631), ← Nat.cast_ofNat (R := ZMod 840) (n := 421),
    ← Nat.cast_ofNat (R := ZMod 840) (n := 281), ← Nat.cast_ofNat (R := ZMod 840) (n := 337),
    ← Nat.cast_ofNat (R := ZMod 840) (n := 241), eps840_natCast _ (by norm_num),
    eps840_natCast _ (by norm_num), eps840_natCast _ (by norm_num),
    eps840_natCast _ (by norm_num), eps840_natCast _ (by norm_num),
    show χ₈' ((631 : ℕ) : ZMod 8) = -1 by decide,
    show chi3 ((631 : ℕ) : ZMod 3) = 1 by decide, show chi5 ((631 : ℕ) : ZMod 5) = 1 by decide,
    show chi7 ((631 : ℕ) : ZMod 7) = 1 by decide,
    show χ₈' ((421 : ℕ) : ZMod 8) = -1 by decide,
    show chi3 ((421 : ℕ) : ZMod 3) = 1 by decide, show chi5 ((421 : ℕ) : ZMod 5) = 1 by decide,
    show chi7 ((421 : ℕ) : ZMod 7) = 1 by decide,
    show χ₈' ((281 : ℕ) : ZMod 8) = 1 by decide,
    show chi3 ((281 : ℕ) : ZMod 3) = -1 by decide, show chi5 ((281 : ℕ) : ZMod 5) = 1 by decide,
    show chi7 ((281 : ℕ) : ZMod 7) = 1 by decide,
    show χ₈' ((337 : ℕ) : ZMod 8) = 1 by decide,
    show chi3 ((337 : ℕ) : ZMod 3) = 1 by decide, show chi5 ((337 : ℕ) : ZMod 5) = -1 by decide,
    show chi7 ((337 : ℕ) : ZMod 7) = 1 by decide,
    show χ₈' ((241 : ℕ) : ZMod 8) = 1 by decide,
    show chi3 ((241 : ℕ) : ZMod 3) = 1 by decide, show chi5 ((241 : ℕ) : ZMod 5) = 1 by decide,
    show chi7 ((241 : ℕ) : ZMod 7) = -1 by decide]
  norm_num

/-- `ε = [-1, -1, -1, -1, -1]` is primitive: its conductor is `840`. Each proper divisor of `840`
divides one of `420, 280, 168, 120`, and `ε` is `-1` at the units `421, 281, 337, 241`, which
are `1` modulo these.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem conductor_eps840 : conductor eps840 = 840 := by
  have h420 := not_conductor_dvd eps840 (by norm_num : 420 ∣ 840)
    (ZMod.unitOfCoprime 421 (by norm_num)) (by decide +kernel) (by
      rw [ZMod.coe_unitOfCoprime, eps840_natCast 421 (by norm_num),
        show χ₈' ((421 : ℕ) : ZMod 8) = -1 by decide,
        show chi3 ((421 : ℕ) : ZMod 3) = 1 by decide,
        show chi5 ((421 : ℕ) : ZMod 5) = 1 by decide,
        show chi7 ((421 : ℕ) : ZMod 7) = 1 by decide]
      norm_num)
  have h280 := not_conductor_dvd eps840 (by norm_num : 280 ∣ 840)
    (ZMod.unitOfCoprime 281 (by norm_num)) (by decide +kernel) (by
      rw [ZMod.coe_unitOfCoprime, eps840_natCast 281 (by norm_num),
        show χ₈' ((281 : ℕ) : ZMod 8) = 1 by decide,
        show chi3 ((281 : ℕ) : ZMod 3) = -1 by decide,
        show chi5 ((281 : ℕ) : ZMod 5) = 1 by decide,
        show chi7 ((281 : ℕ) : ZMod 7) = 1 by decide]
      norm_num)
  have h168 := not_conductor_dvd eps840 (by norm_num : 168 ∣ 840)
    (ZMod.unitOfCoprime 337 (by norm_num)) (by decide +kernel) (by
      rw [ZMod.coe_unitOfCoprime, eps840_natCast 337 (by norm_num),
        show χ₈' ((337 : ℕ) : ZMod 8) = 1 by decide,
        show chi3 ((337 : ℕ) : ZMod 3) = 1 by decide,
        show chi5 ((337 : ℕ) : ZMod 5) = -1 by decide,
        show chi7 ((337 : ℕ) : ZMod 7) = 1 by decide]
      norm_num)
  have h120 := not_conductor_dvd eps840 (by norm_num : 120 ∣ 840)
    (ZMod.unitOfCoprime 241 (by norm_num)) (by decide +kernel) (by
      rw [ZMod.coe_unitOfCoprime, eps840_natCast 241 (by norm_num),
        show χ₈' ((241 : ℕ) : ZMod 8) = 1 by decide,
        show chi3 ((241 : ℕ) : ZMod 3) = 1 by decide,
        show chi5 ((241 : ℕ) : ZMod 5) = 1 by decide,
        show chi7 ((241 : ℕ) : ZMod 7) = -1 by decide]
      norm_num)
  have hmem : conductor eps840 ∈ Nat.divisors 840 :=
    Nat.mem_divisors.mpr ⟨conductor_dvd_level _, by norm_num⟩
  have key : ∀ d ∈ Nat.divisors 840,
      d = 840 ∨ d ∣ 420 ∨ d ∣ 280 ∨ d ∣ 168 ∨ d ∣ 120 := by decide +kernel
  rcases key _ hmem with h | h | h | h | h
  · exact h
  · exact (h420 h).elim
  · exact (h280 h).elim
  · exact (h168 h).elim
  · exact (h120 h).elim

/-- The `2`-local factor of `ε` at `8 ∥ 840` is `χ₈' = [-1, -1]`, which is odd: its value at `-1`
is `-1`, so Algorithm 4.26 takes the branch with the factor `(-1/•)`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem localFactor_eps840_eight : eps840.localFactor 8 (-1) = -1 := by
  obtain ⟨x, hx1, hx2, hχ⟩ := localFactor_apply_units eps840 (by decide)
    (⟨7, 7, by decide, by decide⟩ : (ZMod 8)ˣ)
  have hx2' : (ZMod.cast (x : ZMod 840) : ZMod 105) = 1 := hx2
  have h3 : (ZMod.cast (x : ZMod 840) : ZMod 3) = 1 := by
    rw [← cast_cast_of_dvd (by norm_num : 3 ∣ 105) (by norm_num : 105 ∣ 840), hx2',
      ZMod.cast_one (by norm_num : 3 ∣ 105)]
  have h5 : (ZMod.cast (x : ZMod 840) : ZMod 5) = 1 := by
    rw [← cast_cast_of_dvd (by norm_num : 5 ∣ 105) (by norm_num : 105 ∣ 840), hx2',
      ZMod.cast_one (by norm_num : 5 ∣ 105)]
  have h7 : (ZMod.cast (x : ZMod 840) : ZMod 7) = 1 := by
    rw [← cast_cast_of_dvd (by norm_num : 7 ∣ 105) (by norm_num : 105 ∣ 840), hx2',
      ZMod.cast_one (by norm_num : 7 ∣ 105)]
  rw [show (-1 : ZMod 8) = ((⟨7, 7, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl, hχ,
    eps840_apply_units, hx1, h3, h5, h7, map_one, map_one, map_one,
    show χ₈' (7 : ZMod 8) = -1 by decide]
  norm_num

/-- Test (Example 4.27): `ε = [-1, -1, -1, -1, -1] ∈ D(840, ℂ)` has conductor `840` and odd
`2`-local factor, so Algorithm 4.26 outputs `a ↦ (a/840) · (-1/a)`.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
theorem kroneckerSymOfQuadratic_eps840 :
    kroneckerSymOfQuadratic eps840 = fun a => kroneckerSym a 840 * kroneckerSymInt (-1) a := by
  rw [kroneckerSymOfQuadratic, factorization_eightHundredForty_two,
    show (2 : ℕ) ^ 3 = 8 from rfl, conductor_eps840,
    if_neg (by rw [localFactor_eps840_eight]; norm_num)]

/-- `τ(χ₄) = χ₄(1) i + χ₄(3) i³ = 2i`; the conjugate root of unity would give `-2i`.
Catalogue: nt-def-gauss-sum-4. -/
theorem stdGaussSum_chi4 : stdGaussSum chi4C = 2 * I := by
  have h1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    have := ZMod.stdAddChar_coe (N := 4) 1
    simp only [Int.cast_one] at this
    rw [this]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    rw [show (3 : ZMod 4) = 1 + 1 + 1 by decide, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, h1, ← I_pow_three]
    ring
  rw [stdGaussSum, gaussSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, h3]
  simp only [chi4C, MulChar.ringHomComp_apply, eq_intCast]
  rw [show χ₄ (0 : ZMod 4) = 0 by decide, show χ₄ (1 : ZMod 4) = 1 by decide,
    show χ₄ (2 : ZMod 4) = 0 by decide, show χ₄ (3 : ZMod 4) = -1 by decide]
  push_cast
  ring

/-- Degenerate case: the trivial character of modulus 1 has `τ = χ(0) ζ⁰ = 1`, not the empty
sum `Σ_{r=1}^{0} = 0`.
Catalogue: nt-def-gauss-sum-4. -/
theorem stdGaussSum_one : stdGaussSum (1 : DirichletCharacter ℂ 1) = 1 := by
  rw [stdGaussSum, gaussSum, Fintype.sum_subsingleton _ 0,
    MulChar.one_apply (isUnit_of_subsingleton _), AddChar.map_zero_eq_one, one_mul]

end DirichletCharacter.ConductorSanity
