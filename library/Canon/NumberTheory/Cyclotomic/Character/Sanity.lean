import Canon.NumberTheory.Cyclotomic.Character
import Canon.NumberTheory.PAdicHodge.Representation
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Module.Cardinality

open Polynomial Cardinal

namespace CyclotomicCharacterSanity

/-- `#ℚ_[ℓ] = 𝔠`: at least `𝔠` as a complete nontrivially normed field, at most `𝔠` as a
quotient of a set of sequences `ℕ → ℚ`. -/
theorem mk_padic (ℓ : ℕ) [Fact ℓ.Prime] : #ℚ_[ℓ] = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ])
  calc #ℚ_[ℓ] ≤ #(CauSeq ℚ (padicNorm ℓ)) := Cardinal.mk_quotient_le
    _ ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_nat,
        Cardinal.aleph0_power_aleph0]

/-- `#ℚ̄_ℓ = 𝔠`. -/
theorem mk_algebraicClosure_padic (ℓ : ℕ) [Fact ℓ.Prime] :
    #(AlgebraicClosure ℚ_[ℓ]) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · calc #(AlgebraicClosure ℚ_[ℓ]) ≤ max #ℚ_[ℓ] ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
      _ = 𝔠 := by rw [mk_padic]; exact max_eq_left aleph0_le_continuum
  · rw [← mk_padic ℓ]
    exact Cardinal.mk_le_of_injective (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective

/-- `𝔽̄_2`. -/
abbrev L2 : Type := AlgebraicClosure (ZMod 2)

/-- `3 ≠ 0` in `𝔽_2`. -/
instance : NeZero ((3 : ℕ) : ZMod 2) := ⟨by decide⟩

/-- The arithmetic Frobenius `x ↦ x²` of `Gal(𝔽̄_2/𝔽_2)`. -/
noncomputable abbrev frob2 : Gal(L2/ZMod 2) :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L2

/-- The prime `3`. -/
abbrev three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- `𝔽_4`. -/
abbrev F4 : Type := GaloisField 2 2

/-- `𝔽_4` as a `Fintype`. -/
noncomputable instance : Fintype F4 := Fintype.ofFinite _

/-- Decidable equality on `𝔽_4`. -/
noncomputable instance : DecidableEq F4 := Classical.decEq _

/-- `#𝔽_4 = 4`. -/
theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)

/-- `𝔽_4` contains an element of multiplicative order `3`, a primitive cube root of unity. -/
theorem exists_orderOf_eq_three_F4 : ∃ x : F4ˣ, orderOf x = 3 := by
  have hcard : 3 ∣ Fintype.card F4ˣ := by
    rw [Fintype.card_units, card_F4]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_prime_orderOf_dvd_card (G := F4ˣ) 3 hcard

/-- Test (Milne, p. 96): `Φ_3 = X² + X + 1`, `Φ_4 = X² + 1`, `Φ_6 = X² − X + 1`,
`Φ_12 = X⁴ − X² + 1`, computed on Mathlib's `Polynomial.cyclotomic` over `ℤ`.
Catalogue: nt-def-cyclotomic-polynomial-sanity-1. -/
theorem cyclotomic_three_four_six_twelve :
    cyclotomic 3 ℤ = X ^ 2 + X + 1 ∧ cyclotomic 4 ℤ = X ^ 2 + 1 ∧
      cyclotomic 6 ℤ = X ^ 2 - X + 1 ∧ cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  have h4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl,
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2), cyclotomic_two]
    simp only [map_add, expand_X, map_one]
  have h6 : cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
    have h := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (by decide : ¬ 2 ∣ 3) ℤ
    rw [cyclotomic_three] at h
    have hne : (X ^ 2 + X + 1 : ℤ[X]) ≠ 0 := by
      rw [← cyclotomic_three]; exact cyclotomic_ne_zero 3 ℤ
    refine mul_right_cancel₀ hne ?_
    rw [show (6 : ℕ) = 3 * 2 from rfl, ← h]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  have h12 : cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
    rw [show (12 : ℕ) = 6 * 2 from rfl,
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6), h6]
    simp only [map_add, map_sub, map_pow, expand_X, map_one]
    ring
  exact ⟨cyclotomic_three ℤ, h4, h6, h12⟩

/-- Characterisation (Milne, p. 96) and the decided degenerate case: for `n ≥ 1`, `Φ_n` over `ℚ`
is the minimal polynomial of every primitive `n`-th root of unity `μ ∈ ℂ` (so it is irreducible
and `[ℚ(μ):ℚ] = φ(n)`), and `Φ_0 = 1` (Mathlib's convention; Milne never uses `n = 0`).
Catches `X^n − 1` (reducible for `n ≥ 2`) or the product over all `n`-th roots of unity under the
name, and a different value at `n = 0`.
Catalogue: nt-def-cyclotomic-polynomial-sanity-2. -/
theorem cyclotomic_eq_minpoly_and_cyclotomic_zero :
    (∀ {n : ℕ} {μ : ℂ}, 0 < n → IsPrimitiveRoot μ n → cyclotomic n ℚ = minpoly ℚ μ) ∧
      cyclotomic 0 ℚ = 1 :=
  ⟨fun hn hμ => cyclotomic_eq_minpoly_rat hμ hn, cyclotomic_zero ℚ⟩

/-- Test (`χ_ℓ(Frob_q) = q` for `q ≠ ℓ`, arithmetic normalisation): the arithmetic Frobenius
`x ↦ x²` of `Gal(𝔽̄_2/𝔽_2)` has `3`-component `2`. Catches the geometric normalisation `χ⁻¹` and
the trivial character.
Catalogue: nt-def-cyclotomic-character-sanity-1. -/
theorem adelicCyclotomicCharacter_frobenius :
    ((Field.adelicCyclotomicCharacter (ZMod 2) L2 frob2 three : ℤ_[3]ˣ) : ℤ_[3]) = 2 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  change PadicInt.toZModPow n
    ((cyclotomicCharacter L2 3 (MulSemiringAction.toRingAut _ L2 frob2) : ℤ_[3]ˣ) : ℤ_[3]) = _
  rw [cyclotomicCharacter.toZModPow, map_ofNat]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht' : (t : L2) ^ 3 ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  have h2 : (2 : ZMod (3 ^ n)).val = 2 % 3 ^ n := ZMod.val_natCast _ 2
  show frob2 (t : L2) = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card, h2]
  exact pow_eq_pow_mod 2 ht'

/-- Complex conjugation in `Gal(ℂ/ℝ)` has cyclotomic character `-1` in every component,
since `conj ζ = ζ⁻¹` for every root of unity `ζ`. Catches the trivial character, and a
definition that drops or fixes some components.
Catalogue: nt-def-cyclotomic-character-sanity-2. -/
theorem adelicCyclotomicCharacter_conj :
    Field.adelicCyclotomicCharacter ℝ ℂ Complex.conjAe = -1 := by
  funext p
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
  change PadicInt.toZModPow n
    ((cyclotomicCharacter ℂ p (MulSemiringAction.toRingAut _ ℂ Complex.conjAe) : ℤ_[p]ˣ) :
      ℤ_[p]) = PadicInt.toZModPow n ((-1 : ℤ_[p]ˣ) : ℤ_[p])
  rw [cyclotomicCharacter.toZModPow, Units.val_neg, Units.val_one, map_neg, map_one]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht' : (t : ℂ) ^ (p : ℕ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  have hnorm : ‖(t : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ht' (pow_ne_zero _ p.2.ne_zero)
  have hk : (t : ℂ) ^ ((-1 : ZMod ((p : ℕ) ^ n)).val + 1) = 1 := by
    obtain ⟨c, hc⟩ : (p : ℕ) ^ n ∣ (-1 : ZMod ((p : ℕ) ^ n)).val + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one,
        neg_add_cancel]
    rw [hc, pow_mul, ht', one_pow]
  rw [pow_succ] at hk
  show Complex.conjAe (t : ℂ) = _
  rw [Complex.conjAe_coe, ← Complex.inv_eq_conj hnorm]
  exact (eq_inv_of_mul_eq_one_left hk).symm

/-- Characterisation (the source's defining property, `p`-primary part): if `L` contains all
`p`-power roots of unity, then `σ ζ = ζ^{χ(σ)_p mod p^n}` for every `ζ ∈ L` with `ζ^{p^n} = 1`.
Catches the geometric normalisation `χ⁻¹`.
Catalogue: nt-def-cyclotomic-character-sanity-3. -/
theorem adelicCyclotomicCharacter_spec {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : Nat.Primes) [∀ i, HasEnoughRootsOfUnity L ((p : ℕ) ^ i)] (σ : Gal(L/K)) {n : ℕ}
    (ζ : L) (hζ : ζ ^ (p : ℕ) ^ n = 1) :
    σ ζ = ζ ^ (((Field.adelicCyclotomicCharacter K L σ p : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ L σ) ζ hζ

/-- Degenerate case: the component at `p = char L` is trivial, since `L`
has no primitive `p`-th root of unity.
Catalogue: nt-def-cyclotomic-character-sanity-4. -/
theorem adelicCyclotomicCharacter_eq_one_of_charP (p : Nat.Primes) (K L : Type*) [Field K]
    [Field L] [Algebra K L] [CharP L p] (σ : Gal(L/K)) :
    Field.adelicCyclotomicCharacter K L σ p = 1 := by
  have H : ¬ ∀ i : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ ((p : ℕ) ^ i) := by
    intro H
    obtain ⟨ζ, hζ⟩ := H 1
    rw [pow_one] at hζ
    exact hζ.neZero'.out (CharP.cast_eq_zero L p)
  refine Units.ext ?_
  change cyclotomicCharacter.toFun p (MulSemiringAction.toRingAut _ L σ) = 1
  rw [cyclotomicCharacter.toFun, dif_neg H]

/-- Degenerate case (partial `p`-power roots of unity): for
`L/K = 𝔽_4/𝔽_2` and `p = 3`, every `σ` has `3`-component Mathlib's fallback `1`, because `𝔽_4`
has no primitive `9`-th root of unity. The fallback is not the true exponent: the congruence
`σ ζ = ζ^{χ(σ)_3 mod 3^n}` fails for the Frobenius, which squares a primitive cube root of unity
`ζ ∈ 𝔽_4`. So the characterisation `σ ζ = ζ^{χ(σ)}` needs all `p`-power roots of unity in `L`.
Catches a definition that replaces the fallback by a partial value (for instance the action on
the `p`-power roots of unity `L` contains), and records that the characterisation is false here.
Catalogue: nt-def-cyclotomic-character-sanity-7. -/
theorem adelicCyclotomicCharacter_galoisField_two_two_three :
    (∀ σ : Gal(F4/ZMod 2), Field.adelicCyclotomicCharacter (ZMod 2) F4 σ three = 1) ∧
      ¬ ∀ (σ : Gal(F4/ZMod 2)) (n : ℕ) (ζ : F4), ζ ^ 3 ^ n = 1 →
        σ ζ = ζ ^ (((Field.adelicCyclotomicCharacter (ZMod 2) F4 σ three : ℤ_[3]ˣ) :
          ℤ_[3]).toZModPow n).val := by
  have hone : ∀ σ : Gal(F4/ZMod 2), Field.adelicCyclotomicCharacter (ZMod 2) F4 σ three = 1 := by
    intro σ
    have H : ¬ ∀ i : ℕ, ∃ ζ : F4, IsPrimitiveRoot ζ (3 ^ i) := by
      intro H
      obtain ⟨ζ, hζ⟩ := H 2
      have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
      have h3 : ζ ^ 3 = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one ζ h0
        rwa [card_F4] at this
      have := (hζ.pow_eq_one_iff_dvd 3).1 h3
      norm_num at this
    refine Units.ext ?_
    change cyclotomicCharacter.toFun (3 : ℕ) (MulSemiringAction.toRingAut _ F4 σ) = 1
    rw [cyclotomicCharacter.toFun, dif_neg H]
  refine ⟨hone, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_orderOf_eq_three_F4
  have hx3 : (x : F4) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hx, pow_orderOf_eq_one, Units.val_one]
  have hx1 : (x : F4) ≠ 1 := by
    intro h1
    have : x = 1 := Units.ext h1
    rw [this, orderOf_one] at hx
    norm_num at hx
  have key := h (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F4) 1 x (by simpa using hx3)
  rw [hone, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at key
  simp only [Units.val_one, map_one] at key
  have hval : (1 : ZMod (3 ^ 1)).val = 1 := rfl
  rw [hval, pow_one] at key
  apply hx1
  have : (x : F4) * x = x * 1 := by rw [mul_one, ← sq]; exact key
  exact mul_left_cancel₀ (Units.ne_zero x) this

/-- Agreement with Mathlib: as a monoid homomorphism the character is `MonoidHom.pi` of Mathlib's
`p`-adic `cyclotomicCharacter L p`, composed with `Gal(L/K) → Aut(L)`.
Catalogue: nt-def-cyclotomic-character-sanity-5. -/
theorem adelicCyclotomicCharacter_toMonoidHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (Field.adelicCyclotomicCharacter K L : Gal(L/K) →* ((p : Nat.Primes) → ℤ_[p]ˣ)) =
      MonoidHom.pi fun p =>
        (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L) :=
  rfl

/-- Agreement with the `p`-adic cyclotomic character of `G_K`
(`nt-def-cyclotomic-character` vs `nt-def-p-adic-cyclotomic-character`): for `L = K^s`, the
`p`-component of `χ` is `Field.galoisCyclotomicCharacter p K K^s`.
Catalogue: nt-def-cyclotomic-character-sanity-6. -/
theorem adelicCyclotomicCharacter_apply_eq_galoisCyclotomicCharacter (p : Nat.Primes)
    (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (σ : Field.absoluteGaloisGroupOf K Ks) :
    Field.adelicCyclotomicCharacter K Ks σ p = Field.galoisCyclotomicCharacter p K Ks σ :=
  rfl

/-- An isomorphism `ι_ℓ : ℚ̄_ℓ ≅ ℂ` exists for every prime `ℓ`, so the source's choice
of such an isomorphism is possible. Both fields are algebraically closed of characteristic `0`
and cardinality `𝔠`. Catches `ℚ_ℓ` in place of `ℚ̄_ℓ` and `ℝ` in place of `ℂ`.
Catalogue: nt-not-fixed-field-isomorphism-sanity-1. -/
theorem nonempty_algebraicClosureEquivComplex (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (Padic.AlgebraicClosureEquivComplex ℓ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [mk_algebraicClosure_padic]; exact aleph0_lt_continuum)
    (Cardinal.eq.1 ((mk_algebraicClosure_padic ℓ).trans Cardinal.mk_complex.symm))

/-- Characterisation: no `ι_ℓ` is continuous for the `ℓ`-adic topology on `ℚ̄_ℓ` (Mathlib's
`PadicAlgCl ℓ`, which is `AlgebraicClosure ℚ_[ℓ]` with the norm extending `‖·‖_ℓ`) and the complex
topology on `ℂ`: `ℓ^n → 0` in `ℚ̄_ℓ` but `|ℓ^n| → ∞` in `ℂ`. So `ι_ℓ` is an abstract field
isomorphism, which is why the source must fix one. Catches `ℚ_ℓ` in place of `ℚ̄_ℓ`.
Catalogue: nt-not-fixed-field-isomorphism-sanity-2. -/
theorem algebraicClosureEquivComplex_not_continuous (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : Padic.AlgebraicClosureEquivComplex ℓ) :
    ¬ Continuous (fun x : PadicAlgCl ℓ ↦ ι x) := by
  intro hc
  have hnorm : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    have h := PadicAlgCl.norm_extends ℓ (ℓ : ℚ_[ℓ])
    simp only [map_natCast] at h
    rw [h]
    exact Padic.norm_p_lt_one
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have h2 := (hc.tendsto 0).comp ht
  simp only [Function.comp_def, map_pow, map_natCast, map_zero] at h2
  have h3 := h2.norm
  simp only [norm_pow, Complex.norm_natCast, norm_zero] at h3
  rw [tendsto_pow_atTop_nhds_zero_iff] at h3
  have : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).two_le
  rw [abs_of_nonneg (by positivity)] at h3
  linarith

end CyclotomicCharacterSanity

