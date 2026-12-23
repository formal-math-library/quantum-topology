import Canon.NumberTheory.LSeries.Hecke
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace NT.Witnesses.NumberTheory.LSeries.Hecke

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The finite prime `(5)` of `𝒪_ℚ`. -/
def primeFive : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨5, Nat.prime_five⟩

/-- The finite prime `(2)` of `𝒪_ℚ`. -/
def primeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

/-- `5` as a unit of `ℚ`. -/
def five : ℚˣ := Units.mk0 5 (by norm_num)

/-- The prime-to-`5` part `q ↦ q·5^{-v_5(q)}` of a nonzero rational. -/
def unitPart : ℚˣ →* ℚˣ where
  toFun q := q * five ^ (-padicValRat 5 q)
  map_one' := by simp
  map_mul' q r := by
    rw [Units.val_mul, padicValRat.mul q.ne_zero r.ne_zero, neg_add, zpow_add,
      mul_mul_mul_comm]

theorem padicValRat_unitPart (q : ℚˣ) : padicValRat 5 (unitPart q : ℚ) = 0 := by
  change padicValRat 5 ((q : ℚ) * ((five ^ (-padicValRat 5 q) : ℚˣ) : ℚ)) = 0
  rw [Units.val_zpow_eq_zpow_val,
    padicValRat.mul q.ne_zero (zpow_ne_zero _ (by norm_num [five])),
    show ((five : ℚˣ) : ℚ) = ((5 : ℕ) : ℚ) by norm_num [five], padicValRat.zpow,
    padicValRat.self (by norm_num), mul_one, add_neg_cancel]

theorem norm_unitPart (q : ℚˣ) : ‖((unitPart q : ℚ) : ℚ_[5])‖ = 1 := by
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (unitPart q).ne_zero,
    padicValRat_unitPart, neg_zero, zpow_zero, Rat.cast_one]

/-- `q ↦ q·5^{-v_5(q)} ∈ ℤ_5^×`. -/
def toPadicIntUnits : ℚˣ →* ℤ_[5]ˣ where
  toFun q := PadicInt.mkUnits (norm_unitPart q)
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' q r := Units.ext (Subtype.ext (by
    simp only [Units.val_mul, PadicInt.mkUnits_eq, PadicInt.coe_mul, map_mul, Padic.coe_mul]))

/-- `±1 ∈ ℤ^×` as a point of the circle. -/
def signToCircle : ℤˣ →* Circle where
  toFun u := if u = 1 then 1 else Circle.exp Real.pi
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · have h1 : (-1 : ℤˣ) * -1 = 1 := by decide
      have h2 : (-1 : ℤˣ) ≠ 1 := by decide
      change ite _ _ _ = ite _ _ _ * ite _ _ _
      rw [if_pos h1, if_neg h2, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- The Legendre symbol `(·/5)` on `ℤ_5^×`, through `ℤ_5^× → (ℤ/5)^× → {±1}`. -/
def legendreFive : ℤ_[5]ˣ →* Circle :=
  signToCircle.comp ((quadraticChar (ZMod 5)).toUnitHom.comp
    (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom))

/-- The absolute norm `N(I) ∈ ℚ^×` of an invertible fractional ideal of `ℚ`. -/
def idealNorm : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ →* ℚˣ :=
  Units.map (FractionalIdeal.absNorm : FractionalIdeal (𝓞 ℚ)⁰ ℚ →*₀ ℚ).toMonoidHom

/-- The character `I ↦ (N(I)/5)` of the invertible fractional ideals of `ℚ` (with `(5) ↦ 1`). -/
def legendreIdealChar : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ →* Circle :=
  (legendreFive.comp toPadicIntUnits).comp idealNorm

theorem unitPart_of_padicValRat {q : ℚˣ} (h : padicValRat 5 q = 0) : (unitPart q : ℚ) = q := by
  change (q : ℚ) * ((five ^ (-padicValRat 5 q) : ℚˣ) : ℚ) = q
  rw [h, neg_zero, zpow_zero, Units.val_one, mul_one]

theorem coe_toPadicIntUnits (q : ℚˣ) :
    (((toPadicIntUnits q : ℤ_[5]) : ℚ_[5])) = ((unitPart q : ℚ) : ℚ_[5]) := rfl

theorem legendreFive_of_eq_one {u : ℤ_[5]ˣ}
    (h : quadraticChar (ZMod 5) (PadicInt.toZMod (u : ℤ_[5])) = 1) : legendreFive u = 1 := by
  have hu : (quadraticChar (ZMod 5)).toUnitHom
      (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom u) = 1 :=
    Units.ext ((MulChar.coe_toUnitHom _ _).trans h)
  change signToCircle _ = 1
  rw [MonoidHom.comp_apply, hu, map_one]

theorem legendreFive_of_eq_neg_one {u : ℤ_[5]ˣ}
    (h : quadraticChar (ZMod 5) (PadicInt.toZMod (u : ℤ_[5])) = -1) :
    legendreFive u = Circle.exp Real.pi := by
  have hu : (quadraticChar (ZMod 5)).toUnitHom
      (Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom u) = -1 :=
    Units.ext ((MulChar.coe_toUnitHom _ _).trans h)
  change signToCircle _ = _
  rw [MonoidHom.comp_apply, hu]
  exact if_neg (t := (1 : Circle)) (show (-1 : ℤˣ) ≠ 1 by decide)

/-- A rational `a` with `|a - 1|_5 < 1` (`a ≡ 1 mod 5`) has `(a/5) = 1`. -/
theorem legendreFive_toPadicIntUnits_of_norm_sub_lt (a : ℚˣ)
    (h : ‖(((a : ℚ) - 1 : ℚ) : ℚ_[5])‖ < 1) : legendreFive (toPadicIntUnits a) = 1 := by
  have hsum : (((a : ℚ) : ℚ) : ℚ_[5]) = 1 + (((a : ℚ) - 1 : ℚ) : ℚ_[5]) := by
    push_cast; ring
  have hna : ‖(((a : ℚ)) : ℚ_[5])‖ = 1 := by
    rw [hsum, Padic.add_eq_max_of_ne (by rw [norm_one]; exact h.ne'), norm_one,
      max_eq_left h.le]
  have hv : padicValRat 5 a = 0 := by
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero a.ne_zero] at hna
    have h5 : ((5 : ℕ) : ℚ) ^ (-padicValRat 5 a) = 1 := by exact_mod_cast hna
    rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h5
    exact neg_eq_zero.1 h5
  apply legendreFive_of_eq_one
  have hker : (toPadicIntUnits a : ℤ_[5]) - 1 ∈
      RingHom.ker (PadicInt.toZMod : ℤ_[5] →+* ZMod 5) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    change ‖(((toPadicIntUnits a : ℤ_[5]) : ℚ_[5])) - 1‖ < 1
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    exact_mod_cast h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hker
  rw [hker, MulChar.map_one]

/-- `(-1/5) = 1`: `-1 ≡ 2^2 mod 5`. -/
theorem legendreFive_toPadicIntUnits_neg_one : legendreFive (toPadicIntUnits (-1)) = 1 := by
  apply legendreFive_of_eq_one
  have hv : padicValRat 5 ((-1 : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_neg, Units.val_one, padicValRat.neg, padicValRat.one]
  have h : (toPadicIntUnits (-1) : ℤ_[5]) = -1 := Subtype.ext (by
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    simp)
  rw [h, map_neg, map_one, show (-1 : ZMod 5) = 2 ^ 2 by decide]
  exact quadraticChar_sq_one' (by decide)

/-- The ideal norm of `(a)` is `|a|`. -/
theorem idealNorm_toPrincipalIdeal (a : ℚˣ) :
    (idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) : ℚ) = |(a : ℚ)| := by
  change FractionalIdeal.absNorm ((toPrincipalIdeal (𝓞 ℚ) ℚ a : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
    FractionalIdeal (𝓞 ℚ)⁰ ℚ) = _
  rw [coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton, Algebra.norm_self]
  rfl

/-- `v_{(5)}(x) < 1` on `ℚ` gives `|x|_5 < 1`. -/
theorem norm_lt_one_of_valuation_lt_one {x : ℚ} (h : primeFive.valuation ℚ x < 1) :
    ‖((x : ℚ) : ℚ_[5])‖ < 1 := by
  have h' := (Rat.HeightOneSpectrum.valuation_equiv_padicValuation primeFive).lt_one_iff_lt_one.1 h
  rw [show Rat.HeightOneSpectrum.primesEquiv primeFive = ⟨5, Nat.prime_five⟩ from
    Equiv.apply_symm_apply _ _] at h'
  by_cases hx : x = 0
  · simp [hx]
  · change (if x = 0 then 0 else WithZero.exp (-padicValRat 5 x)) < 1 at h'
    rw [if_neg hx, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h'
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx]
    have : ((5 : ℕ) : ℚ) ^ (-padicValRat 5 x) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num) h'
    exact_mod_cast this

/-- The modulus `m = (5)` of `ℚ`: `m(5) = 1`, no other prime, no real place. -/
def modFive : Modulus ℚ where
  finite := Finsupp.single primeFive 1
  infinite := ∅
  isReal_of_mem _ h := absurd h (Finset.notMem_empty _)

/-- `(·/5)` kills `(a)` for every `a ∈ K_{m,1}`, `m = (5)`. -/
theorem legendreIdealChar_principal (a : ℚˣ) (ha : a ∈ modFive.unitsCongrOne) :
    legendreIdealChar (toPrincipalIdeal (𝓞 ℚ) ℚ a) = 1 := by
  have hv := ha.1 primeFive (by simp [modFive])
  have hv' : primeFive.valuation ℚ ((a : ℚ) - 1) < 1 := by
    refine hv.trans_lt ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp [modFive]
  have h1 := legendreFive_toPadicIntUnits_of_norm_sub_lt a (norm_lt_one_of_valuation_lt_one hv')
  change legendreFive (toPadicIntUnits (idealNorm _)) = 1
  rcases abs_choice (a : ℚ) with h | h
  · rw [show idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) = a from
      Units.ext ((idealNorm_toPrincipalIdeal a).trans h), h1]
  · rw [show idealNorm (toPrincipalIdeal (𝓞 ℚ) ℚ a) = -1 * a from
      Units.ext (by rw [idealNorm_toPrincipalIdeal, h]; simp), map_mul, map_mul,
      legendreFive_toPadicIntUnits_neg_one, h1, one_mul]

/-- The quadratic Hecke character `(·/5)` of `ℚ`, unramified outside `5`: the ideal `(q)`, `q > 0`
prime to `5`, goes to the Legendre symbol `(q/5)`. It admits the modulus `(5)`, hence is
admissible (Milne, *Class field theory*, Ch. V, Example 1.1(c), Remark 4.8).
Catalogue: nt-def-hecke-character-2. -/
def chiFive : IdealHeckeCharacter ℚ {primeFive} where
  toMonoidHom := legendreIdealChar.comp (idealsAwayFrom ℚ _).subtype
  isAdmissibleHom N hN := ⟨modFive, Finset.coe_subset.2 Finsupp.support_single_subset,
    1, one_pos, fun a ha _ h => by
      change legendreIdealChar (toPrincipalIdeal (𝓞 ℚ) ℚ a) ∈ N
      rw [legendreIdealChar_principal a ha]
      exact mem_of_mem_nhds hN⟩

/-- `(2)` lies in `I^S`, `S = {(5)}`. -/
theorem primeIdealUnit_primeTwo_mem :
    primeIdealUnit primeTwo ∈ idealsAwayFrom ℚ (({primeFive} : Finset _) : Set _) :=
  Subgroup.subset_closure ⟨primeTwo, fun h => by
    have := Rat.HeightOneSpectrum.primesEquiv.symm.injective (Finset.mem_singleton.1 h)
    exact absurd (congrArg Subtype.val this) (by decide), rfl⟩

/-- The ideal norm of `(2)` is `2`. -/
theorem idealNorm_primeTwo : (idealNorm (primeIdealUnit primeTwo) : ℚ) = 2 := by
  change FractionalIdeal.absNorm ((primeTwo.asIdeal : Ideal (𝓞 ℚ)) :
    FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 2
  have h : primeTwo.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    change (Ideal.span {((2 : ℕ) : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Nat.cast_ofNat]
  rw [h, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.absNorm_span_singleton,
    Algebra.norm_self, MonoidHom.id_apply, map_ofNat]
  norm_num

/-- Nondegeneracy: `χ((2)) = (2/5) = -1`. -/
theorem chiFive_primeTwo :
    chiFive.toMonoidHom ⟨_, primeIdealUnit_primeTwo_mem⟩ =
      Circle.exp Real.pi := by
  change legendreFive (toPadicIntUnits (idealNorm (primeIdealUnit primeTwo))) = _
  have h2 : idealNorm (primeIdealUnit primeTwo) = Units.mk0 2 two_ne_zero :=
    Units.ext idealNorm_primeTwo
  have hv : padicValRat 5 ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_mk0, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  have hu : (toPadicIntUnits (Units.mk0 2 two_ne_zero) : ℤ_[5]) = 2 := Subtype.ext (by
    rw [coe_toPadicIntUnits, unitPart_of_padicValRat hv]
    change ((2 : ℚ) : ℚ_[5]) = (((2 : ℕ) : ℤ_[5]) : ℚ_[5])
    rw [PadicInt.coe_natCast]
    norm_num)
  rw [h2]
  apply legendreFive_of_eq_neg_one
  rw [hu, map_ofNat]
  exact quadraticChar_neg_one_iff_not_isSquare.2 (by decide)

/-- The Hecke character `(·/5)` is not trivial. -/
theorem chiFive_ne_one : chiFive.toMonoidHom ≠ 1 :=
  fun h => Circle.exp_pi_ne_one (chiFive_primeTwo.symm.trans
    (DFunLike.congr_fun h _))

end NT.Witnesses.NumberTheory.LSeries.Hecke

