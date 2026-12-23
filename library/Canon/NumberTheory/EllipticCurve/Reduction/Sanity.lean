import Canon.NumberTheory.EllipticCurve.Conductor
import Canon.NumberTheory.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NormNum.Prime

open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial

namespace WeierstrassCurve

section Plumbing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Cancellation of a nonzero factor in `ℤᵐ⁰`. -/
theorem one_le_of_le_mul' {a x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (h : x ≤ a * x) :
    1 ≤ a := by
  simpa [mul_assoc, mul_inv_cancel₀ hx] using mul_le_mul_left h x⁻¹

/-- An integral equation has integral `c₄`. -/
theorem val_c₄_le_one' (W : WeierstrassCurve K) [W.IsIntegral R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ ≤ 1 := by
  rw [← integralModel_c₄_eq R W]; exact valuation_le_one _ _

/-- An integral equation has integral `Δ`. -/
theorem val_Δ_le_one' (W : WeierstrassCurve K) [W.IsIntegral R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤ 1 := by
  rw [← integralModel_Δ_eq R W]; exact valuation_le_one _ _

/-- A unit of `R` has valuation `1`. -/
theorem val_algebraMap_eq_one {r : R} (hr : IsUnit r) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K r) = 1 := by
  refine le_antisymm (valuation_le_one _ _) (not_lt.mp fun hlt => ?_)
  have hmem := (valuation_lt_one_iff_mem _ _).mp hlt
  exact (IsLocalRing.mem_maximalIdeal r).mp hmem hr

/-- An element of `R` of valuation `1` is a unit. -/
theorem isUnit_of_val_eq_one {r : R}
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K r) = 1) :
    IsUnit r := by
  by_contra hr
  have hmem : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hr
  exact absurd h (ne_of_lt ((valuation_lt_one_iff_mem _ _).mpr hmem))

/-- A minimal equation has the largest `v(Δ)` among integral equations isomorphic to it. -/
theorem val_Δ_le_of_isMinimal' {W : WeierstrassCurve K} [hW : W.IsMinimal R]
    (C : VariableChange K) [hC : (C • W).IsIntegral R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
  have key :
      valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R (C • W))
        (valuation_Δ_aux R ((1 : VariableChange K) • W)) with h' | h'
    · exact h'
    · exact hW.val_Δ_maximal.2 hC h'
  rw [one_smul] at key
  have := Subtype.coe_le_coe.mpr key
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using this

/-- An integral equation with `v(Δ) = 0` is minimal. -/
theorem isMinimal_of_val_Δ_eq_one {W : WeierstrassCurve K} [hW : W.IsIntegral R]
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = 1) : W.IsMinimal R := by
  refine ⟨⟨by simpa using hW, fun C hC _ => ?_⟩⟩
  show valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [one_smul, ← Subtype.coe_le_coe]
  simp only [valuation_Δ_aux_eq_of_isIntegral]
  rw [hΔ]
  have hC' : (C • W).IsIntegral R := hC
  exact val_Δ_le_one' (R := R) (C • W)

/-- An integral equation with `v(c₄) = 0` is minimal. -/
theorem isMinimal_of_val_c₄' {W : WeierstrassCurve K} [hW : W.IsIntegral R]
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1) : W.IsMinimal R := by
  refine ⟨⟨by simpa using hW, fun C hC _ => ?_⟩⟩
  have hC' : (C • W).IsIntegral R := hC
  show valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [one_smul, ← Subtype.coe_le_coe]
  simp only [valuation_Δ_aux_eq_of_isIntegral]
  rw [variableChange_Δ, map_mul, map_pow]
  have h1 := val_c₄_le_one' (R := R) (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one, pow_le_one_iff (by norm_num)] at h1
  simpa using mul_le_mul_left (pow_le_one' h1 12) _

/-- If `W` is integral with `v(c₄) = 0` and `Δ ≠ 0`, every change `C` to a minimal model
has `v(u) = 0`. -/
theorem val_u_inv_eq_one_of_isMinimal' {W : WeierstrassCurve K} [W.IsIntegral R] (hΔ : W.Δ ≠ 0)
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1) (C : VariableChange K)
    [(C • W).IsMinimal R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) = 1 := by
  have : (C⁻¹ • C • W).IsIntegral R := by rw [inv_smul_smul]; infer_instance
  have hge := val_Δ_le_of_isMinimal' (R := R) (W := C • W) C⁻¹
  rw [inv_smul_smul, variableChange_Δ, map_mul, map_pow] at hge
  have hu1 : 1 ≤ (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) :=
    (one_le_pow_iff (by norm_num : 12 ≠ 0)).mp (one_le_of_le_mul'
      ((Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal R).valuation K)).mpr hΔ) hge)
  have h1 := val_c₄_le_one' (R := R) (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one] at h1
  exact le_antisymm ((pow_le_one_iff (by norm_num)).mp h1) hu1

/-- If some integral `C • W` has `v(Δ) = 0`, so does the minimal equation `W.minimal R`. -/
theorem val_Δ_minimal_eq_one {W : WeierstrassCurve K} (C : VariableChange K)
    [(C • W).IsIntegral R]
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ = 1) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (W.minimal R).Δ = 1 := by
  set C₀ := (W.exists_isMinimal R).choose
  have hm : W.minimal R = C₀ • W := rfl
  have e : (C * C₀⁻¹) • W.minimal R = C • W := by rw [hm, smul_smul, inv_mul_cancel_right]
  have : ((C * C₀⁻¹) • W.minimal R).IsIntegral R := by rw [e]; infer_instance
  have hle := val_Δ_le_of_isMinimal' (R := R) (W := W.minimal R) (C * C₀⁻¹)
  rw [e, h] at hle
  exact le_antisymm (val_Δ_le_one' _) hle

/-- Two minimal equations related by a change of variables have discriminants generating
the same ideal of `R`. -/
theorem span_Δ_eq_of_isMinimal {W : WeierstrassCurve K} [W.IsMinimal R] (C : VariableChange K)
    [(C • W).IsMinimal R] :
    Ideal.span {(W.integralModel R).Δ} = Ideal.span {((C • W).integralModel R).Δ} := by
  have h1 := val_Δ_le_of_isMinimal' (R := R) (W := W) C
  have : (C⁻¹ • C • W).IsIntegral R := by rw [inv_smul_smul]; infer_instance
  have h2 := val_Δ_le_of_isMinimal' (R := R) (W := C • W) C⁻¹
  rw [inv_smul_smul] at h2
  have heq := le_antisymm h2 h1
  rw [← integralModel_Δ_eq R W, ← integralModel_Δ_eq R (C • W)] at heq
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_valuation_eq _ _ heq
  have hmul : (u : R) * (W.integralModel R).Δ = ((C • W).integralModel R).Δ :=
    IsFractionRing.injective R K (by rw [map_mul, ← Algebra.smul_def, ← Units.smul_def, hu])
  rw [← hmul, Ideal.span_singleton_mul_left_unit u.isUnit]

/-- Over a field, the points of an elliptic curve are the affine solutions and `O`. -/
theorem card_point_eq {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card W.toAffine.Point = Nat.card {xy : k × k // W.toAffine.Equation xy.1 xy.2} + 1 := by
  have : Fintype {xy : k × k // W.toAffine.Equation xy.1 xy.2} := Fintype.ofFinite _
  rw [Nat.card_congr (Affine.pointEquiv W.toAffine),
    show Nat.card (WithZero {xy : k × k // W.toAffine.Equation xy.1 xy.2}) =
      Nat.card (Option {xy : k × k // W.toAffine.Equation xy.1 xy.2}) from rfl,
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/-- `y² + y = x³ - x` over `ℤ` (Cremona `37a1`). -/
def W37 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

/-- `Δ(37a1) = 37`. -/
theorem W37_Δ : W37.Δ = 37 := by norm_num [W37, Δ, b₂, b₄, b₆, b₈]

/-- `c₄(37a1) = 48`. -/
theorem W37_c₄ : W37.c₄ = 48 := by norm_num [W37, c₄, b₂, b₄]

/-- The affine solutions of `37a1` over a field `k ≅ ℤ/n`. -/
theorem card_affine_W37 {k : Type*} [Field k] {n : ℕ} (e : k ≃+* ZMod n) :
    Nat.card {xy : k × k // (W37.map (Int.castRingHom k)).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : ZMod n × ZMod n // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) fun xy => ?_)
  obtain ⟨x, y⟩ := xy
  simp only [Affine.equation_iff, W37, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_one,
    map_neg, Equiv.prodCongr_apply, Prod.map, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  constructor
  · intro h
    have := congrArg e h
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_zero] at this
    linear_combination this
  · intro h
    apply e.injective
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_zero]
    linear_combination h

/-- `37a1` is elliptic over a field `k ≅ ℤ/n` in which `37 ≠ 0`. -/
theorem isElliptic_W37 {k : Type*} [Field k] {n : ℕ} (e : k ≃+* ZMod n)
    (h : (37 : ZMod n) ≠ 0) : (W37.map (Int.castRingHom k)).IsElliptic := by
  rw [isElliptic_iff, map_Δ, W37_Δ, isUnit_iff_ne_zero]
  intro h0
  apply h
  calc (37 : ZMod n) = e ((Int.castRingHom k) 37) := by
        rw [eq_intCast, Int.cast_ofNat, map_ofNat]
    _ = 0 := by rw [h0, map_zero]

/-- `37 ∈ ℤ/2`. -/
theorem thirtySeven_ne_zero_two : (37 : ZMod 2) ≠ 0 := by decide

/-- `37 ∈ ℤ/5`. -/
theorem thirtySeven_ne_zero_five : (37 : ZMod 5) ≠ 0 := by decide

/-- `4` affine solutions of `y² + y = x³ - x` over `𝔽_2`. -/
theorem card_affine_37_two :
    Nat.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `7` affine solutions of `y² + y = x³ - x` over `𝔽_5`. -/
theorem card_affine_37_five :
    Nat.card {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `5` is prime. -/
instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `37` is prime. -/
instance reduction_fact_prime_thirtySeven : Fact (Nat.Prime 37) := ⟨by norm_num⟩

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The residue field of `ℤ_p` is finite. -/
instance finite_residueField_padicInt : Finite (ResidueField ℤ_[p]) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Finite.of_equiv (ZMod p) PadicInt.residueField.symm.toEquiv

/-- The residue field of `ℤ_p` has `p` elements. -/
theorem card_residueField_padicInt : Nat.card (ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- The residue field of `ℤ_p` has characteristic `p`. -/
theorem ringChar_residueField_padicInt : ringChar (ResidueField ℤ_[p]) = p := by
  have := charP_of_injective_ringHom (f := (PadicInt.residueField (p := p)).symm.toRingHom)
    PadicInt.residueField.symm.injective p
  exact ringChar.eq _ p

/-- The residue of an integer in `ℤ_p`, read in `ℤ/p`. -/
theorem residueField_algebraMap_int (z : ℤ) :
    PadicInt.residueField (residue ℤ_[p] (algebraMap ℤ ℤ_[p] z)) = (z : ZMod p) := by
  simp only [algebraMap_int_eq, eq_intCast, map_intCast]

/-- An integer prime to `p` is a unit of `ℤ_p`. -/
theorem isUnit_algebraMap_int {z : ℤ} (h : (z : ZMod p) ≠ 0) : IsUnit (algebraMap ℤ ℤ_[p] z) := by
  rw [← residue_ne_zero_iff_isUnit]
  intro h0
  apply h
  have := congrArg PadicInt.residueField h0
  rwa [map_zero, residueField_algebraMap_int] at this

/-- An integer divisible by `p` lies in the maximal ideal of `ℤ_p`. -/
theorem mem_maximalIdeal_algebraMap_int {z : ℤ} (h : (z : ZMod p) = 0) :
    algebraMap ℤ ℤ_[p] z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [← residue_eq_zero_iff]
  apply PadicInt.residueField.injective
  rw [map_zero, residueField_algebraMap_int, h]

end Padic

/-- No nonzero `x ∈ ℤᵐ⁰` has `x ^ 12 · exp (-2) = 1` (`12 ∤ 2`). -/
theorem pow_twelve_mul_exp_neg_two_ne_one {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    x ^ 12 * WithZero.exp (-2 : ℤ) ≠ 1 := by
  rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul, ← WithZero.exp_add, Ne, WithZero.exp_eq_one,
    nsmul_eq_mul]
  omega

/-- The first coefficients of `(1 - a X + q X²)⁻¹`. -/
theorem invOfUnit_quadratic_coeff (a q : ℤ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit
        ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a ∧
      PowerSeries.coeff 2 (PowerSeries.invOfUnit
        ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a ^ 2 - q := by
  generalize hφ : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = φ
  have c1 : PowerSeries.coeff 1 φ = -a := by
    rw [← hφ, Polynomial.coeff_coe]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  have c2 : PowerSeries.coeff 2 φ = q := by
    rw [← hφ, Polynomial.coeff_coe]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  have h0 : PowerSeries.coeff 0 (PowerSeries.invOfUnit φ 1) = 1 := by
    rw [PowerSeries.coeff_invOfUnit]; simp only [↓reduceIte, inv_one, Units.val_one]
  have h1 : PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = a := by
    rw [PowerSeries.coeff_invOfUnit]
    simp only [one_ne_zero, ↓reduceIte, inv_one, Units.val_one, Int.reduceNeg,
      Finset.Nat.antidiagonal_succ, zero_add, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.map_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
      Prod.map_apply, Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert,
      Order.lt_one_iff, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, and_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, c1, h0, mul_one, mul_neg, neg_mul,
      one_mul, neg_neg]
  refine ⟨h1, ?_⟩
  rw [PowerSeries.coeff_invOfUnit]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, inv_one, Units.val_one, Int.reduceNeg,
    Finset.Nat.antidiagonal_succ, Nat.reduceAdd, zero_add, Finset.HasAntidiagonal.antidiagonal_zero,
    Finset.map_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Prod.map_apply, Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert,
    Finset.map_insert, Order.lt_two_iff, Finset.mem_insert, Prod.mk.injEq, zero_ne_one,
    OfNat.ofNat_ne_one, and_self, Finset.mem_singleton, OfNat.zero_ne_ofNat, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.not_ofNat_le_one, OfNat.one_ne_ofNat, one_ne_zero,
    Std.le_refl, c1, h1, neg_mul, Finset.sum_singleton, zero_le, c2, h0, mul_one, one_mul,
    neg_add_rev, neg_neg]
  ring

/-- `y² = x³ + 5` over `ℤ`. -/
def W5 : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 5⟩

/-- `Δ(y² = x³ + 5) = -10800 = -432 · 5²`. -/
theorem W5_Δ : W5.Δ = -10800 := by norm_num [W5, Δ, b₂, b₄, b₆, b₈]

/-- `c₄(y² = x³ + 5) = 0`. -/
theorem W5_c₄ : W5.c₄ = 0 := by norm_num [W5, c₄, b₂, b₄]

/-- `y² = x³ + 5` over `ℚ_5`. -/
noncomputable abbrev E5 : WeierstrassCurve ℚ_[5] := W5.baseChange ℚ_[5]

/-- `5` is a uniformiser of `ℤ_5`: `v(5) = exp (-1)`. -/
theorem val_five :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[5]).valuation ℚ_[5] (algebraMap ℤ_[5] ℚ_[5] 5) =
      WithZero.exp (-1 : ℤ) := by
  rw [valuation_of_algebraMap, intValuation_singleton]
  · norm_num
  · exact (PadicInt.maximalIdeal_eq_span_p (p := 5)).trans (by rw [Nat.cast_ofNat])

/-- `Δ(E5) = -432 · 5²` with `-432` a `5`-adic unit. -/
theorem E5_Δ : E5.Δ = algebraMap ℤ_[5] ℚ_[5] (algebraMap ℤ ℤ_[5] (-432)) *
    algebraMap ℤ_[5] ℚ_[5] 5 ^ 2 := by
  rw [E5, baseChange, map_Δ, W5_Δ, ← IsScalarTower.algebraMap_apply, map_ofNat]
  simp only [algebraMap_int_eq, Int.reduceNeg, eq_intCast, Int.cast_neg, Int.cast_ofNat]
  norm_num

/-- `v(Δ(E5)) = exp (-2)`, i.e. `ord₅ Δ = 2`. -/
theorem val_E5_Δ :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[5]).valuation ℚ_[5] E5.Δ = WithZero.exp (-2 : ℤ) := by
  rw [E5_Δ, map_mul, map_pow, val_algebraMap_eq_one (isUnit_algebraMap_int 5 (by decide)), val_five,
    one_mul, ← WithZero.exp_nsmul]
  norm_num

/-- `y² = x³ + 5` is an elliptic curve over `ℚ_5`. -/
theorem isElliptic_E5 : E5.IsElliptic := by
  rw [isElliptic_iff, E5, baseChange, map_Δ, W5_Δ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The minimal model of `y² = x³ + 5` over `ℚ_5` has additive reduction. -/
theorem hasAdditiveReduction_minimal_E5 : (E5.minimal ℤ_[5]).HasAdditiveReduction ℤ_[5] where
  badReduction := by
    refine lt_of_le_of_ne (val_Δ_le_one' _) ?_
    rw [minimal, variableChange_Δ, map_mul, map_pow, val_E5_Δ]
    exact pow_twelve_mul_exp_neg_two_ne_one (by
      simp only [Units.val_inv_eq_inv_val, map_inv₀, ne_eq, inv_eq_zero, map_eq_zero,
        Units.ne_zero, not_false_eq_true])
  additiveReduction := by
    have hc : E5.c₄ = 0 := by rw [E5, baseChange, map_c₄, W5_c₄, map_zero]
    rw [minimal, variableChange_c₄, hc, mul_zero, map_zero]
    exact zero_lt_one

end Plumbing

section Curves

variable (p : ℕ) [Fact p.Prime]

/-- `37a1` over `ℚ_p`. -/
noncomputable abbrev E37 : WeierstrassCurve ℚ_[p] := W37.baseChange ℚ_[p]

/-- `E37 p` is the base change of its `ℤ_p`-model. -/
theorem E37_eq : E37 p = (W37.baseChange ℤ_[p]).baseChange ℚ_[p] := by
  simp only [E37, baseChange, WeierstrassCurve.map_map]
  congr 1

/-- `E37 p` is integral. -/
instance isIntegral_E37 : (E37 p).IsIntegral ℤ_[p] := ⟨⟨_, E37_eq p⟩⟩

/-- The integral model of `E37 p` is `37a1` over `ℤ_p`. -/
theorem integralModel_E37 : (E37 p).integralModel ℤ_[p] = W37.baseChange ℤ_[p] :=
  map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    ((baseChange_integralModel_eq ℤ_[p] (E37 p)).trans (E37_eq p))

/-- `Δ(E37 p)` comes from `37 ∈ ℤ_p`. -/
theorem E37_Δ : (E37 p).Δ = algebraMap ℤ_[p] ℚ_[p] (algebraMap ℤ ℤ_[p] 37) := by
  rw [← integralModel_Δ_eq ℤ_[p] (E37 p), integralModel_E37, baseChange, map_Δ, W37_Δ]

/-- `c₄(E37 p)` comes from `48 ∈ ℤ_p`. -/
theorem E37_c₄ : (E37 p).c₄ = algebraMap ℤ_[p] ℚ_[p] (algebraMap ℤ ℤ_[p] 48) := by
  rw [← integralModel_c₄_eq ℤ_[p] (E37 p), integralModel_E37, baseChange, map_c₄, W37_c₄]

/-- `E37 p` has good reduction when `p ≠ 37`. -/
theorem hasGoodReduction_E37 (h : (37 : ZMod p) ≠ 0) : (E37 p).HasGoodReduction ℤ_[p] :=
  have hΔ : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (E37 p).Δ = 1 := by
    rw [E37_Δ]
    exact val_algebraMap_eq_one (isUnit_algebraMap_int p (by simpa using h))
  { toIsMinimal := isMinimal_of_val_Δ_eq_one hΔ, goodReduction := hΔ }

/-- The reduction of `E37 p` is `37a1` over the residue field. -/
theorem reduction_E37 [(E37 p).IsMinimal ℤ_[p]] :
    (E37 p).reduction ℤ_[p] = W37.map (Int.castRingHom (ResidueField ℤ_[p])) := by
  rw [reduction, integralModel_E37, baseChange, map_map]
  exact congrArg W37.map (RingHom.ext_int _ _)

/-- The points of the reduction of `E37 p` over the residue field, counted in `ℤ/p`. -/
theorem card_reduction_E37 (h : (37 : ZMod p) ≠ 0) [(E37 p).IsMinimal ℤ_[p]] :
    Nat.card ((E37 p).reduction ℤ_[p]).toAffine.Point =
      Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} + 1 := by
  have := isElliptic_W37 PadicInt.residueField h
  rw [reduction_E37, card_point_eq, card_affine_W37 PadicInt.residueField]

/-- `E37 2` has good reduction (`Δ = 37` is a `2`-adic unit). -/
instance hasGoodReduction_E37_two : (E37 2).HasGoodReduction ℤ_[2] :=
  hasGoodReduction_E37 2 thirtySeven_ne_zero_two

/-- `E37 5` has good reduction (`Δ = 37` is a `5`-adic unit). -/
instance hasGoodReduction_E37_five : (E37 5).HasGoodReduction ℤ_[5] :=
  hasGoodReduction_E37 5 thirtySeven_ne_zero_five

/-- `E37 37` is minimal (`c₄ = 48` is a `37`-adic unit). -/
instance isMinimal_E37_thirtySeven : (E37 37).IsMinimal ℤ_[37] := by
  refine isMinimal_of_val_c₄' ?_
  rw [E37_c₄]
  exact val_algebraMap_eq_one (isUnit_algebraMap_int 37 (by decide))

/-- `v(Δ) > 0` for `E37 37`. -/
theorem val_Δ_E37_thirtySeven :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[37]).valuation ℚ_[37] (E37 37).Δ < 1 := by
  rw [E37_Δ]
  exact (valuation_lt_one_iff_mem _ _).mpr (mem_maximalIdeal_algebraMap_int 37 (by decide))

/-- The minimal model of `E37 37` has multiplicative reduction. -/
theorem hasMultiplicativeReduction_minimal_E37 :
    ((E37 37).minimal ℤ_[37]).HasMultiplicativeReduction ℤ_[37] := by
  have hc : (IsDiscreteValuationRing.maximalIdeal ℤ_[37]).valuation ℚ_[37] (E37 37).c₄ = 1 := by
    rw [E37_c₄]; exact val_algebraMap_eq_one (isUnit_algebraMap_int 37 (by decide))
  have hΔ0 : (E37 37).Δ ≠ 0 := by
    rw [E37_Δ]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_ofNat, PadicInt.algebraMap_apply, ne_eq,
      PadicInt.coe_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true]
  set C₀ := ((E37 37).exists_isMinimal ℤ_[37]).choose
  have hm : (E37 37).minimal ℤ_[37] = C₀ • E37 37 := rfl
  have : (C₀ • E37 37).IsMinimal ℤ_[37] := ((E37 37).exists_isMinimal ℤ_[37]).choose_spec
  have hu := val_u_inv_eq_one_of_isMinimal' hΔ0 hc C₀
  refine { toIsMinimal := inferInstance, badReduction := ?_, multiplicativeReduction := ?_ }
  · rw [hm, variableChange_Δ, map_mul, map_pow, hu, one_pow, one_mul]
    exact val_Δ_E37_thirtySeven
  · rw [hm, variableChange_c₄, map_mul, map_pow, hu, one_pow, one_mul, hc]

/-- `37a1` scaled by `u = 1/2`: `y² + 8y = x³ - 16x` over `ℤ`. -/
def W37Scaled : WeierstrassCurve ℤ := ⟨0, 0, 8, -16, 0⟩

/-- `Δ(y² + 8y = x³ - 16x) = 2¹²·37`. -/
theorem W37Scaled_Δ : W37Scaled.Δ = 151552 := by norm_num [W37Scaled, Δ, b₂, b₄, b₆, b₈]

/-- `y² + 8y = x³ - 16x` over `ℚ_2`. -/
noncomputable abbrev E37Scaled : WeierstrassCurve ℚ_[2] := W37Scaled.baseChange ℚ_[2]

/-- The change of variables `u = 2` (`x = 4x'`, `y = 8y'`). -/
noncomputable def scaleTwo : VariableChange ℚ_[2] := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

/-- `u = 2` takes `y² + 8y = x³ - 16x` to `37a1`. -/
theorem scaleTwo_smul : scaleTwo • E37Scaled = E37 2 := by
  ext <;> simp only [scaleTwo, E37Scaled, E37, W37Scaled, W37, baseChange, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, Int.reduceNeg,
    algebraMap_int_eq, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, map_a₁, map_a₂, map_a₃,
    map_a₄, map_a₆, eq_intCast, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, mul_zero,
    zero_mul, add_zero, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_neg, neg_zero, neg_inj] <;> norm_num

/-- `(scaleTwo • E37Scaled)` is integral. -/
instance isIntegral_scaleTwo_smul : (scaleTwo • E37Scaled).IsIntegral ℤ_[2] := by
  rw [scaleTwo_smul]; infer_instance

/-- The minimal model of `y² + 8y = x³ - 16x` over `ℚ_2` has good reduction. -/
theorem hasGoodReduction_minimal_E37Scaled :
    (E37Scaled.minimal ℤ_[2]).HasGoodReduction ℤ_[2] where
  goodReduction := val_Δ_minimal_eq_one scaleTwo
    (by rw [scaleTwo_smul]; exact (hasGoodReduction_E37_two).goodReduction)

/-- The minimal model of `37a1` over `ℚ_2` has good reduction. -/
theorem hasGoodReduction_minimal_E37_two : ((E37 2).minimal ℤ_[2]).HasGoodReduction ℤ_[2] where
  goodReduction := by
    have : ((1 : VariableChange ℚ_[2]) • E37 2).IsIntegral ℤ_[2] := by
      rw [one_smul]; infer_instance
    exact val_Δ_minimal_eq_one 1 (by rw [one_smul]; exact hasGoodReduction_E37_two.goodReduction)

end Curves

/-- `37a1` is elliptic over `ℚ`. -/
instance isElliptic_W37_rat : (W37.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, baseChange, map_Δ, W37_Δ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Mathlib's `b₂, b₄, b₆, b₈`, `Δ` and `j` of `37a1: y² + y = x³ - x` over `ℚ` are the textbook
values `0, -2, 1, -1`, `37` and `110592/37 = 48³/37`.
Catalogue: nt-not-discriminant-and-j-invariant-of-a-weierstrass-equation. -/
theorem invariants_W37_rat :
    (W37.baseChange ℚ).b₂ = 0 ∧ (W37.baseChange ℚ).b₄ = -2 ∧ (W37.baseChange ℚ).b₆ = 1 ∧
      (W37.baseChange ℚ).b₈ = -1 ∧ (W37.baseChange ℚ).Δ = 37 ∧
      (W37.baseChange ℚ).j = 110592 / 37 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [b₂, baseChange, W37, Int.reduceNeg, algebraMap_int_eq, map_a₁, eq_intCast,
      Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_a₂, mul_zero,
      add_zero]
  · simp only [b₄, baseChange, W37, Int.reduceNeg, algebraMap_int_eq, map_a₄, eq_intCast,
      Int.cast_neg, Int.cast_one, mul_neg, mul_one, map_a₁, Int.cast_zero, map_a₃, add_zero]
  · simp only [b₆, baseChange, W37, Int.reduceNeg, algebraMap_int_eq, map_a₃, eq_intCast,
      Int.cast_one, one_pow, map_a₆, Int.cast_zero, mul_zero, add_zero]
  · norm_num [baseChange, W37, b₈]
  · rw [baseChange, map_Δ, W37_Δ]; simp only [algebraMap_int_eq, eq_intCast, Int.cast_ofNat]
  · rw [j, Units.val_inv_eq_inv_val, coe_Δ', baseChange, map_Δ, map_c₄, W37_Δ, W37_c₄]
    norm_num

section MinimalDiscriminant

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- For a minimal `W` the minimal discriminant ideal is generated by `Δ(W)`. -/
theorem minimalDiscriminantIdeal_of_isMinimal (W : WeierstrassCurve K) [W.IsMinimal R] :
    minimalDiscriminantIdeal R W = Ideal.span {(W.integralModel R).Δ} := by
  have : ((W.exists_isMinimal R).choose • W).IsMinimal R := (W.exists_isMinimal R).choose_spec
  exact (span_Δ_eq_of_isMinimal (R := R) (W := W) (W.exists_isMinimal R).choose).symm

/-- The minimal discriminant ideal is the unit ideal exactly when `E` has good reduction.
Catalogue: nt-def-minimal-weierstrass-equation-reduction-of-an-elliptic-curve. -/
theorem minimalDiscriminantIdeal_eq_top_iff (W : WeierstrassCurve K) :
    minimalDiscriminantIdeal R W = ⊤ ↔ (W.minimal R).HasGoodReduction R := by
  rw [minimalDiscriminantIdeal, Ideal.span_singleton_eq_top]
  constructor
  · intro hu
    exact { toIsMinimal := inferInstance
            goodReduction := by
              rw [← integralModel_Δ_eq R]; exact val_algebraMap_eq_one hu }
  · intro h
    apply isUnit_of_val_eq_one (K := K)
    rw [integralModel_Δ_eq]
    exact h.goodReduction

end MinimalDiscriminant

/-- Mathlib's minimal model and reduction on `37a1` over `ℚ_2`: the equation is already minimal,
and its reduction is `y² + y = x³ - x` over the residue field `𝔽_2`.
Catalogue: nt-def-minimal-weierstrass-equation-reduction-of-an-elliptic-curve. -/
theorem isMinimal_reduction_E37_two :
    (E37 2).IsMinimal ℤ_[2] ∧
      (E37 2).reduction ℤ_[2] = W37.map (Int.castRingHom (ResidueField ℤ_[2])) :=
  ⟨inferInstance, reduction_E37 2⟩

/-- The minimal discriminant of `37a1` at `37` is the ideal `(37)`, the maximal ideal of `ℤ_37`.
Catalogue: nt-def-minimal-weierstrass-equation-reduction-of-an-elliptic-curve. -/
theorem minimalDiscriminantIdeal_E37_thirtySeven :
    minimalDiscriminantIdeal ℤ_[37] (E37 37) = Ideal.span {(37 : ℤ_[37])} ∧
      minimalDiscriminantIdeal ℤ_[37] (E37 37) = IsLocalRing.maximalIdeal ℤ_[37] := by
  have h : minimalDiscriminantIdeal ℤ_[37] (E37 37) = Ideal.span {(37 : ℤ_[37])} := by
    rw [minimalDiscriminantIdeal_of_isMinimal, integralModel_E37, baseChange, map_Δ, W37_Δ]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_ofNat]
  refine ⟨h, ?_⟩
  rw [h, PadicInt.maximalIdeal_eq_span_p]
  simp only [Nat.cast_ofNat]

/-- The non-minimal equation `y² + 8y = x³ - 16x` over `ℚ_2` has discriminant `2¹²·37`, not a
`2`-adic unit, but its minimal discriminant ideal is all of `ℤ_2` (it is `37a1`, good at `2`).
Catalogue: nt-def-minimal-weierstrass-equation-reduction-of-an-elliptic-curve. -/
theorem minimalDiscriminantIdeal_E37Scaled :
    minimalDiscriminantIdeal ℤ_[2] E37Scaled = ⊤ ∧
      (IsDiscreteValuationRing.maximalIdeal ℤ_[2]).valuation ℚ_[2] E37Scaled.Δ < 1 := by
  refine ⟨(minimalDiscriminantIdeal_eq_top_iff _).mpr hasGoodReduction_minimal_E37Scaled, ?_⟩
  have e : E37Scaled.Δ = algebraMap ℤ_[2] ℚ_[2] (algebraMap ℤ ℤ_[2] 151552) := by
    rw [E37Scaled, baseChange, map_Δ, W37Scaled_Δ, ← IsScalarTower.algebraMap_apply]
  rw [e]
  exact (valuation_lt_one_iff_mem _ _).mpr (mem_maximalIdeal_algebraMap_int 2 (by decide))

/-- `37a1` over `ℚ_2` (`Δ = 37`, a `2`-adic unit) has good reduction, and its reduction
`Ē` is an elliptic curve over the residue field (Mathlib's `HasGoodReduction`).
Catalogue: nt-def-reduction-type-of-an-elliptic-curve. -/
theorem hasGoodReduction_E37_two_test :
    (E37 2).HasGoodReduction ℤ_[2] ∧ ((E37 2).reduction ℤ_[2]).IsElliptic :=
  ⟨inferInstance, (hasGoodReduction_iff_isElliptic_reduction (R := ℤ_[2])).mp inferInstance⟩

/-- `37a1` has multiplicative reduction at `37`, hence semi-stable reduction there.
Catalogue: nt-def-reduction-type-of-an-elliptic-curve. -/
theorem hasSemistableReduction_E37_thirtySeven :
    HasSemistableReduction ℤ_[37] (E37 37) ∧
      ¬ ((E37 37).minimal ℤ_[37]).HasGoodReduction ℤ_[37] :=
  ⟨Or.inr hasMultiplicativeReduction_minimal_E37,
    hasMultiplicativeReduction_minimal_E37.not_hasGoodReduction⟩

/-- Semi-stability is a property of the curve, not of the equation: `y² + 8y = x³ - 16x` over `ℚ_2`
is not minimal, yet it is semi-stable (its minimal model `37a1` has good reduction).
Catalogue: nt-def-reduction-type-of-an-elliptic-curve. -/
theorem hasSemistableReduction_E37Scaled :
    HasSemistableReduction ℤ_[2] E37Scaled ∧ ¬ E37Scaled.IsMinimal ℤ_[2] := by
  refine ⟨Or.inl hasGoodReduction_minimal_E37Scaled, fun hmin => ?_⟩
  have hle := val_Δ_le_of_isMinimal' (R := ℤ_[2]) (W := E37Scaled) scaleTwo
  rw [scaleTwo_smul, hasGoodReduction_E37_two.goodReduction] at hle
  exact absurd hle (not_le.mpr (minimalDiscriminantIdeal_E37Scaled.2))

/-- Semi-stable reduction is exactly the absence of additive reduction: `E` is semi-stable iff its
minimal equation does not have additive reduction (Mathlib's trichotomy good / multiplicative /
additive).
Catalogue: nt-def-reduction-type-of-an-elliptic-curve. -/
theorem hasSemistableReduction_iff_not_additive {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    HasSemistableReduction R W ↔ ¬ (W.minimal R).HasAdditiveReduction R := by
  unfold HasSemistableReduction
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := R) (W := W.minimal R) with h | h | h
  · exact iff_of_true (Or.inl h) h.not_hasAdditiveReduction
  · exact iff_of_true (Or.inr h) h.not_hasAdditiveReduction
  · refine iff_of_false ?_ (not_not.2 h)
    rintro (h' | h')
    · exact absurd h h'.not_hasAdditiveReduction
    · exact absurd h h'.not_hasAdditiveReduction

/-- Non-instance: the elliptic curve `y² = x³ + 5` over `ℚ_5` (`ord₅ Δ = 2 < 12`, `c₄ = 0`) has
additive reduction, so it is not semi-stable at `5`.
Catalogue: nt-def-reduction-type-of-an-elliptic-curve. -/
theorem not_hasSemistableReduction_E5 :
    E5.IsElliptic ∧ (E5.minimal ℤ_[5]).HasAdditiveReduction ℤ_[5] ∧
      ¬ HasSemistableReduction ℤ_[5] E5 := by
  refine ⟨isElliptic_E5, hasAdditiveReduction_minimal_E5, ?_⟩
  rintro (h | h)
  · exact absurd hasAdditiveReduction_minimal_E5 h.not_hasAdditiveReduction
  · exact absurd hasAdditiveReduction_minimal_E5 h.not_hasAdditiveReduction

/-- The local conductor exponent of `37a1` at `2` (good reduction): `0`. -/
def localConductorExponent_E37_two : LocalConductorExponent ℤ_[2] (E37 2) where
  exponent := 0
  good _ := rfl
  multiplicative h := absurd h hasGoodReduction_minimal_E37_two.not_hasMultiplicativeReduction
  additive h := absurd h hasGoodReduction_minimal_E37_two.not_hasAdditiveReduction
  additive_tame h := absurd h hasGoodReduction_minimal_E37_two.not_hasAdditiveReduction

/-- The local conductor exponent of `37a1` at `37` (multiplicative reduction): `1`. -/
def localConductorExponent_E37_thirtySeven : LocalConductorExponent ℤ_[37] (E37 37) where
  exponent := 1
  good h := absurd h hasMultiplicativeReduction_minimal_E37.not_hasGoodReduction
  multiplicative _ := rfl
  additive h := absurd h hasMultiplicativeReduction_minimal_E37.not_hasAdditiveReduction
  additive_tame h := absurd h hasMultiplicativeReduction_minimal_E37.not_hasAdditiveReduction

/-- At a prime of good reduction the local conductor is `m_p(E) = 0`: every local
conductor exponent of `37a1` at `2` is `0`.
Catalogue: nt-def-conductor-of-an-elliptic-curve-at-a-prime-local-conductor. -/
theorem exponent_E37_two (f : LocalConductorExponent ℤ_[2] (E37 2)) : f.exponent = 0 :=
  f.good hasGoodReduction_minimal_E37_two

/-- Every local conductor exponent of `37a1` at `37` is `1` (conductor of `37a1` is `37`).
Catalogue: nt-def-conductor-of-an-elliptic-curve-at-a-prime-local-conductor. -/
theorem exponent_E37_thirtySeven (f : LocalConductorExponent ℤ_[37] (E37 37)) :
    f.exponent = 1 ∧ localConductorExponent_E37_thirtySeven.exponent = 1 :=
  ⟨f.multiplicative hasMultiplicativeReduction_minimal_E37, rfl⟩

/-- Semi-stable reduction forces `m_p(E) ≤ 1`.
Catalogue: nt-def-conductor-of-an-elliptic-curve-at-a-prime-local-conductor. -/
theorem exponent_le_one_of_semistable {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} (f : LocalConductorExponent R W) (h : HasSemistableReduction R W) :
    f.exponent ≤ 1 := by
  rcases h with h | h
  · rw [f.good h]; exact zero_le_one
  · rw [f.multiplicative h]

/-- `N_2 = #Ē(𝔽_2) = 5` for `37a1`: the `4` affine solutions of `y² + y = x³ - x` over `𝔽_2` and
the point at infinity.
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem reductionPointCount_E37_two :
    (E37 2).reductionPointCount ℤ_[2] (ResidueField ℤ_[2]) =
        Nat.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} + 1 ∧
      (E37 2).reductionPointCount ℤ_[2] (ResidueField ℤ_[2]) = 5 := by
  have h : (E37 2).reductionPointCount ℤ_[2] (ResidueField ℤ_[2]) =
      Nat.card {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} + 1 := by
    rw [reductionPointCount, Algebra.algebraMap_self, map_id,
      card_reduction_E37 2 thirtySeven_ne_zero_two]
  exact ⟨h, by rw [h, card_affine_37_two]⟩

/-- `a_q` over the residue field `𝔽_2` of `ℤ_2`, for `37a1`, is `#𝔽_2 + 1 - #Ē(𝔽_2) = -2`.
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem traceOfFrobeniusOver_E37_two :
    (E37 2).traceOfFrobeniusOver ℤ_[2] (ResidueField ℤ_[2]) =
        (Nat.card (ZMod 2) : ℤ) + 1 - 5 ∧
      (E37 2).traceOfFrobeniusOver ℤ_[2] (ResidueField ℤ_[2]) = -2 := by
  have h : (E37 2).traceOfFrobeniusOver ℤ_[2] (ResidueField ℤ_[2]) =
      (Nat.card (ZMod 2) : ℤ) + 1 - 5 := by
    rw [traceOfFrobeniusOver, reductionPointCount_E37_two.2, card_residueField_padicInt,
      Nat.card_zmod]
    norm_num
  exact ⟨h, by rw [h, Nat.card_zmod]; norm_num⟩

/-- `a_2(37a1) = -2` (Cremona's tables).
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem traceOfFrobenius_E37_two : (E37 2).traceOfFrobenius ℤ_[2] = -2 := by
  rw [traceOfFrobenius, traceOfFrobeniusOver, reductionPointCount, Algebra.algebraMap_self, map_id,
    card_reduction_E37 2 thirtySeven_ne_zero_two, card_affine_37_two, card_residueField_padicInt]
  norm_num

/-- `a_5(37a1) = -2`: `N_5 = 8` (`7` affine solutions over `𝔽_5` and `O`).
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem traceOfFrobenius_E37_five : (E37 5).traceOfFrobenius ℤ_[5] = -2 := by
  rw [traceOfFrobenius, traceOfFrobeniusOver, reductionPointCount, Algebra.algebraMap_self, map_id,
    card_reduction_E37 5 thirtySeven_ne_zero_five, card_affine_37_five, card_residueField_padicInt]
  norm_num

section AnyField

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [W.HasGoodReduction R] (L : Type*) [Field L] [Finite L]
  [Algebra (ResidueField R) L]

/-- Over any finite extension `L = 𝔽_q` of the residue field, `N_q` is the number of solutions of
the reduced equation `Ē` in `ℙ²(𝔽_q)`: its affine solutions over `L` and the point at infinity.
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem reductionPointCount_eq_card_affine :
    W.reductionPointCount R L = Nat.card {xy : L × L //
      ((W.reduction R).map (algebraMap (ResidueField R) L)).toAffine.Equation xy.1 xy.2} + 1 := by
  have := (hasGoodReduction_iff_isElliptic_reduction (R := R) (W := W)).mp ‹_›
  exact card_point_eq _

/-- Over any finite extension `L = 𝔽_q` of the residue field, `a_q = q + 1 - N_q` is `q` minus the
number of affine solutions of `Ē` over `L` (in `ℤ`), with `q = #L`.
Catalogue: nt-con-trace-of-frobenius-a-p. -/
theorem traceOfFrobeniusOver_eq_card_sub :
    W.traceOfFrobeniusOver R L = (Nat.card L : ℤ) - Nat.card {xy : L × L //
      ((W.reduction R).map (algebraMap (ResidueField R) L)).toAffine.Equation xy.1 xy.2} := by
  rw [traceOfFrobeniusOver, reductionPointCount_eq_card_affine]
  push_cast
  ring

end AnyField

/-- `37a1` is supersingular at `2` (`2 ∣ a_2 = -2`), not ordinary.
Catalogue: nt-def-ordinary-and-supersingular-reduction. -/
theorem hasSupersingularReduction_E37_two :
    (E37 2).HasSupersingularReduction ℤ_[2] ∧ ¬ (E37 2).HasOrdinaryReduction ℤ_[2] := by
  have h : (ringChar (ResidueField ℤ_[2]) : ℤ) ∣ (E37 2).traceOfFrobenius ℤ_[2] := by
    rw [ringChar_residueField_padicInt, traceOfFrobenius_E37_two]; norm_num
  exact ⟨h, fun h' => h' h⟩

/-- `37a1` is ordinary at `5` (`5 ∤ a_5 = -2`), not supersingular.
Catalogue: nt-def-ordinary-and-supersingular-reduction. -/
theorem hasOrdinaryReduction_E37_five :
    (E37 5).HasOrdinaryReduction ℤ_[5] ∧ ¬ (E37 5).HasSupersingularReduction ℤ_[5] := by
  have h : ¬ (ringChar (ResidueField ℤ_[5]) : ℤ) ∣ (E37 5).traceOfFrobenius ℤ_[5] := by
    rw [ringChar_residueField_padicInt, traceOfFrobenius_E37_five]; norm_num
  exact ⟨h, h⟩

/-- The good branch of the local factor `L(E/K, s)` of `Conductor` is
`(1 - a_q q^{-s} + q·q^{-2s})⁻¹`, `q = #k`, with `a_q` this module's trace of Frobenius of the
minimal model.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-good-reduction-case. -/
theorem localLFactor_of_hasGoodReduction {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (ResidueField R)] (W : WeierstrassCurve K) [(W.minimal R).HasGoodReduction R]
    (s : ℂ) :
    W.localLFactor R s =
      (1 - ((W.minimal R).traceOfFrobenius R : ℂ) * (Nat.card (ResidueField R) : ℂ) ^ (-s) +
        (Nat.card (ResidueField R) : ℂ) * ((Nat.card (ResidueField R) : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  have hpoly : W.localPolynomial R = 1 - C ((W.minimal R).traceOfFrobenius R) * X +
      C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
    rw [localPolynomial, if_pos ‹(W.minimal R).HasGoodReduction R›, traceOfFrobenius,
      traceOfFrobeniusOver, reductionPointCount, Algebra.algebraMap_self, map_id]
  rw [localLFactor, hpoly]
  simp only [eq_intCast, map_natCast, map_add, aeval_sub, map_one, map_mul, map_intCast, aeval_X,
    map_pow]

section PowerSeries

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Finite (ResidueField R)]
  (W : WeierstrassCurve K) [(W.minimal R).HasGoodReduction R]

/-- At good reduction Mathlib's local polynomial is `1 - a_p X + q X²`, `a_p` this module's
trace of Frobenius of the minimal model and `q = #k`. -/
theorem localPolynomial_of_hasGoodReduction :
    W.localPolynomial R = 1 - C ((W.minimal R).traceOfFrobenius R) * X +
      C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  rw [localPolynomial, if_pos ‹(W.minimal R).HasGoodReduction R›, traceOfFrobenius,
    traceOfFrobeniusOver, reductionPointCount, Algebra.algebraMap_self, map_id]

/-- The Dirichlet expansion `L(E/K, s) = 1 + a_p q^{-s} + ⋯` at good reduction: the coefficients `0`
and `1` of `localPowerSeries = (1 - a_p T + q T²)⁻¹` are `1` and `a_p`.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-good-reduction-case. -/
theorem localPowerSeries_coeff_zero_one :
    PowerSeries.coeff 0 (W.localPowerSeries R) = 1 ∧
      PowerSeries.coeff 1 (W.localPowerSeries R) = (W.minimal R).traceOfFrobenius R := by
  rw [localPowerSeries, localPolynomial_of_hasGoodReduction]
  refine ⟨?_, (invOfUnit_quadratic_coeff _ _).1⟩
  rw [PowerSeries.coeff_invOfUnit]
  simp only [↓reduceIte, inv_one, Units.val_one]

/-- The coefficient of `q^{-2s}` in `L(E/K, s)` at good reduction is `a_{q²} = a_p² - q`.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-good-reduction-case. -/
theorem localPowerSeries_coeff_two :
    PowerSeries.coeff 2 (W.localPowerSeries R) =
      (W.minimal R).traceOfFrobenius R ^ 2 - Nat.card (ResidueField R) := by
  rw [localPowerSeries, localPolynomial_of_hasGoodReduction]
  exact (invOfUnit_quadratic_coeff _ _).2

end PowerSeries

end WeierstrassCurve
