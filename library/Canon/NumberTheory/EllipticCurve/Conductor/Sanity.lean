import Canon.NumberTheory.EllipticCurve.Conductor
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

open IsDedekindDomain NumberField Polynomial IsDedekindDomain.HeightOneSpectrum
open scoped algebraMap

namespace WeierstrassCurve

section Helpers

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Cancellation of a nonzero factor in `ℤᵐ⁰`. -/
theorem one_le_of_le_mul {a x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (h : x ≤ a * x) :
    1 ≤ a := by
  simpa [mul_assoc, mul_inv_cancel₀ hx] using mul_le_mul_left h x⁻¹

/-- An integral equation has integral `c₄`. -/
theorem val_c₄_le_one (W : WeierstrassCurve K) [W.IsIntegral R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ ≤ 1 := by
  rw [← integralModel_c₄_eq R W]; exact valuation_le_one _ _

/-- An integral equation has integral `Δ`. -/
theorem val_Δ_le_one (W : WeierstrassCurve K) [W.IsIntegral R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤ 1 := by
  rw [← integralModel_Δ_eq R W]; exact valuation_le_one _ _

/-- A minimal equation has the largest `v(Δ)` among integral equations isomorphic to it. -/
theorem val_Δ_le_of_isMinimal {W : WeierstrassCurve K} [hW : W.IsMinimal R] (C : VariableChange K)
    [hC : (C • W).IsIntegral R] :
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

/-- An integral equation with `v(c₄) = 0` is minimal. -/
theorem isMinimal_of_val_c₄ {W : WeierstrassCurve K} [hW : W.IsIntegral R]
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1) : W.IsMinimal R := by
  refine ⟨⟨by simpa using hW, fun C hC _ => ?_⟩⟩
  have hC' : (C • W).IsIntegral R := hC
  show valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [one_smul, ← Subtype.coe_le_coe]
  simp only [valuation_Δ_aux_eq_of_isIntegral]
  rw [variableChange_Δ, map_mul, map_pow]
  have h1 := val_c₄_le_one (R := R) (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one, pow_le_one_iff (by norm_num)] at h1
  simpa using mul_le_mul_left (pow_le_one' h1 12) _

/-- If `W` is integral with `v(c₄) = 0`, `Δ ≠ 0`, every minimal `C • W` has
`v(c₄) = 0`. -/
theorem val_c₄_eq_one_of_isMinimal {W : WeierstrassCurve K} [W.IsIntegral R] (hΔ : W.Δ ≠ 0)
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1) (C : VariableChange K)
    [(C • W).IsMinimal R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).c₄ = 1 := by
  have : (C⁻¹ • C • W).IsIntegral R := by rw [inv_smul_smul]; infer_instance
  have hge := val_Δ_le_of_isMinimal (R := R) (W := C • W) C⁻¹
  rw [inv_smul_smul, variableChange_Δ, map_mul, map_pow] at hge
  have hu1 : 1 ≤ (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) :=
    (one_le_pow_iff (by norm_num : 12 ≠ 0)).mp (one_le_of_le_mul
      ((Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal R).valuation K)).mpr hΔ) hge)
  have h1 := val_c₄_le_one (R := R) (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one] at h1 ⊢
  rw [le_antisymm ((pow_le_one_iff (by norm_num)).mp h1) hu1, one_pow]

/-- If `W` is integral with `v(c₄) = 0`, `Δ ≠ 0`, every change `C` to a minimal model
has `v(u) = 0`. -/
theorem val_u_inv_eq_one_of_isMinimal {W : WeierstrassCurve K} [W.IsIntegral R] (hΔ : W.Δ ≠ 0)
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1) (C : VariableChange K)
    [(C • W).IsMinimal R] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) = 1 := by
  have : (C⁻¹ • C • W).IsIntegral R := by rw [inv_smul_smul]; infer_instance
  have hge := val_Δ_le_of_isMinimal (R := R) (W := C • W) C⁻¹
  rw [inv_smul_smul, variableChange_Δ, map_mul, map_pow] at hge
  have hu1 : 1 ≤ (IsDiscreteValuationRing.maximalIdeal R).valuation K ((C.u⁻¹ : Kˣ) : K) :=
    (one_le_pow_iff (by norm_num : 12 ≠ 0)).mp (one_le_of_le_mul
      ((Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal R).valuation K)).mpr hΔ) hge)
  have h1 := val_c₄_le_one (R := R) (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one] at h1
  exact le_antisymm ((pow_le_one_iff (by norm_num)).mp h1) hu1

/-- Multiplicative reduction is not good. -/
theorem not_good_of_mult {W : WeierstrassCurve K} (h : W.HasMultiplicativeReduction R) :
    ¬ W.HasGoodReduction R :=
  fun hg => (ne_of_lt h.badReduction) hg.goodReduction

/-- Additive reduction is not multiplicative. -/
theorem not_mult_of_add {W : WeierstrassCurve K} (h : W.HasAdditiveReduction R) :
    ¬ W.HasMultiplicativeReduction R :=
  fun hm => (ne_of_lt h.additiveReduction) hm.multiplicativeReduction

/-- Additive reduction is not good. -/
theorem not_good_of_add {W : WeierstrassCurve K} (h : W.HasAdditiveReduction R) :
    ¬ W.HasGoodReduction R :=
  fun hg => (ne_of_lt h.badReduction) hg.goodReduction

variable (R) in
/-- Non-split multiplicative reduction gives Mathlib's local polynomial `1 + T`.
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
theorem localPolynomial_of_nonsplit {W : WeierstrassCurve K}
    (h : (W.minimal R).HasNonsplitMultiplicativeReduction R) : W.localPolynomial R = 1 + X := by
  simp only [localPolynomial]
  rw [if_neg (not_good_of_mult h.toHasMultiplicativeReduction), if_neg h.nonsplit,
    if_pos h.toHasMultiplicativeReduction]

/-- Split multiplicative reduction is not non-split.
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
theorem not_nonsplit_of_split {W : WeierstrassCurve K}
    (h : W.HasSplitMultiplicativeReduction R) : ¬ W.HasNonsplitMultiplicativeReduction R :=
  fun hn => hn.nonsplit h

variable (R) in
/-- Split multiplicative: `L(E/K, s) = (1 - q^{-s})⁻¹`.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-multiplicative-reducti. -/
theorem localLFactor_of_split {W : WeierstrassCurve K}
    (h : (W.minimal R).HasSplitMultiplicativeReduction R) (s : ℂ) :
    W.localLFactor R s = (1 - (Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s))⁻¹ := by
  simp only [localLFactor, localPolynomial]
  rw [if_neg (not_good_of_mult h.toHasMultiplicativeReduction), if_pos h]
  simp

variable (R) in
/-- Non-split multiplicative: `L(E/K, s) = (1 + q^{-s})⁻¹`.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-multiplicative-reducti. -/
theorem localLFactor_of_nonsplit {W : WeierstrassCurve K}
    (h : (W.minimal R).HasNonsplitMultiplicativeReduction R) (s : ℂ) :
    W.localLFactor R s = (1 + (Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s))⁻¹ := by
  rw [localLFactor, localPolynomial_of_nonsplit R h]
  simp

variable (R) in
/-- Additive: `L(E/K, s) = 1`.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-additive-reduction-cas. -/
theorem localLFactor_of_additive {W : WeierstrassCurve K}
    (h : (W.minimal R).HasAdditiveReduction R) (s : ℂ) : W.localLFactor R s = 1 := by
  simp only [localLFactor, localPolynomial]
  rw [if_neg (not_good_of_add h),
    if_neg (fun hs => not_mult_of_add h hs.toHasMultiplicativeReduction),
    if_neg (not_mult_of_add h)]
  simp

end Helpers

section Rational

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- A curve with integer coefficients is integral at every place. -/
theorem isIntegral_of_int (W : WeierstrassCurve ℤ) :
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsIntegral
      (v.adicCompletionIntegers ℚ) :=
  ⟨⟨W.baseChange _, by
    simp only [baseChange, map_map]; congr 1; exact Subsingleton.elim _ _⟩⟩

/-- Some place of `ℚ` lies over `2`. -/
theorem exists_place_two : ∃ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal := by
  have hu : ¬ IsUnit (2 : 𝓞 ℚ) := by
    intro h
    have h' := h.map Rat.ringOfIntegersEquiv
    rw [map_ofNat] at h'
    exact absurd (Int.isUnit_iff.mp h') (by omega)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.span_singleton_eq_top).not.mpr hu)
  have h2 : (2 : 𝓞 ℚ) ∈ M := hle (Ideal.mem_span_singleton_self 2)
  refine ⟨⟨M, hM.isPrime, fun hbot => ?_⟩, h2⟩
  rw [hbot, Ideal.mem_bot] at h2
  simpa using congrArg Rat.ringOfIntegersEquiv h2

/-- At a place over `2`, `v(2) > 0`. -/
theorem val_two_lt_one {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) 2 < 1 := by
  have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ 2) < 1 :=
    (v.valuation_lt_one_iff_mem 2).mpr hv
  have h2 : Valued.v (2 : v.adicCompletion ℚ) ≠ 1 := by
    have := valuedAdicCompletion_eq_valuation (R := 𝓞 ℚ) (K := ℚ) v 2
    simp only [map_ofNat] at this h1
    rw [this]; exact h1.ne
  have h3 : (2 : v.adicCompletionIntegers ℚ) ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one]
    exact h2
  have h4 := ((IsDiscreteValuationRing.maximalIdeal
    (v.adicCompletionIntegers ℚ)).valuation_lt_one_iff_mem (K := v.adicCompletion ℚ) 2).mpr h3
  have e1 : algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) 2 = 2 := map_ofNat _ 2
  simpa [e1] using h4

/-- `y² + xy = x³ - 1` over `ℤ`. -/
def ex431Int : WeierstrassCurve ℤ := ⟨1, 0, 0, 0, -1⟩

/-- `y² + xy = x³ - 1` over `ℚ` (`Δ = -431`, `c₄ = 1`). -/
noncomputable abbrev ex431 : WeierstrassCurve ℚ := ex431Int.baseChange ℚ

/-- `y² + 2xy = x³ - 64` over `ℤ`. -/
def ex431ScaledInt : WeierstrassCurve ℤ := ⟨2, 0, 0, 0, -64⟩

/-- `y² + 2xy = x³ - 64` over `ℚ`: `ex431` scaled by `u = 1/2`. -/
noncomputable abbrev ex431Scaled : WeierstrassCurve ℚ := ex431ScaledInt.baseChange ℚ

/-- The cusp `y² = x³` over `ℚ`. -/
def cusp : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩

/-- The change of variables `u = 2` over `ℚ`. -/
noncomputable def C₂ : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

/-- `c₄ = 1` for `y² + xy = x³ - 1`. -/
theorem ex431_c₄ : ex431.c₄ = 1 := by
  simp [ex431, ex431Int, c₄, b₂, b₄]

/-- `Δ = -431` for `y² + xy = x³ - 1`. -/
theorem ex431_Δ : ex431.Δ = -431 := by
  simp [ex431, ex431Int, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- `Δ = 2¹² · (-431)` for `y² + 2xy = x³ - 64`. -/
theorem ex431Scaled_Δ : ex431Scaled.Δ = 2 ^ 12 * -431 := by
  simp [ex431Scaled, ex431ScaledInt, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- `u = 2` takes `y² + 2xy = x³ - 64` to `y² + xy = x³ - 1`. -/
theorem C₂_smul_ex431Scaled : C₂ • ex431Scaled = ex431 := by
  ext <;> norm_num [C₂, ex431Scaled, ex431ScaledInt, ex431, ex431Int, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆]

/-- `v(c₄) = 0` for `y² + xy = x³ - 1` at every place. -/
theorem ex431_val_c₄ :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (ex431.baseChange (v.adicCompletion ℚ)).c₄ = 1 := by
  rw [baseChange, map_c₄, ex431_c₄, map_one, map_one]

/-- `Δ ≠ 0` for `y² + xy = x³ - 1` over `ℚ_v`. -/
theorem ex431_Δ_ne_zero : (ex431.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
  rw [baseChange, map_Δ, ex431_Δ]; exact (_root_.map_ne_zero _).mpr (by norm_num)

/-- `y² + xy = x³ - 1` is a global minimal model.
Catalogue: nt-con-global-minimal-weierstrass-model. -/
theorem isGlobalMinimal_ex431 : ex431.IsGlobalMinimal := fun v =>
  have := isIntegral_of_int v ex431Int
  isMinimal_of_val_c₄ (ex431_val_c₄ v)

/-- `y² + 2xy = x³ - 64` is integral but not a global minimal model (not minimal at `2`).
Catalogue: nt-con-global-minimal-weierstrass-model. -/
theorem not_isGlobalMinimal_ex431Scaled : ¬ ex431Scaled.IsGlobalMinimal := by
  intro h
  obtain ⟨v, hv⟩ := exists_place_two
  have := h v
  have e : C₂.baseChange (v.adicCompletion ℚ) •
      ex431Scaled.baseChange (v.adicCompletion ℚ) = ex431.baseChange (v.adicCompletion ℚ) := by
    rw [← C₂_smul_ex431Scaled]
    simp only [VariableChange.baseChange, baseChange, map_variableChange]
  have : (C₂.baseChange (v.adicCompletion ℚ) • ex431Scaled.baseChange
      (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) := by
    rw [e]; exact isIntegral_of_int v ex431Int
  have hle := val_Δ_le_of_isMinimal (R := v.adicCompletionIntegers ℚ)
    (W := ex431Scaled.baseChange (v.adicCompletion ℚ)) (C₂.baseChange (v.adicCompletion ℚ))
  rw [variableChange_Δ, map_mul, map_pow] at hle
  have hne : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (ex431Scaled.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [Ne, Valuation.zero_iff, baseChange, map_Δ, ex431Scaled_Δ]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have hle' := mul_le_mul_left hle ((IsDiscreteValuationRing.maximalIdeal
    (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
      (ex431Scaled.baseChange (v.adicCompletion ℚ)).Δ)⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, pow_le_one_iff (by norm_num)] at hle'
  have hu : (((C₂.baseChange (v.adicCompletion ℚ)).u⁻¹ : (v.adicCompletion ℚ)ˣ) :
      v.adicCompletion ℚ) = 2⁻¹ := by
    simp [C₂, VariableChange.baseChange, VariableChange.map]
  rw [hu, map_inv₀] at hle'
  have h2ne0 : (2 : v.adicCompletion ℚ) ≠ 0 := by
    simpa using (_root_.map_ne_zero (algebraMap ℚ (v.adicCompletion ℚ))).mpr
      (two_ne_zero : (2 : ℚ) ≠ 0)
  have h2ne := (Valuation.ne_zero_iff ((IsDiscreteValuationRing.maximalIdeal
    (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ))).mpr h2ne0
  have h3 := mul_le_mul_left hle' ((IsDiscreteValuationRing.maximalIdeal
    (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ) 2)
  rw [inv_mul_cancel₀ h2ne, one_mul] at h3
  exact absurd (val_two_lt_one hv) (not_lt.mpr h3)

/-- `Δ^min` of `y² + xy = x³ - 1` is negative (the sign of `Δ` survives: `u^{12} > 0`).
Catalogue: nt-def-minimal-discriminant-of-an-elliptic-curve. -/
theorem minimalDiscriminant_ex431_neg : ex431.minimalDiscriminant < 0 := by
  have hne : Nonempty ex431.GlobalMinimalModel :=
    ⟨⟨1, by rw [one_smul]; exact isGlobalMinimal_ex431⟩⟩
  rw [minimalDiscriminant, dif_pos hne, GlobalMinimalModel.model, variableChange_Δ, ex431_Δ]
  exact mul_neg_of_pos_of_neg (Even.pow_pos (by decide) (Units.ne_zero _)) (by norm_num)

/-- The non-minimal equation `y² + 2xy = x³ - 64` has a global minimal model (`u = 2`).
Catalogue: nt-con-global-minimal-weierstrass-model. -/
theorem nonempty_globalMinimalModel_ex431Scaled : Nonempty ex431Scaled.GlobalMinimalModel :=
  ⟨⟨C₂, by rw [C₂_smul_ex431Scaled]; exact isGlobalMinimal_ex431⟩⟩

/-- `Δ^min` is not the discriminant of the non-minimal equation `y² + 2xy = x³ - 64`.
Catalogue: nt-def-minimal-discriminant-of-an-elliptic-curve. -/
theorem minimalDiscriminant_ex431Scaled_ne :
    ex431Scaled.minimalDiscriminant ≠ ex431Scaled.Δ := by
  have hne : Nonempty ex431Scaled.GlobalMinimalModel :=
    ⟨⟨C₂, by rw [C₂_smul_ex431Scaled]; exact isGlobalMinimal_ex431⟩⟩
  rw [minimalDiscriminant, dif_pos hne]
  generalize hne.some = M
  intro heq
  obtain ⟨v, hv⟩ := exists_place_two
  have := M.isGlobalMinimal v
  have e : (C₂ * M.toVariableChange⁻¹).baseChange (v.adicCompletion ℚ) •
      M.model.baseChange (v.adicCompletion ℚ) = ex431.baseChange (v.adicCompletion ℚ) := by
    rw [GlobalMinimalModel.model, ← C₂_smul_ex431Scaled]
    simp only [VariableChange.baseChange, baseChange, map_variableChange, mul_smul, inv_smul_smul]
  have : ((C₂ * M.toVariableChange⁻¹).baseChange (v.adicCompletion ℚ) •
      M.model.baseChange (v.adicCompletion ℚ)).IsIntegral (v.adicCompletionIntegers ℚ) := by
    rw [e]; exact isIntegral_of_int v ex431Int
  have hle := val_Δ_le_of_isMinimal (R := v.adicCompletionIntegers ℚ)
    (W := M.model.baseChange (v.adicCompletion ℚ)) ((C₂ * M.toVariableChange⁻¹).baseChange _)
  rw [e, baseChange, baseChange, map_Δ, map_Δ, heq, ex431_Δ, ex431Scaled_Δ] at hle
  simp only [map_mul, map_pow, map_ofNat] at hle
  have hx : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (algebraMap ℚ (v.adicCompletion ℚ) (-431)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr (by norm_num))
  have h1 := (one_le_pow_iff (by norm_num : 12 ≠ 0)).mp (one_le_of_le_mul hx hle)
  exact absurd (val_two_lt_one hv) (not_lt.mpr h1)

/-- `y² + xy = x³ - 1` is semistable: `c₄ = 1` is a unit at every place, so each bad place is
multiplicative.
Catalogue: nt-def-semistable-elliptic-curve-2. -/
theorem isSemistable_ex431 : ex431.IsSemistable := by
  intro v
  have := isIntegral_of_int v ex431Int
  have : (((ex431.baseChange (v.adicCompletion ℚ)).exists_isMinimal
      (v.adicCompletionIntegers ℚ)).choose • ex431.baseChange (v.adicCompletion ℚ)).IsMinimal
        (v.adicCompletionIntegers ℚ) :=
    ((ex431.baseChange (v.adicCompletion ℚ)).exists_isMinimal _).choose_spec
  have hc : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (ex431.minimalAt v).c₄ = 1 :=
    val_c₄_eq_one_of_isMinimal (ex431_Δ_ne_zero v) (ex431_val_c₄ v) _
  rcases (val_Δ_le_one (R := v.adicCompletionIntegers ℚ) (ex431.minimalAt v)).lt_or_eq with h | h
  · exact Or.inr { toIsMinimal := inferInstance, badReduction := h, multiplicativeReduction := hc }
  · exact Or.inl { toIsMinimal := inferInstance, goodReduction := h }

/-- `(n : 𝓞 ℚ)` lies in `v` iff `v(n) > 0` in the completion `ℚ_v`. -/
theorem val_intCast_lt_one_iff (n : ℤ) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (n : v.adicCompletion ℚ) < 1 ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by
  have e1 : algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) n = n :=
    map_intCast _ n
  rw [← e1, valuation_lt_one_iff_mem]
  change (n : v.adicCompletionIntegers ℚ) ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have h := valuedAdicCompletion_eq_valuation (K := ℚ) v (n : 𝓞 ℚ)
  have h' := v.valuation_lt_one_iff_mem (K := ℚ) (n : 𝓞 ℚ)
  have h1 := v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)
  simp only [map_intCast] at h h' h1
  rw [← h']
  push_cast
  rw [h]
  exact ⟨fun h => lt_of_le_of_ne h1 h, ne_of_lt⟩

/-- The minimal model of `y² + xy = x³ - 1` at `v` has `v(Δ) = v(-431)`. -/
theorem ex431_minimalAt_val_Δ :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (ex431.minimalAt v).Δ =
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) ((-431 : ℤ) : v.adicCompletion ℚ) := by
  have := isIntegral_of_int v ex431Int
  have : (((ex431.baseChange (v.adicCompletion ℚ)).exists_isMinimal
      (v.adicCompletionIntegers ℚ)).choose • ex431.baseChange (v.adicCompletion ℚ)).IsMinimal
        (v.adicCompletionIntegers ℚ) :=
    ((ex431.baseChange (v.adicCompletion ℚ)).exists_isMinimal _).choose_spec
  rw [minimalAt, minimal, variableChange_Δ, map_mul, map_pow,
    val_u_inv_eq_one_of_isMinimal (ex431_Δ_ne_zero v) (ex431_val_c₄ v), one_pow, one_mul,
    baseChange, map_Δ, ex431_Δ]
  simp

/-- `431` is prime in `𝓞 ℚ`. -/
theorem prime_431 : Prime (431 : 𝓞 ℚ) := by
  rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
  simp only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_ofNat]
  exact Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The place `(431)` of `ℚ`. -/
def v431 : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {431}, (Ideal.span_singleton_prime prime_431.ne_zero).mpr prime_431, by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact prime_431.ne_zero⟩

/-- A place containing `431` is `(431)`. -/
theorem eq_v431 (h : (431 : 𝓞 ℚ) ∈ v.asIdeal) : v = v431 := by
  have hmax : (Ideal.span {(431 : 𝓞 ℚ)}).IsMaximal :=
    v431.isPrime.isMaximal v431.ne_bot
  have := hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)
  exact HeightOneSpectrum.ext this.symm

/-- `N((431)) = 431`. -/
theorem absNorm_v431 : Ideal.absNorm v431.asIdeal = 431 := by
  rw [v431, Ideal.absNorm_span_singleton, show (431 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 431 from
    (map_ofNat _ 431).symm, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
    Module.finrank_self, pow_one]
  rfl

/-- `y² + xy = x³ - 1` has bad (multiplicative) reduction exactly at `431`. -/
theorem ex431_mult_iff :
    (ex431.minimalAt v).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) ↔ v = v431 := by
  have key : (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation
      (v.adicCompletion ℚ) (ex431.minimalAt v).Δ < 1 ↔ v = v431 := by
    rw [ex431_minimalAt_val_Δ, val_intCast_lt_one_iff]
    push_cast
    rw [neg_mem_iff]
    refine ⟨eq_v431 v, fun h => ?_⟩
    subst h; exact Ideal.mem_span_singleton_self _
  refine ⟨fun hm => key.mp hm.badReduction, fun h => ?_⟩
  rcases isSemistable_ex431 v with hg | hm
  · exact absurd hg.goodReduction (key.mpr h).ne
  · exact hm

/-- The minimal model of the cusp has `c₄ = 0`. -/
theorem cusp_minimalAt_c₄ : (cusp.minimalAt v).c₄ = 0 := by
  rw [minimalAt, minimal, variableChange_c₄, baseChange, map_c₄]
  simp [cusp, c₄, b₂, b₄]

/-- The minimal model of the cusp has `Δ = 0`. -/
theorem cusp_minimalAt_Δ : (cusp.minimalAt v).Δ = 0 := by
  rw [minimalAt, minimal, variableChange_Δ, baseChange, map_Δ]
  simp [cusp, Δ, b₂, b₄, b₆, b₈]

/-- The cusp `y² = x³` has additive reduction at every place. -/
theorem cusp_hasAdditiveReduction :
    (cusp.minimalAt v).HasAdditiveReduction (v.adicCompletionIntegers ℚ) :=
  { toIsMinimal := inferInstance
    badReduction := by rw [cusp_minimalAt_Δ, map_zero]; exact zero_lt_one
    additiveReduction := by rw [cusp_minimalAt_c₄, map_zero]; exact zero_lt_one }

/-- The cusp `y² = x³` is not semistable.
Catalogue: nt-def-semistable-elliptic-curve-2. -/
theorem not_isSemistable_cusp : ¬ cusp.IsSemistable := by
  intro h
  obtain ⟨v, -⟩ := exists_place_two
  rcases h v with hg | hm
  · have := hg.goodReduction
    rw [cusp_minimalAt_Δ, map_zero] at this; exact zero_ne_one this
  · have := hm.multiplicativeReduction
    rw [cusp_minimalAt_c₄, map_zero] at this; exact zero_ne_one this

/-- The local L-factor of the cusp is `1` (additive reduction) at every place.
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-additive-reduction-cas. -/
theorem localLFactor_cusp (s : ℂ) :
    (cusp.baseChange (v.adicCompletion ℚ)).localLFactor (v.adicCompletionIntegers ℚ) s = 1 :=
  localLFactor_of_additive _ (cusp_hasAdditiveReduction v) s

end Rational

/-- With a single nonzero exponent `m_{v₀} = k`, `N_E = N(v₀)^k`.
Catalogue: nt-con-conductor-of-an-elliptic-curve-over-q. -/
theorem natConductor_of_single {W : WeierstrassCurve ℚ} (f : W.ConductorExponent)
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) (h : ∀ v, v ≠ v₀ → f.toFun v = 0)
    (h₀ : f.toFun v₀ = k) : f.natConductor = Ideal.absNorm v₀.asIdeal ^ k := by
  rw [ConductorExponent.natConductor, ConductorExponent.conductor,
    finprod_eq_single _ v₀ (fun v hv => by rw [h v hv, pow_zero]), h₀, map_pow]

/-- Good reduction everywhere gives `N_E = 1`.
Catalogue: nt-con-conductor-of-an-elliptic-curve-over-q. -/
theorem natConductor_of_good {W : WeierstrassCurve ℚ} (f : W.ConductorExponent)
    (h : ∀ v, f.toFun v = 0) : f.natConductor = 1 := by
  rw [ConductorExponent.natConductor, ConductorExponent.conductor]
  simp only [h, pow_zero, finprod_one, map_one]

/-- `y² + xy = x³ - 1` has conductor `431` for every admissible family of exponents (semistable,
so no wild data at `2`, `3`).
Catalogue: nt-con-conductor-of-an-elliptic-curve-over-q. -/
theorem natConductor_ex431 : ∀ f : ex431.ConductorExponent, f.natConductor = 431 := by
  intro f
  have h0 : ∀ v, v ≠ v431 → f.toFun v = 0 := by
    intro v hv
    rcases isSemistable_ex431 v with hg | hm
    · exact f.good v hg
    · exact absurd ((ex431_mult_iff v).mp hm) hv
  rw [natConductor_of_single f v431 1 h0 (f.multiplicative _ ((ex431_mult_iff v431).mpr rfl)),
    absNorm_v431, pow_one]

section Differential

variable {F : Type*} [Field F]

/-- `2y + a₁x + a₃ ≠ 0` in the function field (char `≠ 2`). -/
theorem mk_polynomialY_ne_zero (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  intro hdvd
  have hY : W.toAffine.polynomialY ≠ 0 := by
    intro h0
    have := congrArg (fun P => P.coeff 1) h0
    simp [Affine.polynomialY, h2] at this
  have h1 := natDegree_le_of_dvd hdvd hY
  rw [Affine.natDegree_polynomial] at h1
  have h2' : W.toAffine.polynomialY.natDegree ≤ 1 := natDegree_linear_le
  omega

/-- `(2y + a₁x + a₃) ω = dx` (away from characteristic `2`).
Catalogue: nt-con-n-ron-differential. -/
theorem polynomialY_smul_invariantDifferential (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) •
        W.kaehlerInvariantDifferential =
      KaehlerDifferential.D F W.toAffine.FunctionField
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine (C X))) := by
  rw [kaehlerInvariantDifferential, smul_smul, mul_inv_cancel₀ (mk_polynomialY_ne_zero W h2),
    one_smul]

/-- Degenerate case: in characteristic `2` with `a₁ = a₃ = 0` the junk value is `0`.
Catalogue: nt-con-n-ron-differential. -/
theorem invariantDifferential_char_two (a₂ a₄ a₆ : ZMod 2) :
    (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve (ZMod 2)).kaehlerInvariantDifferential =
      0 := by
  have h : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve (ZMod 2)).toAffine.polynomialY = 0 := by
    simp only [Affine.polynomialY]
    rw [show (2 : ZMod 2) = 0 from rfl]; simp
  rw [kaehlerInvariantDifferential, h, map_zero, map_zero, inv_zero, zero_smul]

/-- The invariant derivation `x ↦ 2y + a₁x + a₃`, `y ↦ 3x² + 2a₂x + a₄ - a₁y`
of `F(W)`, built as the `F`-algebra map `F(W) → F(W)[ε]`, `z ↦ z + D(z) ε`. -/
theorem exists_derivation_x (W : WeierstrassCurve F) :
    ∃ D : Derivation F W.toAffine.FunctionField W.toAffine.FunctionField,
      D (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine (C X))) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) := by
  set x : W.toAffine.FunctionField := algebraMap W.toAffine.CoordinateRing _
    (Affine.CoordinateRing.mk W.toAffine (C X)) with hx
  set y : W.toAffine.FunctionField := algebraMap W.toAffine.CoordinateRing _
    (Affine.CoordinateRing.mk W.toAffine X) with hy
  set c : F →+* W.toAffine.FunctionField := algebraMap F _
  set P : W.toAffine.FunctionField := 2 * y + c W.a₁ * x + c W.a₃
  set Q : W.toAffine.FunctionField := 3 * x ^ 2 + 2 * c W.a₂ * x + c W.a₄ - c W.a₁ * y
  have hc : ∀ a : F, algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine (C (C a))) = c a := fun a => by
    simp only [c, IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing
      W.toAffine.FunctionField]; rfl
  have hW : y ^ 2 + c W.a₁ * x * y + c W.a₃ * y =
      x ^ 3 + c W.a₂ * x ^ 2 + c W.a₄ * x + c W.a₆ := by
    have h0 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomial) = 0 := by
      rw [show Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomial = 0 from
        AdjoinRoot.mk_self, map_zero]
    rw [← sub_eq_zero, ← h0]
    simp only [Affine.polynomial, map_sub, map_add, map_mul, map_pow, hc, x, y]
    ring
  have hP : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) = P := by
    simp only [Affine.polynomialY, map_add, map_mul, hc, P, x, y, map_ofNat]
    ring
  set g₁ : F[X] →+* TrivSqZeroExt W.toAffine.FunctionField W.toAffine.FunctionField :=
    eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp c) (TrivSqZeroExt.inl x + TrivSqZeroExt.inr P)
  have hroot :
      W.toAffine.polynomial.eval₂ g₁ (TrivSqZeroExt.inl y + TrivSqZeroExt.inr Q) = 0 := by
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_C, g₁, coe_eval₂RingHom, RingHom.coe_comp, Function.comp_apply]
    ext
    · simp [TrivSqZeroExt.fst_pow]
      linear_combination hW
    · simp [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_mul, P, Q]
      ring
  set g := AdjoinRoot.lift g₁ _ hroot
  have hgC : ∀ a : F, g (Affine.CoordinateRing.mk W.toAffine (C (C a))) =
      TrivSqZeroExt.inl (c a) := fun a => by
    simp only [g, Affine.CoordinateRing.mk, AdjoinRoot.lift_mk, eval₂_C, g₁, coe_eval₂RingHom,
      RingHom.coe_comp, Function.comp_apply, TrivSqZeroExt.inlHom_apply]
  have hgX : g (Affine.CoordinateRing.mk W.toAffine (C X)) =
      TrivSqZeroExt.inl x + TrivSqZeroExt.inr P := by
    simp only [g, Affine.CoordinateRing.mk, AdjoinRoot.lift_mk, eval₂_C, g₁, coe_eval₂RingHom,
      eval₂_X]
  have hgY : g (Affine.CoordinateRing.mk W.toAffine X) =
      TrivSqZeroExt.inl y + TrivSqZeroExt.inr Q := by
    simp only [g, Affine.CoordinateRing.mk, AdjoinRoot.lift_mk, eval₂_X]
  have hfst : (TrivSqZeroExt.fstHom F W.toAffine.FunctionField
      W.toAffine.FunctionField).toRingHom.comp g = algebraMap _ _ := by
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_)
    · ext a
      change (g (Affine.CoordinateRing.mk W.toAffine (C (C a)))).fst =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine (C (C a)))
      rw [hgC, hc]; rfl
    · change (g (Affine.CoordinateRing.mk W.toAffine (C X))).fst = x
      rw [hgX]; simp
    · change (g (Affine.CoordinateRing.mk W.toAffine X)).fst = y
      rw [hgY]; simp
  have hunit : ∀ a : nonZeroDivisors W.toAffine.CoordinateRing, IsUnit (g a) := fun a => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (g a).fst =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (a : W.toAffine.CoordinateRing) :=
      congrArg (fun f : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField => f a) hfst
    rw [this]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2).isUnit
  set Φ : W.toAffine.FunctionField →+* TrivSqZeroExt _ _ := IsLocalization.lift hunit
  have hΦ : ∀ z, (Φ z).fst = z := by
    have : (TrivSqZeroExt.fstHom F W.toAffine.FunctionField
        W.toAffine.FunctionField).toRingHom.comp Φ = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors W.toAffine.CoordinateRing) ?_
      rw [RingHom.comp_assoc, IsLocalization.lift_comp, hfst]; rfl
    exact fun z => congrArg (fun f : W.toAffine.FunctionField →+* _ => f z) this
  have hΦc : ∀ a : F, Φ (c a) = TrivSqZeroExt.inl (c a) := fun a => by
    rw [← hc a, IsLocalization.lift_eq, hgC, hc]
  let D : Derivation F W.toAffine.FunctionField W.toAffine.FunctionField := Derivation.mk'
    { toFun := fun z => (Φ z).snd
      map_add' := fun a b => by simp
      map_smul' := fun a z => by
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
        rw [show algebraMap F _ a = c a from rfl, hΦc, TrivSqZeroExt.inl_mul_eq_smul,
          TrivSqZeroExt.snd_smul, Algebra.smul_def]
        rfl }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hΦ,
        op_smul_eq_smul, smul_eq_mul])
  refine ⟨D, ?_⟩
  rw [hP]
  show (Φ x).snd = P
  rw [IsLocalization.lift_eq, hgX]; simp

/-- The invariant differential is nonzero away from characteristic `2`: the invariant derivation
sends `ω` to `1`.
Catalogue: nt-con-n-ron-differential. -/
theorem kaehlerInvariantDifferential_ne_zero (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) :
    W.kaehlerInvariantDifferential ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_derivation_x W
  intro h
  have := congrArg D.liftKaehlerDifferential h
  rw [kaehlerInvariantDifferential, map_smul, Derivation.liftKaehlerDifferential_comp_D, hD,
    smul_eq_mul, inv_mul_cancel₀ (mk_polynomialY_ne_zero W h2), map_zero] at this
  exact one_ne_zero this

/-- `ω ≠ 0` for `y² + xy = x³ - 1` over `ℚ`.
Catalogue: nt-con-n-ron-differential. -/
theorem kaehlerInvariantDifferential_ex431_ne_zero : ex431.kaehlerInvariantDifferential ≠ 0 :=
  kaehlerInvariantDifferential_ne_zero _ two_ne_zero

/-- The Néron differential of `M = (C, …)`, on `W`'s function field, is the invariant
differential `dx' / (2y' + a₁'x' + a₃')` of `C • W` in the coordinates `x' = u⁻²(x - r)`,
`y' = u⁻³(y - s(x - r) - t)` of the change of variables (this fixes the direction `u • ω_W`).
Catalogue: nt-con-n-ron-differential. -/
theorem neronDifferential_transport {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} (M : W.GlobalMinimalModel) :
    let c := algebraMap K W.toAffine.FunctionField
    let x := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine (C X))
    let y := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine X)
    let u : K := ((M.toVariableChange.u⁻¹ : Kˣ) : K)
    let x' := c (u ^ 2) * (x - c M.toVariableChange.r)
    let y' := c (u ^ 3) * (y - c M.toVariableChange.s * (x - c M.toVariableChange.r) -
      c M.toVariableChange.t)
    (2 * y' + c M.model.a₁ * x' + c M.model.a₃) • M.neronDifferential =
      KaehlerDifferential.D K W.toAffine.FunctionField x' := by
  intro c x y u x' y'
  have hP := mk_polynomialY_ne_zero W (two_ne_zero (α := K))
  have hPe : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) =
        2 * y + c W.a₁ * x + c W.a₃ := by
    simp only [Affine.polynomialY, map_add, map_mul, map_ofNat, x, y, c,
      IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField]
    rw [← add_assoc]; rfl
  have hu : u * (M.toVariableChange.u : K) = 1 := Units.inv_mul _
  have key : 2 * y' + c M.model.a₁ * x' + c M.model.a₃ =
      c (u ^ 3) * algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY) := by
    rw [hPe]
    simp only [x', y', GlobalMinimalModel.model, variableChange_a₁, variableChange_a₃, map_mul,
      map_pow, map_add, map_ofNat, u]
    ring
  have hD : KaehlerDifferential.D K W.toAffine.FunctionField x' =
      c (u ^ 2) • KaehlerDifferential.D K W.toAffine.FunctionField x := by
    simp only [x', Derivation.leibniz, map_sub, Derivation.map_algebraMap, c, sub_zero,
      smul_zero, add_zero]
  rw [key, hD, GlobalMinimalModel.neronDifferential, kaehlerInvariantDifferential,
    ← algebraMap_smul W.toAffine.FunctionField (M.toVariableChange.u : K), smul_smul, smul_smul]
  congr 1
  rw [show algebraMap K W.toAffine.FunctionField (M.toVariableChange.u : K) = c _ from rfl]
  field_simp
  rw [← map_mul]
  congr 1
  linear_combination (u ^ 2) * hu

end Differential

section Tate

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]

/-- When a Tate period exists, `tatePeriod` is one, and lies in the punctured open unit disc.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem tatePeriod_mem (h : ∃ q, W.IsTatePeriod q) :
    W.tatePeriod ≠ 0 ∧ ‖W.tatePeriod‖ < 1 := by
  rw [tatePeriod, dif_pos h]; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩

/-- The Tate curve's `c₄(q) = 1 + 240q + ⋯` has constant term `1` (the numerator `c₄(q)³` of
`j(q) = c₄(q)³/Δ(q)` is a unit on the disc).
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem coeff_zero_tateCurve_c₄ : PowerSeries.coeff 0 tateCurve.c₄ = 1 := by
  simp [tateCurve, c₄, b₂, b₄, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The Tate curve's `Δ(q) = q - 24q² + ⋯` has constant term `0` (the pole of `j(q)` at `0`).
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem coeff_zero_tateCurve_Δ : PowerSeries.coeff 0 tateCurve.Δ = 0 := by
  simp [tateCurve, Δ, b₂, b₄, b₆, b₈, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The Tate curve's `Δ(q) = q - 24q² + ⋯` has `q`-coefficient `1`, so `j(q) = 1/q + ⋯`.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem coeff_one_tateCurve_Δ : PowerSeries.coeff 1 tateCurve.Δ = 1 := by
  obtain ⟨A, hA⟩ : PowerSeries.X ∣ tateCurve.a₄ := PowerSeries.X_dvd_iff.mpr (by
    simp [tateCurve, ← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  obtain ⟨B, hB⟩ : PowerSeries.X ∣ tateCurve.a₆ := PowerSeries.X_dvd_iff.mpr (by
    simp [tateCurve, ← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have hB1 : PowerSeries.coeff 0 B = -1 := by
    have := congrArg (PowerSeries.coeff 1) hB
    rw [PowerSeries.coeff_succ_X_mul] at this
    rw [← this]
    simp [tateCurve]
  have e : tateCurve.Δ = PowerSeries.X * (-B + PowerSeries.X *
      (A ^ 2 - 64 * PowerSeries.X * A ^ 3 - 432 * B ^ 2 + 72 * A * B)) := by
    have h1 : tateCurve.a₁ = 1 := rfl
    have h2 : tateCurve.a₂ = 0 := rfl
    have h3 : tateCurve.a₃ = 0 := rfl
    simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3, hA, hB]
    ring
  rw [e, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_zero_X_mul, map_neg, hB1]
  simp

/-- Being a Tate period depends only on the isomorphism class (through `j`).
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem isTatePeriod_variableChange (C : VariableChange ℚ_[p]) (q : ℚ_[p]) :
    (C • W).IsTatePeriod q ↔ W.IsTatePeriod q := by
  simp only [IsTatePeriod, variableChange_j]

/-- An integer power series converges at `q ∈ ℚ_p` with `‖q‖ < 1`. -/
theorem summable_coeff_mul_pow (f : PowerSeries ℤ) {q : ℚ_[p]} (hq : ‖q‖ < 1) :
    Summable fun n => ((PowerSeries.coeff n f : ℤ) : ℚ_[p]) * q ^ n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)

/-- An integer power series whose first `k` coefficients vanish has value of norm at
most `‖q‖ ^ k` at `q ∈ ℚ_p` with `‖q‖ < 1` (ultrametric bound). -/
theorem norm_tsum_coeff_mul_pow_le (f : PowerSeries ℤ) {q : ℚ_[p]} (hq : ‖q‖ < 1) (k : ℕ)
    (hf : ∀ n < k, PowerSeries.coeff n f = 0) :
    ‖∑' n, ((PowerSeries.coeff n f : ℤ) : ℚ_[p]) * q ^ n‖ ≤ ‖q‖ ^ k := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
  rcases lt_or_ge n k with hn | hn
  · simp [hf n hn]
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn)

/-- Evaluation of integer power series at `q` is additive in the series. -/
theorem tsum_coeff_sub_mul_pow (f g : PowerSeries ℤ) {q : ℚ_[p]} (hq : ‖q‖ < 1) :
    ∑' n, ((PowerSeries.coeff n (f - g) : ℤ) : ℚ_[p]) * q ^ n =
      ∑' n, ((PowerSeries.coeff n f : ℤ) : ℚ_[p]) * q ^ n -
        ∑' n, ((PowerSeries.coeff n g : ℤ) : ℚ_[p]) * q ^ n := by
  simp only [map_sub, Int.cast_sub, sub_mul]
  exact (summable_coeff_mul_pow f hq).tsum_sub (summable_coeff_mul_pow g hq)

/-- The series `1` evaluates to `1`. -/
theorem tsum_coeff_one_mul_pow (q : ℚ_[p]) :
    ∑' n, ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℚ_[p]) * q ^ n = 1 := by
  rw [tsum_eq_single 0 fun n hn => by simp [PowerSeries.coeff_one, hn]]
  simp

/-- The series `X` evaluates to `q`. -/
theorem tsum_coeff_X_mul_pow (q : ℚ_[p]) :
    ∑' n, ((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℚ_[p]) * q ^ n = q := by
  rw [tsum_eq_single 1 fun n hn => by simp [PowerSeries.coeff_X, hn]]
  simp

variable {W} in
/-- A Tate period has `‖q‖ = ‖j‖⁻¹` (`v_p(q) = -v_p(j)`): on the disc `‖c₄(q) - 1‖ ≤ ‖q‖` and
`‖Δ(q) - q‖ ≤ ‖q‖²`, so `‖c₄(q)‖ = 1` and `‖Δ(q)‖ = ‖q‖`.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem IsTatePeriod.norm_eq_inv_norm_j {q : ℚ_[p]} (h : W.IsTatePeriod q) :
    ‖q‖ = ‖W.j‖⁻¹ := by
  obtain ⟨hq0, hq1, hj⟩ := h
  have hq0' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hc : ‖(∑' n, ((PowerSeries.coeff n tateCurve.c₄ : ℤ) : ℚ_[p]) * q ^ n) - 1‖ ≤ ‖q‖ := by
    have e := tsum_coeff_sub_mul_pow tateCurve.c₄ 1 hq1
    rw [tsum_coeff_one_mul_pow] at e
    rw [← e, ← pow_one ‖q‖]
    refine norm_tsum_coeff_mul_pow_le _ hq1 1 fun n hn => ?_
    rw [Nat.lt_one_iff.mp hn, map_sub, coeff_zero_tateCurve_c₄, PowerSeries.coeff_zero_one,
      sub_self]
  have hΔ : ‖(∑' n, ((PowerSeries.coeff n tateCurve.Δ : ℤ) : ℚ_[p]) * q ^ n) - q‖ ≤ ‖q‖ ^ 2 := by
    have e := tsum_coeff_sub_mul_pow tateCurve.Δ PowerSeries.X hq1
    rw [tsum_coeff_X_mul_pow] at e
    rw [← e]
    refine norm_tsum_coeff_mul_pow_le _ hq1 2 fun n hn => ?_
    interval_cases n
    · rw [map_sub, coeff_zero_tateCurve_Δ, PowerSeries.coeff_X]; simp
    · rw [map_sub, coeff_one_tateCurve_Δ, PowerSeries.coeff_X]; simp
  have hc' : ‖∑' n, ((PowerSeries.coeff n tateCurve.c₄ : ℤ) : ℚ_[p]) * q ^ n‖ = 1 := by
    rw [← sub_add_cancel (∑' n, _) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one]; exact (hc.trans_lt hq1).ne), norm_one,
      max_eq_right (hc.trans hq1.le)]
  have hΔ' : ‖∑' n, ((PowerSeries.coeff n tateCurve.Δ : ℤ) : ℚ_[p]) * q ^ n‖ = ‖q‖ := by
    have hlt : ‖q‖ ^ 2 < ‖q‖ := pow_lt_self_of_lt_one₀ hq0' hq1 (by norm_num)
    rw [← sub_add_cancel (∑' n, _) q, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (hΔ.trans_lt hlt).ne, max_eq_right (hΔ.trans hlt.le)]
  rw [hj, norm_div, norm_pow, hc', hΔ', one_pow, one_div, inv_inv]

variable {W} in
/-- Junk branch: when `‖j‖ ≤ 1` (potentially good reduction) there is no Tate period and
`tatePeriod = 0`.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
theorem tatePeriod_eq_zero_of_norm_j_le_one (h : ‖W.j‖ ≤ 1) : W.tatePeriod = 0 := by
  rw [tatePeriod, dif_neg]
  rintro ⟨q, hq⟩
  have e := hq.norm_eq_inv_norm_j
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq.1
  have hj0 : 0 < ‖W.j‖ := by
    rcases (norm_nonneg W.j).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', inv_zero] at e; exact absurd e hq0.ne'
  have : 1 ≤ ‖W.j‖⁻¹ := one_le_inv₀ hj0 |>.mpr h
  exact absurd hq.2.1 (not_lt.mpr (e ▸ this))

end Tate

section Nonsplit

/-- `431` is prime. -/
instance fact_prime_four_three_one : Fact (Nat.Prime 431) := ⟨by norm_num⟩

/-- `y² + xy = x³ - 1` over `ℚ_431`. -/
noncomputable abbrev ex431At431 : WeierstrassCurve ℚ_[431] := ex431.baseChange ℚ_[431]

/-- `ex431At431` is the base change of its `ℤ_431`-model `y² + xy = x³ - 1`. -/
theorem ex431At431_eq : ex431At431 = (ex431Int.baseChange ℤ_[431]).baseChange ℚ_[431] := by
  simp only [ex431At431, ex431, baseChange, WeierstrassCurve.map_map]
  congr 1

/-- `ex431At431` is integral over `ℤ_431`. -/
instance isIntegral_ex431At431 : ex431At431.IsIntegral ℤ_[431] := ⟨⟨_, ex431At431_eq⟩⟩

/-- The chosen integral model of `ex431At431` is `y² + xy = x³ - 1` over `ℤ_431`. -/
theorem integralModel_ex431At431 :
    ex431At431.integralModel ℤ_[431] = ex431Int.baseChange ℤ_[431] :=
  map_injective (IsFractionRing.injective ℤ_[431] ℚ_[431])
    ((baseChange_integralModel_eq ℤ_[431] ex431At431).trans ex431At431_eq)

/-- `v(c₄) = 0` for `ex431At431`. -/
theorem val_c₄_ex431At431 :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[431]).valuation ℚ_[431] ex431At431.c₄ = 1 := by
  rw [ex431At431, baseChange, map_c₄, ex431_c₄, map_one, map_one]

/-- `v(Δ) > 0` for `ex431At431`. -/
theorem val_Δ_ex431At431 :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[431]).valuation ℚ_[431] ex431At431.Δ < 1 := by
  have e : ex431At431.Δ = algebraMap ℤ_[431] ℚ_[431] (-431) := by
    rw [ex431At431, baseChange, map_Δ, ex431_Δ]; simp; norm_cast
  have hmem : (-431 : ℤ_[431]) ∈ IsLocalRing.maximalIdeal ℤ_[431] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsUnit.neg_iff, PadicInt.isUnit_iff]
    have := PadicInt.norm_p (p := 431)
    push_cast at this
    rw [this]; norm_num
  rw [e]
  exact (valuation_lt_one_iff_mem _ _).mpr hmem

/-- `T² + T + 216` has no root mod `431` (discriminant `≡ -1`, `431 ≡ 3 mod 4`). -/
theorem sq_add_self_add_216_ne_zero (r : ZMod 431) : r ^ 2 + r + 216 ≠ 0 := by
  intro h
  have h862 : (862 : ZMod 431) = 0 := by decide
  have hsq : IsSquare (-1 : ZMod 431) :=
    ⟨2 * r + 1, by linear_combination (-4 : ZMod 431) * h + h862⟩
  exact absurd (ZMod.exists_sq_eq_neg_one_iff.mp hsq) (by norm_num)

/-- The tangent polynomial of `ex431At431` does not split over the residue field. -/
theorem not_hasSplitMultiplicativeReduction_ex431At431 :
    ¬ ex431At431.HasSplitMultiplicativeReduction ℤ_[431] := by
  intro h
  have hs := h.splitMultiplicativeReduction
  rw [integralModel_ex431At431] at hs
  have e : (C (ex431Int.baseChange ℤ_[431]).c₄ * X ^ 2 +
      C ((ex431Int.baseChange ℤ_[431]).a₁ * (ex431Int.baseChange ℤ_[431]).c₄) * X -
      C (54 * (ex431Int.baseChange ℤ_[431]).b₆ -
      3 * (ex431Int.baseChange ℤ_[431]).b₂ * (ex431Int.baseChange ℤ_[431]).b₄ +
      (ex431Int.baseChange ℤ_[431]).a₂ * (ex431Int.baseChange ℤ_[431]).c₄)).map
      (algebraMap ℤ_[431] (IsLocalRing.ResidueField ℤ_[431])) = X ^ 2 + X + C 216 := by
    simp [ex431Int, baseChange, c₄, b₂, b₄, b₆]
    rw [← C_mul, ← map_mul]; norm_num; exact map_ofNat _ 216
  rw [e] at hs
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
    rw [show (X ^ 2 + X + C 216 : (IsLocalRing.ResidueField ℤ_[431])[X]).degree = 2 by
      compute_degree!]
    decide)
  have := congrArg PadicInt.residueField ha
  simp at this
  rw [map_ofNat] at this
  exact sq_add_self_add_216_ne_zero _ this

/-- `y² + xy = x³ - 1` has non-split multiplicative reduction over `ℚ_431` (`R = ℤ_431`):
`431 ∣ Δ = -431`, `c₄ = 1` is a unit, and the tangent slopes at the node, the roots of
`T² + T + 216`, are not in `𝔽_431`.
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
theorem hasNonsplitMultiplicativeReduction_ex431At431 :
    ex431At431.HasNonsplitMultiplicativeReduction ℤ_[431] where
  toHasMultiplicativeReduction :=
    { toIsMinimal := isMinimal_of_val_c₄ val_c₄_ex431At431
      badReduction := val_Δ_ex431At431
      multiplicativeReduction := val_c₄_ex431At431 }
  nonsplit := not_hasSplitMultiplicativeReduction_ex431At431

end Nonsplit

/-- A global minimal model of the non-minimal equation `y² + 2xy = x³ - 64`: the change of
variables `u = 2` (not the identity) taking it to the globally minimal `y² + xy = x³ - 1`.
Catalogue: nt-con-global-minimal-weierstrass-model. -/
noncomputable def globalMinimalModel_ex431Scaled : ex431Scaled.GlobalMinimalModel :=
  ⟨C₂, by rw [C₂_smul_ex431Scaled]; exact isGlobalMinimal_ex431⟩

/-- `y² + xy = x³ - 1` has non-split multiplicative reduction at `431` (short name for
`hasNonsplitMultiplicativeReduction_ex431At431`).
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
theorem nonsplit_ex431At431 : ex431At431.HasNonsplitMultiplicativeReduction ℤ_[431] :=
  hasNonsplitMultiplicativeReduction_ex431At431

/-- Mathlib's `WeierstrassCurve.LFunction` is the source's Euler product
`L(E/K, s) = ∏_p L(E/K_p, s)` over the finite places `p`, the factor at `p` being
`P_p(q_p^{-s})⁻¹` with `q_p = #k_p` and `P_p` the local polynomial of the minimal model at `p`
(`1 - a_p T + q_p T²` good, `1 - T` split, `1 + T` non-split, `1` additive).
Catalogue: nt-def-l-function-of-an-elliptic-curve. -/
theorem LFunction_eq_eulerProduct_localPolynomial {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    W.LFunction = ArithmeticFunction.eulerProduct fun p : HeightOneSpectrum (𝓞 K) ↦
      ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
        (PowerSeries.invOfUnit
          ((W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K)) 1) :=
  rfl

/-- Mathlib's `WeierstrassCurve.LSeries` is the complex L-series `∑ a_n n^{-s}` of the Euler
product `LFunction`.
Catalogue: nt-def-l-function-of-an-elliptic-curve. -/
theorem LSeries_eq_LSeries_LFunction {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (s : ℂ) :
    W.LSeries s = LSeries (fun n ↦ (W.LFunction n : ℂ)) s :=
  rfl

end WeierstrassCurve
