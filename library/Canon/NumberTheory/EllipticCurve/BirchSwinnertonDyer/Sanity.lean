import Canon.NumberTheory.EllipticCurve.BirchSwinnertonDyer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Complex MeasureTheory CongruenceSubgroup IsLocalRing

namespace WeierstrassCurve

/-- Under `x = u²x' + r, y = u³y' + …` the invariant differential becomes `ω' = u ω`, so
`∫_{E(ℝ)} |ω|` scales by `|u|`: `Ω(C • W) = |u| Ω(W)`. Fails for an integrand that is not the
`b`-invariant cubic `4x³ + b₂x² + 2b₄x + b₆` (e.g. the short-Weierstrass `x³ + a₂x² + a₄x + a₆`).
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriodOfModel_variableChange (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) :
    (C • W).realPeriodOfModel = |(C.u : ℝ)| * W.realPeriodOfModel := by
  have hu : (C.u : ℝ) ≠ 0 := C.u.ne_zero
  have hu' : |(C.u : ℝ)| ≠ 0 := abs_ne_zero.mpr hu
  have hlin : ∀ (f : ℝ → ℝ) (a r : ℝ), (∫ x : ℝ, f (a * x + r)) = |a⁻¹| * ∫ y : ℝ, f y := by
    intro f a r
    have h := Measure.integral_comp_mul_left (fun y ↦ f (y + r)) a
    simp only [smul_eq_mul] at h
    rw [h, integral_add_right_eq_self f r]
  have key : ∀ x : ℝ,
      (√(4 * x ^ 3 + (C • W).b₂ * x ^ 2 + 2 * (C • W).b₄ * x + (C • W).b₆))⁻¹ =
      |(C.u : ℝ)| ^ 3 * (√(4 * ((C.u : ℝ) ^ 2 * x + C.r) ^ 3 +
        W.b₂ * ((C.u : ℝ) ^ 2 * x + C.r) ^ 2 + 2 * W.b₄ * ((C.u : ℝ) ^ 2 * x + C.r) + W.b₆))⁻¹ := by
    intro x
    have hpoly : 4 * x ^ 3 + (C • W).b₂ * x ^ 2 + 2 * (C • W).b₄ * x + (C • W).b₆ =
        ((C.u : ℝ)⁻¹ ^ 3) ^ 2 * (4 * ((C.u : ℝ) ^ 2 * x + C.r) ^ 3 +
          W.b₂ * ((C.u : ℝ) ^ 2 * x + C.r) ^ 2 + 2 * W.b₄ * ((C.u : ℝ) ^ 2 * x + C.r) + W.b₆) := by
      simp only [variableChange_b₂, variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_inv, abs_pow, abs_inv,
      inv_pow, inv_inv]
  have h2 : (∫ x : ℝ, (√(4 * ((C.u : ℝ) ^ 2 * x + C.r) ^ 3 +
        W.b₂ * ((C.u : ℝ) ^ 2 * x + C.r) ^ 2 + 2 * W.b₄ * ((C.u : ℝ) ^ 2 * x + C.r) + W.b₆))⁻¹) =
      |((C.u : ℝ) ^ 2)⁻¹| * ∫ y : ℝ, (√(4 * y ^ 3 + W.b₂ * y ^ 2 + 2 * W.b₄ * y + W.b₆))⁻¹ :=
    hlin (fun y ↦ (√(4 * y ^ 3 + W.b₂ * y ^ 2 + 2 * W.b₄ * y + W.b₆))⁻¹) _ _
  have e : |(C.u : ℝ)| ^ 3 * (|(C.u : ℝ)| ^ 2)⁻¹ = |(C.u : ℝ)| := by
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 hu')]
    ring
  by_cases hΔ : W.Δ = 0
  · have hΔ' : (C • W).Δ = 0 := by rw [variableChange_Δ, hΔ, mul_zero]
    rw [realPeriodOfModel, realPeriodOfModel, if_pos hΔ, if_pos hΔ', mul_zero]
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  rw [realPeriodOfModel, realPeriodOfModel, if_neg hΔ, if_neg hΔ']
  simp only [key, integral_const_mul]
  rw [h2, abs_inv, abs_pow, ← mul_assoc (|(C.u : ℝ)| ^ 3), e]
  ring

section GlobalMinimal

open IsDedekindDomain
open scoped NumberField

/-- In a DVR `R`, an element of the fraction field of valuation `≤ 1` lies in `R`. -/
theorem mem_range_of_valuation_le_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {y : K} (hy : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) y ≤ 1) :
    y ∈ (algebraMap R K).range := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  have : v = IsDiscreteValuationRing.maximalIdeal R := by
    ext1
    exact IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot)
  subst this
  exact hy

/-- A rational number integral at every completion `ℚ_v` is an integer. -/
theorem exists_int_of_forall_mem_adicCompletionIntegers (x : ℚ)
    (hx : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      algebraMap ℚ (v.adicCompletion ℚ) x ∈ (algebraMap (v.adicCompletionIntegers ℚ)
        (v.adicCompletion ℚ)).range) :
    ∃ n : ℤ, x = n := by
  have h := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ x fun v ↦ by
    obtain ⟨r, hr⟩ := hx v
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) ≤ 1
    rw [← hr]
    exact r.2
  obtain ⟨r, rfl⟩ := h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp r.isIntegral_coe
  exact ⟨n, hn.symm⟩

/-- If `W` is globally minimal and `C • W` is integral at every `ℚ_v`, then `u⁻¹²` is an
integer (`Δ(C • W) = u⁻¹² Δ(W)` and `v(Δ(W))` is least at every `v`). -/
theorem exists_int_u_inv_pow (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℚ) (hW : W.IsGlobalMinimal)
    (hCW : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      IsIntegral (v.adicCompletionIntegers ℚ) ((C • W).baseChange (v.adicCompletion ℚ))) :
    ∃ n : ℤ, ((C.u : ℚ)⁻¹) ^ 12 = n := by
  refine exists_int_of_forall_mem_adicCompletionIntegers _ fun v ↦ ?_
  have hmin := (hW v).val_Δ_maximal
  set Wv := W.baseChange (v.adicCompletion ℚ)
  set Cv := C.map (algebraMap ℚ (v.adicCompletion ℚ))
  have hb : (C • W).baseChange (v.adicCompletion ℚ) = Cv • Wv := by
    simp only [Wv, Cv, baseChange]; rw [map_variableChange]
  have hI : IsIntegral (v.adicCompletionIntegers ℚ) (Cv • Wv) := hb ▸ hCW v
  have : IsMinimal (v.adicCompletionIntegers ℚ) Wv := hW v
  have hle := not_lt.mp (hmin.not_gt (j := Cv) hI)
  rw [one_smul] at hle
  have hle' := Subtype.coe_le_coe.mpr hle
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul] at hle'
  have hΔv : Wv.Δ ≠ 0 := by
    simp only [Wv, baseChange, map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hne : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) Wv.Δ ≠ 0 := by
    simpa using hΔv
  have h1 := (mul_le_iff_le_one_left (zero_lt_iff.mpr hne)).mp hle'
  convert mem_range_of_valuation_le_one (v.adicCompletionIntegers ℚ) h1 using 1
  simp [Cv]

/-- Two global minimal models of a nonsingular curve over `ℚ` differ by `u = ±1`. -/
theorem abs_u_eq_one_of_isGlobalMinimal (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℚ) (hW : W.IsGlobalMinimal) (hCW : (C • W).IsGlobalMinimal) :
    |(C.u : ℚ)| = 1 := by
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  obtain ⟨n, hn⟩ := exists_int_u_inv_pow W hΔ C hW fun v ↦ by
    have := hCW v; infer_instance
  obtain ⟨m, hm⟩ := exists_int_u_inv_pow (C • W) hΔ' C⁻¹ hCW fun v ↦ by
    rw [inv_smul_smul]; have := hW v; infer_instance
  have hu : (C.u : ℚ) ≠ 0 := Units.ne_zero _
  have hnm : n * m = 1 := by
    have : ((n * m : ℤ) : ℚ) = 1 := by
      rw [Int.cast_mul, ← hn, ← hm, show (C⁻¹.u : ℚ) = (C.u : ℚ)⁻¹ from
        Units.val_inv_eq_inv_val _, inv_inv, ← mul_pow, inv_mul_cancel₀ hu, one_pow]
    exact_mod_cast this
  have h12 : |(C.u : ℚ)⁻¹| ^ 12 = 1 := by
    rw [← abs_pow, hn]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with h | h <;> simp [h]
  rw [← inv_eq_one, ← abs_inv]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).mp h12

end GlobalMinimal

open Classical in
/-- The real period of `E` over `ℚ` is an isomorphism invariant: `Ω(C • W) = Ω(W)` (the Néron
differential is intrinsic, unlike the invariant differential of a chosen model). Fails if `Ω` is
computed on the given model, or on a model that is merely integral (not minimal).
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriod_variableChange (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℚ) : (C • W).realPeriod = W.realPeriod := by
  have hΔ' : ∀ D : VariableChange ℚ, (D • W).Δ ≠ 0 := fun D ↦ by
    rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  have uniq : ∀ D₁ D₂ : VariableChange ℚ, (D₁ • W).IsGlobalMinimal →
      (D₂ • W).IsGlobalMinimal →
      ((D₁ • W).baseChange ℝ).realPeriodOfModel = ((D₂ • W).baseChange ℝ).realPeriodOfModel := by
    intro D₁ D₂ h₁ h₂
    have hE : D₁ • W = (D₁ * D₂⁻¹) • D₂ • W := by rw [smul_smul, inv_mul_cancel_right]
    have hv : |((D₁ * D₂⁻¹).u : ℚ)| = 1 :=
      abs_u_eq_one_of_isGlobalMinimal (D₂ • W) (hΔ' D₂) _ h₂ (by rw [← hE]; exact h₁)
    have hb : (D₁ • W).baseChange ℝ =
        ((D₁ * D₂⁻¹).map (algebraMap ℚ ℝ)) • (D₂ • W).baseChange ℝ := by
      rw [hE]; simp only [baseChange]; rw [map_variableChange]
    have hu : (((D₁ * D₂⁻¹).map (algebraMap ℚ ℝ)).u : ℝ) = (((D₁ * D₂⁻¹).u : ℚ) : ℝ) :=
      eq_ratCast (algebraMap ℚ ℝ) _
    rw [hb, realPeriodOfModel_variableChange, hu, ← Rat.cast_abs, hv, Rat.cast_one, one_mul]
  have hex : Nonempty (C • W).GlobalMinimalModel ↔ Nonempty W.GlobalMinimalModel :=
    ⟨fun ⟨M⟩ ↦ ⟨⟨M.toVariableChange * C, by rw [mul_smul]; exact M.isGlobalMinimal⟩⟩,
      fun ⟨M⟩ ↦ ⟨⟨M.toVariableChange * C⁻¹, by
        rw [mul_smul, inv_smul_smul]; exact M.isGlobalMinimal⟩⟩⟩
  unfold realPeriod
  by_cases h : Nonempty W.GlobalMinimalModel
  · rw [dif_pos (hex.2 h), dif_pos h]
    simp only [GlobalMinimalModel.model]
    rw [← mul_smul]
    exact uniq _ _ (by rw [mul_smul]; exact (hex.2 h).some.isGlobalMinimal)
      h.some.isGlobalMinimal
  · rw [dif_neg (mt hex.1 h), dif_neg h]

/-- The degenerate case: a singular model (`Δ = 0`) has real period `0`, whether cuspidal,
crunodal or acnodal. Fails for the unguarded integral, which converges on acnodal curves.
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriodOfModel_of_Δ_eq_zero (W : WeierstrassCurve ℝ) (h : W.Δ = 0) :
    W.realPeriodOfModel = 0 := by
  rw [realPeriodOfModel, if_pos h]

/-- The acnode `y² = x³ - x²` (`a₂ = -1`, `Δ = 0`) gets the junk value `0`. Fails for the unguarded
integral `2 ∫ (√(4x²(x - 1)))⁻¹ dx`, which is `π` here.
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriodOfModel_acnode :
    (⟨0, -1, 0, 0, 0⟩ : WeierstrassCurve ℝ).realPeriodOfModel = 0 :=
  realPeriodOfModel_of_Δ_eq_zero _ (by simp [Δ, b₂, b₄, b₆, b₈])

open Classical in
/-- A singular curve over `ℚ` has `Ω = 0` (every model is singular, so the choice of a model is
harmless). Fails for the unguarded integral (`|u| π` on an acnodal curve, for a chosen model).
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriod_of_Δ_eq_zero (W : WeierstrassCurve ℚ) (h : W.Δ = 0) : W.realPeriod = 0 := by
  unfold realPeriod
  split_ifs with hex
  · apply realPeriodOfModel_of_Δ_eq_zero
    simp only [GlobalMinimalModel.model, baseChange, map_Δ, variableChange_Δ, h, mul_zero,
      map_zero]
  · rfl

/-- The real period is not junk on a nonsingular model: for `y² = x³ + 1` (`Δ = -432`),
`Ω = 2 ∫_{-1}^∞ (4x³ + 4)^{-1/2} dx > 0` (the integrand is integrable: `(x + 1)^{-1/2}` at the root
`-1`, `x^{-3/2}` at `∞`). Fails for the constant `0`, and for any guard that sends a nonsingular
model to the junk value.
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
theorem realPeriodOfModel_pos_x_cube_add_one :
    0 < (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℝ).realPeriodOfModel := by
  have hΔ : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℝ).Δ ≠ 0 := by norm_num [Δ, b₂, b₄, b₆, b₈]
  rw [realPeriodOfModel, if_neg hΔ]
  norm_num only [b₂, b₄, b₆]
  simp only [zero_mul, add_zero]
  set f : ℝ → ℝ := fun x ↦ (√(4 * x ^ 3 + 4))⁻¹ with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmeas : AEStronglyMeasurable f := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have h1 : IntegrableOn f (Set.Iic (-1)) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    have hx : x ≤ -1 := hx
    have : 4 * x ^ 3 + 4 ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
    simp [f, Real.sqrt_eq_zero'.mpr this]
  have h2 : IntegrableOn f (Set.Ioc (-1) 1) := by
    have hg : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-(1 / 2) : ℝ)) (Set.Ioc (-1) 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)
        (a := 0) (b := 2)).comp_add_right 1
      norm_num at this
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp this
    refine hg.mono' hmeas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_))
    obtain ⟨hx1, hx2⟩ := hx
    have hpos : 0 < x + 1 := by linarith
    rw [Real.norm_of_nonneg (hf0 x), Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x]))
  have h3 : IntegrableOn f (Set.Ioi 1) := by
    have hg : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine hg.mono' hmeas.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_))
    have hx : (1 : ℝ) < x := hx
    have hpos : 0 < x := by linarith
    have e : x ^ (3 / 2 : ℝ) = √(x ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    rw [Real.norm_of_nonneg (hf0 x), Real.rpow_neg hpos.le, e]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [pow_pos hpos 3]))
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (1 : ℝ)),
      ← Set.Iic_union_Ioc_eq_Iic (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact (h1.union h2).union h3
  refine mul_pos two_pos ((integral_pos_iff_support_of_nonneg hf0 hint).mpr ?_)
  have hsub : Set.Ioi 0 ⊆ Function.support f := fun x (hx : 0 < x) ↦
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- If `f(iy)` is real on the imaginary axis (real `q`-coefficients), the winding number is real:
`2πi ∫_0^{i∞} f(z) dz = -2π ∫_0^∞ f(iy) dy`. Fails if the factor `2πi` of `φ^*ω = 2πi f dz` is
dropped (the value is then purely imaginary).
Catalogue: nt-con-winding-number. -/
theorem windingNumber_im_eq_zero (W : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : {f : CuspForm (Gamma0 N) 2 // f.IsNewform})
    (hf : ∀ y : ℝ, 0 < y → (f.1 (UpperHalfPlane.ofComplex (y * I))).im = 0) :
    (W.windingNumber f).im = 0 := by
  have hA : (∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I))).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦ Complex.conj_eq_iff_im.mpr (hf y hy))
  unfold windingNumber
  rw [integral_mul_const]
  simp [Complex.div_im, hA]

/-- The defining relation `M ∫_{E(ℝ)} ω = ∫_0^{i∞} 2πi f(z) dz`, with `∫_{E(ℝ)} ω = Ω ≠ 0`.
Fails for a different normalisation of the pullback or of the period.
Catalogue: nt-con-winding-number. -/
theorem windingNumber_mul_realPeriod (W : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : {f : CuspForm (Gamma0 N) 2 // f.IsNewform}) (hΩ : W.realPeriod ≠ 0) :
    W.windingNumber f * W.realPeriod =
      2 * Real.pi * I * ∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I)) * I := by
  unfold windingNumber
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hΩ)

/-- The degenerate case: `M = 0` when `Ω = 0`.
Catalogue: nt-con-winding-number. -/
theorem windingNumber_of_realPeriod_eq_zero (W : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : {f : CuspForm (Gamma0 N) 2 // f.IsNewform}) (h : W.realPeriod = 0) :
    W.windingNumber f = 0 := by
  simp [windingNumber, h]

/-- Orientation and sign: if `f(iy)` has positive real part on the imaginary axis and is integrable
there, and `Ω > 0`, then `re M < 0`, since `M = 2πi ∫_0^{i∞} f(z) dz / Ω = -2π ∫_0^∞ f(iy) dy / Ω`
(`M = -L(f, 1)/Ω`). Fails for the path `i∞ → 0`, for `φ^*ω = f(z) dz` (no `2πi`: `re M = 0`) and
for `φ^*ω = -2πi f(z) dz`.
Catalogue: nt-con-winding-number. -/
theorem windingNumber_re_neg (W : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : {f : CuspForm (Gamma0 N) 2 // f.IsNewform}) (hΩ : 0 < W.realPeriod)
    (hint : IntegrableOn (fun y : ℝ ↦ f.1 (UpperHalfPlane.ofComplex (y * I))) (Set.Ioi 0))
    (hre : ∀ y : ℝ, 0 < y → 0 < (f.1 (UpperHalfPlane.ofComplex (y * I))).re) :
    (W.windingNumber f).re < 0 := by
  have hA : 0 < (∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I))).re := by
    have hre' : (∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I))).re =
        ∫ y in Set.Ioi (0 : ℝ), (f.1 (UpperHalfPlane.ofComplex (y * I))).re :=
      (integral_re hint).symm
    rw [hre']
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (f := fun y : ℝ ↦ (f.1 (UpperHalfPlane.ofComplex (y * I))).re) ?_ ?_).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hre y hy).le
    · exact hint.re
    · have hs : Function.support (fun y : ℝ ↦ (f.1 (UpperHalfPlane.ofComplex (y * I))).re) ∩
          Set.Ioi 0 = Set.Ioi 0 := Set.inter_eq_right.mpr fun y hy ↦ (hre y hy).ne'
      rw [hs, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  unfold windingNumber
  rw [integral_mul_const]
  have e : 2 * (Real.pi : ℂ) * I *
      ((∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I))) * I) =
      ((-2 * Real.pi : ℝ) : ℂ) *
        ∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I)) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) *
      ∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I))) * I_sq
  rw [e, Complex.div_ofReal_re, Complex.re_ofReal_mul]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hA) hΩ

section Regulator

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)

/-- The regulator of two points is the Gram determinant `⟨P,P⟩⟨Q,Q⟩ - ⟨P,Q⟩⟨Q,P⟩` of the
Néron–Tate pairing itself; fails for the Gram matrix of `½⟨·,·⟩` or for the product of heights.
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
theorem heightRegulator_pair (P Q : W.toAffine.Point) :
    W.heightRegulator ![P, Q] =
      W.heightPairing P P * W.heightPairing Q Q - W.heightPairing P Q * W.heightPairing Q P := by
  simp [heightRegulator, Matrix.det_fin_two]

/-- The regulator of a family does not depend on its order: `R(P ∘ σ) = R(P)` (a simultaneous
permutation of rows and columns of the Gram matrix). Fails if the Gram entries carry weights that
depend on the index (e.g. `(i + 1) ⟨Pᵢ, Pⱼ⟩`).
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
theorem heightRegulator_perm {n : ℕ} (P : Fin n → W.toAffine.Point) (σ : Equiv.Perm (Fin n)) :
    W.heightRegulator (P ∘ σ) = W.heightRegulator P :=
  Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j ↦ W.heightPairing (P i) (P j))

/-- A family with a repeated point has regulator `0` (two equal rows of the Gram matrix). Fails for
the product of the heights `∏ ⟨Pᵢ, Pᵢ⟩` in place of the determinant.
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
theorem heightRegulator_repeat (P : Fin 2 → W.toAffine.Point) (h : P 0 = P 1) :
    W.heightRegulator P = 0 := by
  unfold heightRegulator
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide)
  funext k
  simp [h]

open Classical in
/-- Rank zero: if every point of `E(K)` is torsion, `R(E/K) = 1` (the empty determinant), also
when `E(K)` has nontrivial torsion. Fails if the basis is taken of `E(K)` rather than of
`E(K)/E(K)_tors` (junk `0` when there is torsion).
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
theorem regulator_eq_one_of_isTorsion (h : ∀ P : W.toAffine.Point, IsOfFinAddOrder P) :
    W.regulator = 1 := by
  have : Subsingleton (W.toAffine.Point ⧸ AddCommGroup.torsion W.toAffine.Point) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (h _)
  have hex : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ
      (W.toAffine.Point ⧸ AddCommGroup.torsion W.toAffine.Point)) := ⟨0, ⟨Module.Basis.empty _⟩⟩
  have h0 : hex.choose = 0 := by
    by_contra hn
    obtain ⟨b⟩ := hex.choose_spec
    exact b.ne_zero ⟨0, Nat.pos_of_ne_zero hn⟩ (Subsingleton.elim _ _)
  unfold regulator
  rw [dif_pos hex]
  have : IsEmpty (Fin hex.choose) := by rw [h0]; infer_instance
  exact Matrix.det_isEmpty

end Regulator

section Tamagawa

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open Classical in
/-- Good reduction: every point reduces to a nonsingular point, so `E₀(K) = E(K)` and `c = 1`.
Fails if `E₀` keeps the points reducing to the singular point, or if `c` is the order of `E₀`.
Catalogue: nt-def-tamagawa-number. -/
theorem tamagawaNumber_eq_one_of_hasGoodReduction [IsAdicComplete (maximalIdeal R) R]
    (W : WeierstrassCurve K) (hW : (W.minimal R).HasGoodReduction R) : W.tamagawaNumber R = 1 := by
  have : ((W.minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp hW
  rw [tamagawaNumber, AddSubgroup.index_eq_one, eq_top_iff]
  intro P _
  apply AddSubgroup.subset_closure
  intro x y h _ a b ha hb
  subst ha hb
  have hE := (Affine.equation_iff _ _).mp ((Affine.nonsingular_iff _ _).mp h).1
  rw [← integralModel_a₁_eq R (W.minimal R), ← integralModel_a₂_eq R (W.minimal R),
    ← integralModel_a₃_eq R (W.minimal R), ← integralModel_a₄_eq R (W.minimal R),
    ← integralModel_a₆_eq R (W.minimal R)] at hE
  simp only [← map_pow, ← map_mul, ← map_add] at hE
  have hR := IsFractionRing.injective R K hE
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simp only [reduction]
  simpa using congrArg (residue R) hR

open Classical in
/-- `E₁(K) ⊆ E₀(K)`: a point `(x, y)` of a minimal model with `v(x) < 0` (multiplicatively,
`1 < v(x)`) reduces to `O`, so it lies in `E₀(K)`, whatever the reduction type. Fails for an `E₀`
made of the integral points with nonsingular reduction only (it drops `E₁(K)`, and `c` then also
counts the points reducing to `O`).
Catalogue: nt-def-tamagawa-number. -/
theorem mem_nonsingularReduction_of_one_lt_valuation (W : WeierstrassCurve K) [IsMinimal R W]
    {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : 1 < IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) x) :
    Affine.Point.some x y h ∈ nonsingularReduction R W := by
  refine AddSubgroup.subset_closure fun x' y' h' hP a b ha _ ↦ absurd hx (not_lt.mpr ?_)
  obtain ⟨rfl, -⟩ := Affine.Point.some.inj hP
  rw [← ha, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ a

/-- At a prime `p` of good reduction of `E` over `ℚ`, `c_p = 1`.
Catalogue: nt-def-tamagawa-number. -/
theorem tamagawaNumberAt_eq_one_of_hasGoodReduction (W : WeierstrassCurve ℚ) (p : ℕ)
    [Fact p.Prime] (hW : ((W.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    W.tamagawaNumberAt p = 1 :=
  tamagawaNumber_eq_one_of_hasGoodReduction ℤ_[p] _ hW

end Tamagawa

section TateShafarevich

variable (W : WeierstrassCurve ℚ)

/-- The Galois action is a left action: `(στ)(P) = σ(τ(P))`, as `galoisRep` requires.
Catalogue: nt-def-tate-shafarevich-group-6. -/
theorem galoisAction_mul {F : Type} [Field F] [CharZero F]
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : W.galoisPoints F) :
    W.galoisAction (σ * τ) P = W.galoisAction σ (W.galoisAction τ P) := by
  unfold galoisAction
  cases P <;> rfl

/-- The defining property of `restrictionHom`: `ι ∘ σ = τ ∘ ι` for `σ = restrictionHom F τ`.
Fails for `τ ↦ σ⁻¹`, or for any `σ` not compatible with `ι`.
Catalogue: nt-def-tate-shafarevich-group-6. -/
theorem localEmbedding_comp_restrictionHom (F : Type) [Field F] [CharZero F]
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (localEmbedding F).comp (restrictionHom F τ).toAlgHom =
      (τ.toAlgHom.restrictScalars ℚ).comp (localEmbedding F) := by
  let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure F) := (localEmbedding F).toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure F) :=
    .of_algebraMap_eq fun x ↦ ((localEmbedding F).commutes x).symm
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ <;> rfl
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
    IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  ext x
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) (AlgebraicClosure ℚ) x

/-- The restriction `τ ↦ σ` is the decomposition-group map: `ι(σ x) = τ(ι x)` for `x ∈ ℚ̄`.
Fails for `τ ↦ σ⁻¹`, or for any `σ` not compatible with `ι`.
Catalogue: nt-def-tate-shafarevich-group-6. -/
theorem localEmbedding_restrictionHom_apply (F : Type) [Field F] [CharZero F]
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure ℚ) :
    localEmbedding F (restrictionHom F τ x) = τ (localEmbedding F x) :=
  DFunLike.congr_fun (localEmbedding_comp_restrictionHom F τ) x

open Classical in
/-- The coefficient map `E(ℚ̄) → E(F̄)` of the localisation is injective (it is `P ↦ ι(P)`). Fails
if the localisation is taken with the zero coefficient map.
Catalogue: nt-def-tate-shafarevich-group-6. -/
theorem localPointsHom_injective (F : Type) [Field F] [CharZero F] :
    Function.Injective (W.localPointsHom F).hom :=
  Affine.Point.map_injective (W' := W.toAffine) (f := localEmbedding F)

/-- `Ш(E/ℚ)` is exactly the kernel of localisation at the real place and at every prime:
`x ∈ Ш ↔ x ↦ 0 in H¹(ℝ, E) and in every H¹(ℚ_p, E)`. Fails if a place is omitted, if `Ш` is all of
`H¹` or `0`, or if local triviality is asked at some place only.
Catalogue: nt-def-tate-shafarevich-group-6. -/
theorem mem_tateShafarevich_iff (x : W.galoisH1 ℚ) :
    x ∈ W.tateShafarevich ↔ (W.localization ℝ).hom x = 0 ∧
      ∀ (p : ℕ) [Fact p.Prime], (W.localization ℚ_[p]).hom x = 0 := by
  simp only [tateShafarevich, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  exact ⟨fun h ↦ ⟨h.2, fun p hp ↦ h.1 ⟨p, hp.out⟩⟩, fun h ↦ ⟨fun p ↦ @h.2 p ⟨p.2⟩, h.1⟩⟩

end TateShafarevich

end WeierstrassCurve
