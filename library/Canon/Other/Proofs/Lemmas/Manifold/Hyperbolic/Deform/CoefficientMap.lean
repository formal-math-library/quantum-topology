import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The surgery coefficients near infinity

For a shape `t` with `t.im ≠ 0` the coefficient of a parameter `u ≠ 0` is the real pair `(p, q)`
with `p u + q (u t) = 2 π i`, and that of `0` is `∞`. When the shapes of finitely many cusps
depend analytically, over `ℝ` or `ℂ`, on all the parameters, the coefficients map every small
enough ball of parameters homeomorphically onto an open neighbourhood of `(∞, …, ∞)`.

## Main results

* `Canon.CoefficientMap.exists_coefficientChart`
-/

noncomputable section

open Complex Filter Topology Set Metric
open scoped OnePoint ComplexConjugate NNReal

namespace Canon.CoefficientMap

/-- The real coordinates of `ζ` in the basis `1`, `t`. -/
def realCoords (t ζ : ℂ) : ℝ × ℝ := (ζ.re - ζ.im / t.im * t.re, ζ.im / t.im)

open Classical in
/-- The surgery coefficient of the parameter `u` at a cusp of shape `t`. -/
def coefficient (t u : ℂ) : OnePoint (ℝ × ℝ) :=
  if u = 0 then ∞ else (realCoords t (2 * Real.pi * I / u) : OnePoint (ℝ × ℝ))

/-- The parameter with a given coefficient at a cusp of shape `t`. -/
def reciprocal (t : ℂ) : OnePoint (ℝ × ℝ) → ℂ
  | ∞ => 0
  | (d : ℝ × ℝ) => 2 * Real.pi * I / (d.1 + d.2 * t)

/-- Multiplication of `u` by `1 / (1 - a Re u / conj u)`. -/
def shift (a u : ℂ) : ℂ := u * conj u / (conj u - a * u.re)

variable {t t₀ : ℂ}

/-- The coordinates are those in the basis `1`, `t`. -/
theorem realCoords_spec (ht : t.im ≠ 0) (ζ : ℂ) :
    ((realCoords t ζ).1 : ℂ) + (realCoords t ζ).2 * t = ζ := by
  apply Complex.ext <;> simp [realCoords]
  field_simp

/-- The coordinates in the basis `1`, `t` are unique. -/
theorem eq_realCoords (ht : t.im ≠ 0) {ζ : ℂ} {p q : ℝ} (h : (p : ℂ) + q * t = ζ) :
    (p, q) = realCoords t ζ := by
  subst h
  simp [realCoords, mul_div_assoc, div_self ht]

/-- The coefficient solves the surgery equation, and only it does. -/
theorem realCoords_eq_iff (ht : t.im ≠ 0) {u : ℂ} (hu : u ≠ 0) (p q : ℝ) :
    (p : ℂ) * u + (q : ℂ) * (u * t) = 2 * Real.pi * I ↔
      (p, q) = realCoords t (2 * Real.pi * I / u) := by
  constructor
  · intro h
    refine eq_realCoords ht ?_
    rw [eq_div_iff hu, ← h]
    ring
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    calc ((realCoords t (2 * Real.pi * I / u)).1 : ℂ) * u +
          (realCoords t (2 * Real.pi * I / u)).2 * (u * t)
        = (((realCoords t (2 * Real.pi * I / u)).1 : ℂ) +
            (realCoords t (2 * Real.pi * I / u)).2 * t) * u := by ring
      _ = 2 * Real.pi * I := by rw [realCoords_spec ht, div_mul_cancel₀ _ hu]

/-- The coefficient of `0` is `∞`. -/
theorem coefficient_zero (t : ℂ) : coefficient t 0 = ∞ := if_pos rfl

/-- The coefficient of a non-zero parameter is a pair. -/
theorem coefficient_of_ne_zero (t : ℂ) {u : ℂ} (hu : u ≠ 0) :
    coefficient t u = (realCoords t (2 * Real.pi * I / u) : OnePoint (ℝ × ℝ)) := if_neg hu

/-- The real coordinates of a non-zero number are not both zero. -/
theorem realCoords_ne_zero (ht : t.im ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) : realCoords t ζ ≠ (0, 0) :=
  fun h => hζ <| by
    have := realCoords_spec ht ζ
    rw [h] at this
    simpa using this.symm

/-- A pair other than the origin gives a non-zero number in the basis `1`, `t`. -/
theorem add_mul_ne_zero (ht : t.im ≠ 0) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    (d.1 : ℂ) + d.2 * t ≠ 0 :=
  fun h => hd <| by simpa [realCoords] using eq_realCoords ht h

/-- Every coefficient other than the origin is that of some parameter. -/
theorem exists_coefficient_eq (ht : t.im ≠ 0) {d : OnePoint (ℝ × ℝ)}
    (hd : d ≠ ((0 : ℝ), (0 : ℝ))) : ∃ w, coefficient t w = d := by
  induction d using OnePoint.rec with
  | infty => exact ⟨0, coefficient_zero t⟩
  | coe d =>
    have hz := add_mul_ne_zero ht fun h => hd (congrArg _ h)
    refine ⟨2 * Real.pi * I / (d.1 + d.2 * t), ?_⟩
    rw [coefficient_of_ne_zero t (div_ne_zero two_pi_I_ne_zero hz),
      div_div_cancel₀ two_pi_I_ne_zero, ← eq_realCoords ht rfl]

/-- The origin is the coefficient of no parameter. -/
theorem coefficient_ne_zero (ht : t.im ≠ 0) (u : ℂ) :
    coefficient t u ≠ ((0 : ℝ), (0 : ℝ)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [coefficient_zero]; exact OnePoint.infty_ne_coe _
  · rw [coefficient_of_ne_zero t hu, Ne, OnePoint.coe_eq_coe]
    exact realCoords_ne_zero ht (div_ne_zero two_pi_I_ne_zero hu)

/-- The parameter recovers from its coefficient. -/
theorem reciprocal_coefficient (ht : t.im ≠ 0) (u : ℂ) :
    reciprocal t (coefficient t u) = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [coefficient_zero]; rfl
  · rw [coefficient_of_ne_zero t hu]
    show 2 * (Real.pi : ℂ) * I / (_ + _) = u
    rw [realCoords_spec ht, div_div_cancel₀ two_pi_I_ne_zero]

/-- The parameter with a given coefficient at the shape `t₀`, for the coefficient at a shape
`t`. -/
theorem reciprocal_coefficient_eq_shift (ht : t.im ≠ 0) (u : ℂ) :
    reciprocal t₀ (coefficient t u) = shift (I * ((t₀ - t) / t.im)) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [coefficient_zero]
    simp [reciprocal, shift]
  rw [coefficient_of_ne_zero t hu]
  show 2 * (Real.pi : ℂ) * I / (_ + _) = _
  have hn : Complex.normSq u ≠ 0 := fun h => hu (normSq_eq_zero.1 h)
  have him : (2 * Real.pi * I / u).im = 2 * Real.pi * u.re / Complex.normSq u := by
    simp [div_im]
  have hc : conj u ≠ 0 := (map_ne_zero _).2 hu
  set ζ := 2 * (Real.pi : ℂ) * I / u with hζ
  have hsum : ((realCoords t ζ).1 : ℂ) + (realCoords t ζ).2 * t₀ =
      ζ + ((ζ.im / t.im : ℝ) : ℂ) * (t₀ - t) := by
    have h := realCoords_spec ht ζ
    rw [show (realCoords t ζ).2 = ζ.im / t.im from rfl] at h ⊢
    linear_combination h
  rw [hsum, him, hζ, shift]
  have hns : (Complex.normSq u : ℂ) = u * conj u := (Complex.mul_conj u).symm
  have ht' : (t.im : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  rw [hns, show 2 * (Real.pi : ℂ) * I / u +
      2 * Real.pi * u.re / (u * conj u) / t.im * (t₀ - t) =
      2 * Real.pi * I / (u * conj u) * (conj u - I * ((t₀ - t) / t.im) * u.re) by
    field_simp
    ring_nf
    rw [I_sq]
    ring]
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_div_mul_left _ _ two_pi_I_ne_zero]

/-- Reversing the coefficient is an open embedding of the parameters. -/
theorem isOpenEmbedding_coefficient (ht : t.im ≠ 0) :
    IsOpenEmbedding (coefficient t) := by
  let f : OnePoint ℂ → OnePoint (ℝ × ℝ)
    | ∞ => ((0 : ℝ), (0 : ℝ))
    | (u : ℂ) => coefficient t u
  have hlim : Continuous (realCoords t) := by unfold realCoords; fun_prop
  have hcob : Tendsto (realCoords t) (cocompact ℂ) (cocompact (ℝ × ℝ)) := by
    let e : ℝ × ℝ ≃ₜ ℂ :=
      { toFun := fun d => d.1 + d.2 * t
        invFun := realCoords t
        left_inv := fun d => (eq_realCoords ht rfl).symm
        right_inv := realCoords_spec ht
        continuous_toFun := by fun_prop
        continuous_invFun := hlim }
    exact e.symm.isClosedEmbedding.tendsto_cocompact
  have hat : ∀ u : ℂ, ContinuousAt (coefficient t) u := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · rw [ContinuousAt, coefficient_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, tendsto_pure_nhds _ _ |>.trans (by rw [coefficient_zero])⟩
      have h1 : Tendsto (fun u : ℂ => 2 * (Real.pi : ℂ) * I / u) (𝓝[≠] 0) (cocompact ℂ) := by
        rw [← cobounded_eq_cocompact]
        refine tendsto_norm_atTop_iff_cobounded.1 ?_
        simp only [norm_div]
        exact Tendsto.const_mul_atTop (norm_pos_iff.2 two_pi_I_ne_zero)
          (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
      refine ((OnePoint.tendsto_coe_infty.mono_left (le_of_eq ?_)).comp (hcob.comp h1)).congr'
        (eventually_nhdsWithin_of_forall fun u hu => (coefficient_of_ne_zero t hu).symm)
      rw [coclosedCompact_eq_cocompact]
    · refine ContinuousAt.congr ?_ ((eventually_ne_nhds hu).mono fun v hv =>
        (coefficient_of_ne_zero t hv).symm)
      exact OnePoint.continuous_coe.continuousAt.comp (hlim.continuousAt.comp
        (continuousAt_const.div continuousAt_id hu))
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    induction x using OnePoint.rec with
    | coe u => exact OnePoint.continuousAt_coe.2 (hat u)
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
      have h0 : Tendsto (fun u : ℂ => realCoords t (2 * Real.pi * I / u)) (cocompact ℂ)
          (𝓝 (0, 0)) := by
        have h1 : Tendsto (fun u : ℂ => 2 * (Real.pi : ℂ) * I / u) (cocompact ℂ) (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded (α := ℂ)).const_mul
            (2 * (Real.pi : ℂ) * I) |>.mono_left (cobounded_eq_cocompact (α := ℂ)).ge
        have := (hlim.tendsto 0).comp h1
        rw [show realCoords t 0 = (0, 0) by simp [realCoords]] at this
        exact this
      refine ((OnePoint.continuous_coe.tendsto _).comp h0).congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with u hu
      exact (coefficient_of_ne_zero t hu).symm
  have hinj : Function.Injective f := by
    intro x y h
    induction x using OnePoint.rec with
    | coe u => induction y using OnePoint.rec with
      | coe v =>
        have := congrArg (reciprocal t) h
        exact congrArg _ ((reciprocal_coefficient ht u).symm.trans
          (this.trans (reciprocal_coefficient ht v)))
      | infty => exact absurd h (coefficient_ne_zero ht u)
    | infty => induction y using OnePoint.rec with
      | coe v => exact absurd h.symm (coefficient_ne_zero ht v)
      | infty => rfl
  have hsurj : Function.Surjective f := by
    intro y
    rcases eq_or_ne y ((0 : ℝ), (0 : ℝ)) with rfl | hy
    · exact ⟨∞, rfl⟩
    · obtain ⟨w, hw⟩ := exists_coefficient_eq ht hy
      exact ⟨(w : ℂ), hw⟩
  exact (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).isOpenEmbedding.comp
    OnePoint.isOpenEmbedding_coe

/-- Bound for the denominator of the shift. -/
theorem norm_le_two_mul_norm_denominator {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (u : ℂ) :
    ‖u‖ ≤ 2 * ‖conj u - a * u.re‖ := by
  have h := norm_sub_norm_le (conj u) (a * u.re)
  rw [Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  nlinarith [Complex.abs_re_le_norm u, norm_nonneg a, abs_nonneg u.re]

/-- The shift differs from the identity by a small Lipschitz map. -/
theorem norm_shift_sub_shift_le {a b : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) (u v : ℂ) :
    ‖shift a u - u - (shift b v - v)‖ ≤ 10 * ‖a‖ * ‖u - v‖ + 4 * ‖a - b‖ * ‖v‖ := by
  let G : ℂ → ℂ → ℂ := fun a u => u * u.re / (conj u - a * u.re)
  have hG : ∀ a u : ℂ, ‖a‖ ≤ 1 / 2 → shift a u - u = a * G a u := by
    intro a u ha
    rcases eq_or_ne u 0 with rfl | hu
    · simp [shift, G]
    have hD : conj u - a * u.re ≠ 0 := fun h => by
      have := norm_le_two_mul_norm_denominator ha u
      rw [h, norm_zero, mul_zero] at this
      exact hu (norm_le_zero_iff.1 this)
    simp only [shift, G]
    field_simp
    ring
  have hGle : ∀ a u : ℂ, ‖a‖ ≤ 1 / 2 → ‖G a u‖ ≤ 2 * ‖u‖ := by
    intro a u ha
    rcases eq_or_ne u 0 with rfl | hu
    · simp [G]
    simp only [G, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hd := norm_le_two_mul_norm_denominator ha u
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Complex.abs_re_le_norm u, mul_le_mul_of_nonneg_left hd hu'.le]
  have first : ‖G a u - G a v‖ ≤ 10 * ‖u - v‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · have := hGle a v ha
      simp [G] at this ⊢
      linarith [norm_nonneg v]
    rcases eq_or_ne v 0 with rfl | hv
    · have := hGle a u ha
      simp [G] at this ⊢
      linarith [norm_nonneg u]
    set D := conj u - a * u.re with hD
    set D' := conj v - a * v.re with hD'
    have du := norm_le_two_mul_norm_denominator ha u
    have dv := norm_le_two_mul_norm_denominator ha v
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hDp : 0 < ‖D‖ := by linarith
    have hDp' : 0 < ‖D'‖ := by linarith
    have hD0 : D ≠ 0 := norm_pos_iff.1 hDp
    have hD0' : D' ≠ 0 := norm_pos_iff.1 hDp'
    have e : G a u - G a v = (u.re : ℂ) / D * (u - v) +
        v / D' * (((u.re : ℂ) * (conj v - conj u) + conj u * (u.re - v.re)) / D) := by
      simp only [G, ← hD, ← hD']
      field_simp
      rw [hD, hD']
      ring
    have q1 : ‖(u.re : ℂ) / D‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hDp]
      linarith [Complex.abs_re_le_norm u]
    have q2 : ‖v / D'‖ ≤ 2 := by rw [norm_div, div_le_iff₀ hDp']; linarith
    have q3 : ‖((u.re : ℂ) * (conj v - conj u) + conj u * (u.re - v.re)) / D‖ ≤ 4 * ‖u - v‖ := by
      rw [norm_div, div_le_iff₀ hDp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ← map_sub, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev v u]
      have h1 := Complex.abs_re_le_norm u
      have h2 : |u.re - v.re| ≤ ‖u - v‖ := by simpa using Complex.abs_re_le_norm (u - v)
      nlinarith [norm_nonneg (u - v)]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul q2 q3 (norm_nonneg _) zero_le_two,
      mul_le_mul_of_nonneg_right q1 (norm_nonneg (u - v))]
  have second : ‖a * G a v - b * G b v‖ ≤ 4 * ‖a - b‖ * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [G]
    set D := conj v - a * v.re with hD
    set D' := conj v - b * v.re with hD'
    have dv := norm_le_two_mul_norm_denominator ha v
    have dv' := norm_le_two_mul_norm_denominator hb v
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hDp : 0 < ‖D‖ := by linarith
    have hDp' : 0 < ‖D'‖ := by linarith
    have hD0 : D ≠ 0 := norm_pos_iff.1 hDp
    have hD0' : D' ≠ 0 := norm_pos_iff.1 hDp'
    have e : a * G a v - b * G b v = (a - b) * ((v.re : ℂ) / D) * (conj v / D') * v := by
      simp only [G, ← hD, ← hD']
      field_simp
      rw [hD, hD']
      ring
    rw [e, norm_mul, norm_mul, norm_mul]
    have q1 : ‖(v.re : ℂ) / D‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hDp]
      linarith [Complex.abs_re_le_norm v]
    have q2 : ‖conj v / D'‖ ≤ 2 := by
      rw [norm_div, Complex.norm_conj, div_le_iff₀ hDp']; linarith
    nlinarith [mul_le_mul q1 q2 (norm_nonneg _) zero_le_two,
      mul_nonneg (norm_nonneg (a - b)) hv'.le]
  rw [hG a u ha, hG b v hb,
    show a * G a u - b * G b v = a * (G a u - G a v) + (a * G a v - b * G b v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left first (norm_nonneg a)]

variable {ι : Type*} [Fintype ι] {τ : ι → (ι → ℂ) → ℂ}

/-- The coordinates of the coefficients depend real-analytically on the parameters where these are
not zero. -/
theorem analyticAt_realCoords {u : ι → ℂ} (i : ι) (hτ : AnalyticAt ℝ (τ i) u)
    (ht : (τ i u).im ≠ 0) (hu : u i ≠ 0) :
    AnalyticAt ℝ (fun u => realCoords (τ i u) (2 * Real.pi * I / u i)) u := by
  have hζ : AnalyticAt ℝ (fun u : ι → ℂ => 2 * (Real.pi : ℂ) * I / u i) u :=
    analyticAt_const.fun_div
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).analyticAt u) hu
  have re : ∀ {f : (ι → ℂ) → ℂ}, AnalyticAt ℝ f u → AnalyticAt ℝ (fun u => (f u).re) u :=
    fun hf => (reCLM.analyticAt _).comp hf
  have im : ∀ {f : (ι → ℂ) → ℂ}, AnalyticAt ℝ f u → AnalyticAt ℝ (fun u => (f u).im) u :=
    fun hf => (imCLM.analyticAt _).comp hf
  exact ((re hζ).fun_sub (((im hζ).fun_div (im hτ) ht).fun_mul (re hτ))).prod
    ((im hζ).fun_div (im hτ) ht)

/-- On every small enough ball the coefficients form a chart at `(∞, …, ∞)`, with an inverse that
is continuous and, on the finite coefficients, real analytic. -/
theorem exists_coefficientChart {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (hτ : ∀ i, AnalyticAt 𝕜 (τ i) 0)
    (him : ∀ i, (τ i 0).im ≠ 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i, AnalyticAt 𝕜 (τ i) u ∧ (τ i u).im ≠ 0) ∧
      IsOpenEmbedding (fun u : ball (0 : ι → ℂ) ε => fun i => coefficient (τ i u) (u.1 i)) ∧
      ∃ g : (ι → OnePoint (ℝ × ℝ)) → ι → ℂ,
        (∀ u ∈ ball (0 : ι → ℂ) ε, g (fun i => coefficient (τ i u) (u i)) = u) ∧
        ContinuousOn g ((fun u i => coefficient (τ i u) (u i)) '' ball (0 : ι → ℂ) ε) ∧
        AnalyticOnNhd ℝ (fun d : ι → ℝ × ℝ => g fun i => (d i : OnePoint (ℝ × ℝ)))
          {d | (fun i => (d i : OnePoint (ℝ × ℝ))) ∈
            (fun u i => coefficient (τ i u) (u i)) '' ball (0 : ι → ℂ) ε} := by
  let a : ι → (ι → ℂ) → ℂ := fun i u => I * ((τ i 0 - τ i u) / (τ i u).im)
  have haA : ∀ i, AnalyticAt ℝ (a i) 0 := fun i =>
    analyticAt_const.fun_mul ((analyticAt_const.fun_sub (hτ i).restrictScalars).fun_div
      ((ofRealCLM.analyticAt _).comp ((imCLM.analyticAt _).comp (hτ i).restrictScalars))
      (by simpa using him i))
  choose K s hs hK using fun i => ((haA i).contDiffAt (n := 1)).exists_lipschitzOnWith
  set k : ℝ≥0 := ∑ i, K i with hk
  have hgood : ∀ᶠ u in 𝓝 (0 : ι → ℂ),
      ∀ i, AnalyticAt 𝕜 (τ i) u ∧ (τ i u).im ≠ 0 ∧ u ∈ s i := by
    refine eventually_all.2 fun i => ((hτ i).eventually_analyticAt).and (Eventually.and ?_ (hs i))
    exact (continuous_im.continuousAt.comp (hτ i).continuousAt).eventually_ne (him i)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  refine ⟨min r (1 / (28 * (k + 1))), lt_min hr (by positivity), fun ε hε hε' => ?_⟩
  have hεr : ε ≤ r := hε'.trans (min_le_left _ _)
  have hεk : 28 * (k + 1 : ℝ) * ε ≤ 1 := by
    have := hε'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hB : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i, AnalyticAt 𝕜 (τ i) u ∧ (τ i u).im ≠ 0 ∧ u ∈ s i :=
    fun u hu => hball u (ball_subset_ball hεr hu)
  have ha : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i, ‖a i u‖ ≤ (k : ℝ) * ε := by
    intro u hu i
    have h := (hK i).dist_le_mul u (hB u hu i).2.2 0 (hB 0 (mem_ball_self hε) i).2.2
    rw [show a i 0 = 0 by simp [a], dist_zero_right] at h
    refine h.trans (mul_le_mul ?_ (mem_ball.1 hu).le dist_nonneg k.2)
    exact_mod_cast Finset.single_le_sum (f := K) (fun j _ => zero_le) (Finset.mem_univ i)
  set Φ : (ι → ℂ) → ι → ℂ := fun u i => shift (a i u) (u i) with hΦ
  have happ : ApproximatesLinearOn Φ
      ((ContinuousLinearEquiv.refl ℝ (ι → ℂ)) : (ι → ℂ) →L[ℝ] ι → ℂ) (ball 0 ε) (1 / 2) := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hkε : (k : ℝ) * ε ≤ 1 / 2 := by nlinarith [k.2]
    have h := norm_shift_sub_shift_le ((ha x hx i).trans hkε) ((ha y hy i).trans hkε) (x i) (y i)
    have hd : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    have hab : ‖a i x - a i y‖ ≤ (k : ℝ) * ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      refine ((hK i).dist_le_mul x (hB x hx i).2.2 y (hB y hy i).2.2).trans
        (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact_mod_cast Finset.single_le_sum (f := K) (fun j _ => zero_le) (Finset.mem_univ i)
    have hyi : ‖y i‖ ≤ ε := (norm_le_pi_norm y i).trans (mem_ball_zero_iff.1 hy).le
    have e : (Φ x - Φ y - ((ContinuousLinearEquiv.refl ℝ (ι → ℂ)) : (ι → ℂ) →L[ℝ] ι → ℂ) (x - y)) i
        = shift (a i x) (x i) - x i - (shift (a i y) (y i) - y i) := by
      simp [Φ]; ring
    rw [e]
    refine h.trans ?_
    push_cast
    nlinarith [mul_le_mul (ha x hx i) hd (norm_nonneg _) (by positivity),
      mul_le_mul hab hyi (norm_nonneg _) (mul_nonneg k.2 (norm_nonneg (x - y))),
      mul_le_mul_of_nonneg_right hεk (norm_nonneg (x - y)),
      mul_nonneg hε.le (norm_nonneg (x - y))]
  have hc : Subsingleton (ι → ℂ) ∨ (1 / 2 : ℝ≥0) < ‖(((ContinuousLinearEquiv.refl ℝ
      (ι → ℂ))).symm : (ι → ℂ) →L[ℝ] ι → ℂ)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (ι → ℂ) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      simp [show ‖(ContinuousLinearMap.id ℝ (ι → ℂ))‖₊ = 1 from
        NNReal.eq ContinuousLinearMap.norm_id]
      norm_num
  set e := happ.toOpenPartialHomeomorph Φ (ball 0 ε) hc isOpen_ball with he
  have hcoe : ∀ u ∈ ball (0 : ι → ℂ) ε,
      (fun i => coefficient (τ i u) (u i)) = fun i => coefficient (τ i 0) (Φ u i) := by
    intro u hu
    funext i
    rw [hΦ]
    simp only [a]
    rw [← reciprocal_coefficient_eq_shift (hB u hu i).2.1]
    obtain ⟨w, hw⟩ :=
      exists_coefficient_eq (him i) (coefficient_ne_zero (hB u hu i).2.1 (u i))
    rw [← hw, reciprocal_coefficient (him i)]
  have hpi : IsOpenEmbedding fun w : ι → ℂ => fun i => coefficient (τ i 0) (w i) :=
    ⟨IsEmbedding.piMap fun i => (isOpenEmbedding_coefficient (him i)).isEmbedding,
      (IsOpenMap.piMap (fun i => (isOpenEmbedding_coefficient (him i)).isOpenMap)
        (by simp [Filter.cofinite_eq_bot])).isOpen_range⟩
  have hinv : ∀ u ∈ ball (0 : ι → ℂ) ε,
      e.symm (fun i => reciprocal (τ i 0) (coefficient (τ i u) (u i))) = u := by
    intro u hu
    have h := congrFun (hcoe u hu)
    rw [show (fun i => reciprocal (τ i 0) (coefficient (τ i u) (u i))) = e u from funext fun i => by
      rw [h, reciprocal_coefficient (him i)]; rfl]
    exact e.left_inv hu
  refine ⟨fun u hu i => ⟨(hB u hu i).1, (hB u hu i).2.1⟩, ?_,
    fun d => e.symm fun i => reciprocal (τ i 0) (d i), hinv, ?_, ?_⟩
  · have : IsOpenEmbedding fun u : ball (0 : ι → ℂ) ε => fun i => coefficient (τ i 0) (Φ u i) :=
      hpi.comp e.isOpenEmbedding_restrict
    convert this using 1
    exact funext fun u => hcoe u.1 u.2
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hm : (fun i => reciprocal (τ i 0) (coefficient (τ i u) (u i))) ∈ e.target := by
      rw [show (fun i => reciprocal (τ i 0) (coefficient (τ i u) (u i))) = e u from
        funext fun i => by rw [congrFun (hcoe u hu) i, reciprocal_coefficient (him i)]; rfl]
      exact e.map_source hu
    refine ((e.continuousAt_symm hm).comp (continuousAt_pi.2 fun i => ?_)).continuousWithinAt
    refine ContinuousAt.comp (g := reciprocal (τ i 0))
      (f := fun p : ι → OnePoint (ℝ × ℝ) => p i) ?_ (continuous_apply i).continuousAt
    show ContinuousAt _ (coefficient (τ i u) (u i))
    rw [show coefficient (τ i u) (u i) = _ from congrFun (hcoe u hu) i]
    refine (isOpenEmbedding_coefficient (him i)).continuousAt_iff.1 ?_
    exact continuousAt_id.congr
      (Eventually.of_forall fun w => (reciprocal_coefficient (him i) w).symm)
  · rintro d ⟨u, hu, hud⟩
    have hne : ∀ i, u i ≠ 0 := fun i h => by
      have := congrFun hud i
      simp only [h, coefficient_zero] at this
      exact OnePoint.infty_ne_coe _ this
    have hz : ∀ i, ((d i).1 : ℂ) + (d i).2 * τ i 0 ≠ 0 := fun i =>
      add_mul_ne_zero (him i) fun h => by
        have := congrFun hud i
        exact coefficient_ne_zero (hB u hu i).2.1 (u i) (this.trans (congrArg _ h))
    have hpt : (fun i => reciprocal (τ i 0) (d i : OnePoint (ℝ × ℝ))) = e u := funext fun i => by
      have := congrFun hud i
      simp only at this
      rw [show coefficient (τ i u) (u i) = _ from congrFun (hcoe u hu) i] at this
      rw [← this, reciprocal_coefficient (him i)]
      rfl
    have hR : AnalyticAt ℝ
        (fun d : ι → ℝ × ℝ => fun i => reciprocal (τ i 0) (d i : OnePoint (ℝ × ℝ))) d := by
      refine AnalyticAt.pi fun i => ?_
      show AnalyticAt ℝ (fun d : ι → ℝ × ℝ =>
        2 * (Real.pi : ℂ) * I / (((d i).1 : ℂ) + (d i).2 * τ i 0)) d
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ × ℝ) i).analyticAt d
      exact analyticAt_const.fun_div (((ofRealCLM.analyticAt _).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hp)).fun_add
          (((ofRealCLM.analyticAt _).comp
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hp)).fun_mul analyticAt_const))
        (hz i)
    have hΦa : AnalyticAt ℝ Φ u := by
      refine AnalyticAt.pi fun i => ?_
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).analyticAt u
      have hτ' : AnalyticAt ℝ (τ i) u := (hB u hu i).1.restrictScalars
      have hai : AnalyticAt ℝ (a i) u := analyticAt_const.fun_mul
        ((analyticAt_const.fun_sub hτ').fun_div ((ofRealCLM.analyticAt _).comp
          ((imCLM.analyticAt _).comp hτ')) (by simpa using (hB u hu i).2.1))
      have hcj := (conjCLE.toContinuousLinearMap.analyticAt _).comp hp
      refine (hp.fun_mul hcj).fun_div (hcj.fun_sub (hai.fun_mul ((ofRealCLM.analyticAt _).comp
        ((reCLM.analyticAt _).comp hp)))) ?_
      intro h0
      have hk : ‖a i u‖ ≤ 1 / 2 := (ha u hu i).trans (by nlinarith [k.2])
      have := norm_le_two_mul_norm_denominator hk (u i)
      rw [show conj (u i) - a i u * ((u i).re : ℂ) = 0 from h0, norm_zero, mul_zero] at this
      exact hne i (norm_le_zero_iff.1 this)
    obtain ⟨p, hp⟩ := hΦa
    have hL : ‖fderiv ℝ Φ u - ContinuousLinearMap.id ℝ (ι → ℂ)‖ < 1 := by
      have hd : HasFDerivAt (fun x => Φ x - x)
          (fderiv ℝ Φ u - ContinuousLinearMap.id ℝ (ι → ℂ)) u :=
        hp.differentiableAt.hasFDerivAt.fun_sub (hasFDerivAt_id u)
      have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (fun x => Φ x - x) (ball 0 ε) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          rw [dist_eq_norm, dist_eq_norm]
          refine (le_of_eq ?_).trans (happ x hx y hy)
          simp; abel_nf
      refine (hd.le_of_lipschitzOn (isOpen_ball.mem_nhds hu) hlip).trans_lt ?_
      norm_num
    let U := Units.oneSub (ContinuousLinearMap.id ℝ (ι → ℂ) - fderiv ℝ Φ u) (by
      rwa [norm_sub_rev])
    let i₀ := ContinuousLinearEquiv.unitsEquiv ℝ (ι → ℂ) U
    have hi₀ : (i₀ : (ι → ℂ) →L[ℝ] ι → ℂ) = fderiv ℝ Φ u := by
      ext x : 1
      simp [i₀, U]
    have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ (ι → ℂ) (ι → ℂ)).symm i₀ := by
      rw [hi₀, hp.hasFDerivAt.fderiv, LinearIsometryEquiv.symm_apply_apply]
    have hs := (e.hasFPowerSeriesAt_symm hu hp hp1).analyticAt
    rw [← hpt] at hs
    exact hs.comp hR

end Canon.CoefficientMap

end
