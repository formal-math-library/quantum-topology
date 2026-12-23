/-
Products of spinors on a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CovariantHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSum
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField

/-!
# Products of spinors on a curve

The integral over a holomorphic curve is linear and monotone on functions of both signs. So spinors
on the curve have a product, and integrals over normal discs with a radial weight are close to it.

## Main definition

* `SeibergWitten.VortexSurface.IsCurveFunction`: functions that can be integrated over the curve.

## Main results

* `SeibergWitten.VortexSurface.curveIntegral_add`, `SeibergWitten.VortexSurface.curveIntegral_le`:
  the integral is linear and monotone.
* `SeibergWitten.VortexSurface.abs_curveIntegral_inner_le`: products are bounded by lengths.
* `SeibergWitten.VortexSurface.exists_abs_integral_inner_sub_le`: **products over normal discs**.
-/

open Filter Manifold MeasureTheory SeibergWitten.LargeField Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products that are bounded by weighted sums of squares. -/
private theorem le_sqrt_mul_sqrt {a p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ t > 0, 2 * a ≤ t ^ 2 * p + (t ^ 2)⁻¹ * q) : a ≤ √p * √q := by
  rw [← Real.sqrt_mul hp]
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have h1 (t : ℝ) : 0 ≤ p * (t * t) + -(2 * a) * t + q := by
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [mul_nonneg hp (mul_self_nonneg t), mul_nonneg ha.le (neg_nonneg.2 ht)]
    · have h2 := mul_le_mul_of_nonneg_left (h (√t) (Real.sqrt_pos.2 ht)) ht.le
      rw [Real.sq_sqrt ht.le, mul_add, mul_inv_cancel_left₀ ht.ne'] at h2
      linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Multiples of smooth functions with compact support. -/
theorem IsTestField.smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : IsTestField Ω f) (c : ℝ) : IsTestField Ω fun t y => c • f t y :=
  hf.of_eq_zero ((contDiff_const_smul c).contMDiff.comp hf.1) fun t y h => by rw [h, smul_zero]

/-- Continuous functions with compact support that can be integrated over the part of the curve in
`Ω`. -/
structure IsCurveFunction (σ : ℝ → Y → ℍ[ℝ]) (Ω : Set (ℝ × Y)) (f : ℝ → Y → ℝ) : Prop where
  continuous : Continuous fun p : ℝ × Y => f p.1 p.2
  hasCompactSupport : HasCompactSupport fun p : ℝ × Y => f p.1 p.2
  closure_subset :
    closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => f p.1 p.2) ⊆ Ω

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Functions that vanish where two others do. -/
theorem IsCurveFunction.of_eq_zero {f g h : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (hg : IsCurveFunction σ Ω g) (hh : Continuous fun p : ℝ × Y => h p.1 p.2)
    (h0 : ∀ t y, f t y = 0 → g t y = 0 → h t y = 0) : IsCurveFunction σ Ω h := by
  have h1 : (Function.support fun p : ℝ × Y => h p.1 p.2) ⊆
      (Function.support fun p : ℝ × Y => f p.1 p.2) ∪
        Function.support fun p : ℝ × Y => g p.1 p.2 := fun p hp =>
    or_iff_not_imp_left.2 fun hf0 hg0 => hp (h0 _ _ (not_not.1 hf0) hg0)
  refine ⟨hh, (hf.2.union hg.2).of_isClosed_subset isClosed_closure
    ((closure_mono h1).trans closure_union.subset),
    (closure_mono (inter_subset_inter_right _ h1)).trans ?_⟩
  rw [inter_union_distrib_left, closure_union]
  exact union_subset hf.3 hg.3

/-- The product of a spinor on the curve with another one. -/
theorem IsTestField.isCurveFunction_inner (hd : IsRetraction e σ d foot R) {x w : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x))
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) :
    IsCurveFunction σ Ω fun t y => ⟪x t y, w t y⟫ := by
  have h1 : (Function.support fun p : ℝ × Y => ⟪x p.1 p.2, w p.1 p.2⟫) ⊆
      Function.support fun p : ℝ × Y => x p.1 p.2 := fun p hp h0 => hp (by
    simp only [show x p.1 p.2 = 0 from h0, inner_zero_left])
  have h2 : {p : ℝ × Y | σ p.1 p.2 = 0} ∩ (Function.support fun p : ℝ × Y =>
      ⟪x p.1 p.2, w p.1 p.2⟫) ⊆ Function.support fun p : ℝ × Y => spread σ d foot x p.1 p.2 :=
    fun p hp h0 => h1 hp.2 ((spread_of_eq_zero hd hp.1).symm.trans h0)
  exact ⟨hx.1.continuous.inner hw, hx.2.1.mono h1, (closure_mono h2).trans hX.2.2⟩

/-- The square of the length of a spinor on the curve. -/
theorem isCurveFunction_norm_sq (hd : IsRetraction e σ d foot R) {x : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) :
    IsCurveFunction σ Ω fun t y => ‖x t y‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    hx.isCurveFunction_inner hd hX hx.1.continuous

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hvl hv1 hσ hd hc

/-- The integral over the curve of a function with values of both signs. -/
theorem IsCurveFunction.tendsto_curveIntegral {f : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f) :
    (∀ r ≤ d / 3, IntegrableOn (fun p : ℝ × Y => f (foot p).1 (foot p).2)
      {p : ℝ × Y | ‖σ p.1 p.2‖ < r} (volume.prod (frameVolume e))) ∧
    Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      f (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
        (𝓝 (curveIntegral e σ foot f)) := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  have h1 : IsCurveFunction σ Ω fun t y => max (f t y) 0 :=
    hf.of_eq_zero hf (hf.1.max continuous_const) fun t y h0 _ => by rw [h0, max_self]
  have h2 : IsCurveFunction σ Ω fun t y => max (-f t y) 0 :=
    hf.of_eq_zero hf (hf.1.neg.max continuous_const) fun t y h0 _ => by
      rw [h0, neg_zero, max_self]
  have h3 (x : ℝ) : max x 0 - max (-x) 0 = x := max_zero_sub_eq_self x
  have p1 (t : ℝ) (y : Y) : 0 ≤ max (f t y) 0 := le_max_right _ _
  have p2 (t : ℝ) (y : Y) : 0 ≤ max (-f t y) 0 := le_max_right _ _
  have i1 {r : ℝ} (hr : r ≤ d / 3) := integrableOn_foot (f := fun t y => max (f t y) 0)
    hn hn1 hv hv1 hσ hd hc h1.1 h1.2 p1 h1.3 hr
  have i2 {r : ℝ} (hr : r ≤ d / 3) := integrableOn_foot (f := fun t y => max (-f t y) 0)
    hn hn1 hv hv1 hσ hd hc h2.1 h2.2 p2 h2.3 hr
  have h4 := (h (fun t y => max (f t y) 0) h1.1 h1.2 p1 h1.3).2.1.sub
    (h (fun t y => max (-f t y) 0) h2.1 h2.2 p2 h2.3).2.1
  have hd0 := hd.pos
  have h5 : Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      f (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
        (𝓝 (curveIntegral e σ foot (fun t y => max (f t y) 0) -
          curveIntegral e σ foot fun t y => max (-f t y) 0)) := by
    refine h4.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
    rw [← mul_sub, ← integral_sub (i1 hr.2.le) (i2 hr.2.le)]
    simp only [h3]
  refine ⟨fun r hr => ((i1 hr).sub (i2 hr)).congr (.of_forall fun p => ?_), ?_⟩
  · simp only [Pi.sub_apply, h3]
  rwa [show curveIntegral e σ foot f = _ from h5.limUnder_eq]

/-- The integral over the curve is linear. -/
theorem curveIntegral_add {f g h : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (hg : IsCurveFunction σ Ω g) (a b : ℝ)
    (hh : ∀ t y, σ t y = 0 → h t y = a * f t y + b * g t y) :
    curveIntegral e σ foot h = a * curveIntegral e σ foot f + b * curveIntegral e σ foot g := by
  obtain ⟨i1, h1⟩ := hf.tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨i2, h2⟩ := hg.tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  refine (((h1.const_mul a).add (h2.const_mul b)).congr' ?_).limUnder_eq
  have hd0 := hd.pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
  rw [mul_left_comm, mul_left_comm b, ← mul_add, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i1 r hr.2.le).const_mul a) ((i2 r hr.2.le).const_mul b)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
    measurable_const) fun p (hp : ‖σ p.1 p.2‖ < r) => ?_
  exact (hh _ _ (hd.eq_zero p (by linarith [hr.2]))).symm

/-- The integral over the curve is monotone. -/
theorem curveIntegral_le {f g : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (hg : IsCurveFunction σ Ω g) (h : ∀ t y, σ t y = 0 → f t y ≤ g t y) :
    curveIntegral e σ foot f ≤ curveIntegral e σ foot g := by
  obtain ⟨i1, h1⟩ := hf.tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨i2, h2⟩ := hg.tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  have hd0 := hd.pos
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (i1 r hr.2.le) (i2 r hr.2.le)
    (measurableSet_lt hσ.contMDiff.continuous.norm.measurable measurable_const)
    fun p (hp : ‖σ p.1 p.2‖ < r) => h _ _ (hd.eq_zero p (by linarith [hr.2]))) (by positivity)

/-- The length of a spinor on the curve is not negative. -/
theorem curveIntegral_norm_sq_nonneg {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
    (hX : IsTestField Ω (spread σ d foot x)) :
    0 ≤ curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2 :=
  (exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc).choose_spec.2 x hx hX |>.1

/-- Integrals over normal discs with a radial weight. -/
theorem exists_abs_integral_radial_sub_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF0 : Tendsto F atTop (𝓝 0)) {b C₁ : ℝ} (hb : 0 < b)
    (hF1 : ∀ x, 0 ≤ x → |deriv F x| ≤ C₁ * Real.exp (-(b * x))) : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ)
      (x : ℝ → Y → ℍ[ℝ]), 0 < ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) →
        |ρ ^ 2 * ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) * ‖spread σ d foot x p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e)) -
          (∫ z : ℂ, F ‖z‖) * curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2| ≤
        C / ρ * curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2 := by
  obtain ⟨K, hK, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  refine ⟨K * ∫ x in Ioi 0, |deriv F x| * x ^ 3, mul_nonneg hK (setIntegral_nonneg measurableSet_Ioi
    fun x hx => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hx) 3)), fun ρ x hρ hx hX => ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨hA, h2⟩ := h1 x hx hX
  have hXc : Continuous fun p : ℝ × Y => ‖spread σ d foot x p.1 p.2‖ ^ 2 :=
    hX.1.continuous.norm.pow 2
  have hsm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  have hX0 (p : ℝ × Y) : 0 ≤ ‖spread σ d foot x p.1 p.2‖ ^ 2 := sq_nonneg _
  have := isFiniteMeasure_withDensity_ofReal (hX.integrable_norm_sq he).2
  simp only [← measureReal_withDensity_ofReal hXc.measurable hX0
    (measurableSet_lt hsm measurable_const)] at h2
  have h3 := abs_integral_comp_sub_le hsm (fun p => norm_nonneg _) hF hF0 hb hF1 hρ h2
  rw [integral_withDensity_ofReal hXc.measurable hX0] at h3
  simp only [mul_comm (F _)]
  rwa [mul_comm (∫ z : ℂ, F ‖z‖)]

/-- **Products over normal discs** with a radial weight. -/
theorem exists_abs_integral_inner_sub_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF0 : Tendsto F atTop (𝓝 0)) {b C₁ : ℝ} (hb : 0 < b)
    (hF1 : ∀ x, 0 ≤ x → |deriv F x| ≤ C₁ * Real.exp (-(b * x))) : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ)
      (x w : ℝ → Y → ℍ[ℝ]), 0 < ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) →
        IsTestField univ w → IsTestField Ω (spread σ d foot w) →
        |ρ ^ 2 * ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
            ⟪spread σ d foot x p.1 p.2, spread σ d foot w p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          (∫ z : ℂ, F ‖z‖) * curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
        C / ρ * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_radial_sub_le hn hn1 hv hvl hv1 hσ hd hc hF hF0 hb hF1
  refine ⟨C, hC, fun ρ x w hρ hx hX hw hW => ?_⟩
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX
  have hB := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hW
  set D := ρ ^ 2 * ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
    ⟪spread σ d foot x p.1 p.2, spread σ d foot w p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
      (∫ z : ℂ, F ‖z‖) * curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫ with hD
  have h2 (t : ℝ) (ht : 0 < t) : 2 * |D| ≤
      t ^ 2 * (C / ρ * curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) +
        (t ^ 2)⁻¹ * (C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
    have hs (c : ℝ) : (spread σ d foot fun s y => t • x s y - c • w s y) =
        fun s y => t • spread σ d foot x s y - c • spread σ d foot w s y :=
      funext fun s => funext fun y => by simp only [spread, smul_sub, smul_comm _ t, smul_comm _ c]
    have hp (c : ℝ) := (hx.smul t).sub (hw.smul c)
    have hP (c : ℝ) : IsTestField Ω (spread σ d foot fun s y => t • x s y - c • w s y) := by
      rw [hs]
      exact (hX.smul t).sub (hW.smul c)
    have e1 (a b : ℍ[ℝ]) : 1 / 4 * ‖t • a - -t⁻¹ • b‖ ^ 2 + -(1 / 4) * ‖t • a - t⁻¹ • b‖ ^ 2 =
        ⟪a, b⟫ := by
      rw [neg_smul, sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, inner_smul_left,
        inner_smul_right]
      simp only [conj_trivial]
      field_simp
      ring
    have e2 (a b : ℍ[ℝ]) : 1 * ‖t • a - -t⁻¹ • b‖ ^ 2 + 1 * ‖t • a - t⁻¹ • b‖ ^ 2 =
        2 * t ^ 2 * ‖a‖ ^ 2 + 2 * (t ^ 2)⁻¹ * ‖b‖ ^ 2 := by
      rw [neg_smul, sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inv_pow]
      ring
    have g1 := isCurveFunction_norm_sq hd (hp (-t⁻¹)) (hP (-t⁻¹))
    have g2 := isCurveFunction_norm_sq hd (hp t⁻¹) (hP t⁻¹)
    have j1 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g1 g2 (1 / 4) (-(1 / 4))
      (h := fun s y => ⟪x s y, w s y⟫) fun s y _ => (e1 _ _).symm
    have j2 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g1 g2 1 1
      (h := fun s y => 2 * t ^ 2 * ‖x s y‖ ^ 2 + 2 * (t ^ 2)⁻¹ * ‖w s y‖ ^ 2)
      fun s y _ => (e2 _ _).symm
    have j3 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hx hX)
      (isCurveFunction_norm_sq hd hw hW) (2 * t ^ 2) (2 * (t ^ 2)⁻¹)
      (h := fun s y => 2 * t ^ 2 * ‖x s y‖ ^ 2 + 2 * (t ^ 2)⁻¹ * ‖w s y‖ ^ 2) fun s y _ => rfl
    have h3 := abs_le.1 (h1 ρ _ hρ (hp (-t⁻¹)) (hP (-t⁻¹)))
    have h4 := abs_le.1 (h1 ρ _ hρ (hp t⁻¹) (hP t⁻¹))
    have hF' : Continuous fun p : ℝ × Y => F (ρ * ‖σ p.1 p.2‖) :=
      hF.continuous.comp (hσ.contMDiff.continuous.norm.const_mul ρ)
    have i1 := (hP (-t⁻¹)).integrable_mul_norm_sq he hF'
    have i2 := (hP t⁻¹).integrable_mul_norm_sq he hF'
    have j4 : ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
        ⟪spread σ d foot x p.1 p.2, spread σ d foot w p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
        1 / 4 * (∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
          ‖spread σ d foot (fun s y => t • x s y - -t⁻¹ • w s y) p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e))) +
        -(1 / 4) * ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) *
          ‖spread σ d foot (fun s y => t • x s y - t⁻¹ • w s y) p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
        (i2.const_mul _)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [hs, ← e1]
      ring
    rw [hD, j1, j4]
    have j5 := congrArg (C / ρ * ·) (j2.symm.trans j3)
    rw [← le_div_iff₀' two_pos, abs_le]
    constructor <;> linarith
  have h3 := le_sqrt_mul_sqrt (by positivity) (by positivity) h2
  refine h3.trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h4 := Real.mul_self_sqrt (show 0 ≤ C / ρ by positivity)
  linear_combination (√(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
    √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) * h4

/-- **The product of two spinors on the curve** is bounded by their lengths. -/
theorem abs_curveIntegral_inner_le {x w : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
    (hX : IsTestField Ω (spread σ d foot x)) (hw : IsTestField univ w)
    (hW : IsTestField Ω (spread σ d foot w)) : |curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
      √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have g1 := hx.isCurveFunction_inner hd hX hw.1.continuous
  have g2 := isCurveFunction_norm_sq hd hx hX
  have g3 := isCurveFunction_norm_sq hd hw hW
  have key (c t : ℝ) (hc' : |c| = 1) (ht : 0 < t) :
      2 * (c * curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫) ≤
        t ^ 2 * (curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) +
          (t ^ 2)⁻¹ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
    have h1 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g1 g1 (2 * c) 0
      (h := fun s y => 2 * c * ⟪x s y, w s y⟫) fun s y _ => by ring
    have h2 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g2 g3 (t ^ 2) (t ^ 2)⁻¹
      (h := fun s y => t ^ 2 * ‖x s y‖ ^ 2 + (t ^ 2)⁻¹ * ‖w s y‖ ^ 2) fun s y _ => rfl
    have h3 := curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
      (g1.of_eq_zero g1 (h := fun s y => 2 * c * ⟪x s y, w s y⟫) (g1.1.const_mul _)
        fun s y h _ => by rw [h, mul_zero])
      (g2.of_eq_zero g3 (h := fun s y => t ^ 2 * ‖x s y‖ ^ 2 + (t ^ 2)⁻¹ * ‖w s y‖ ^ 2)
        ((g2.1.const_mul _).add (g3.1.const_mul _)) fun s y h h' => by rw [h, h']; ring)
      fun s y _ => ?_
    · linarith
    · have h4 : c * ⟪x s y, w s y⟫ ≤ ‖x s y‖ * ‖w s y‖ := (le_abs_self _).trans (by
        rw [abs_mul, hc', one_mul]
        exact abs_real_inner_le_norm _ _)
      have h5 : t ^ 2 * ‖x s y‖ ^ 2 + (t ^ 2)⁻¹ * ‖w s y‖ ^ 2 - 2 * (‖x s y‖ * ‖w s y‖) =
          (t * ‖x s y‖ - t⁻¹ * ‖w s y‖) ^ 2 := by
        rw [← inv_pow]
        linear_combination 2 * (‖x s y‖ * ‖w s y‖) * mul_inv_cancel₀ ht.ne'
      linarith [sq_nonneg (t * ‖x s y‖ - t⁻¹ * ‖w s y‖)]
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX
  have hB := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hW
  rw [abs_le']
  refine ⟨le_sqrt_mul_sqrt hA hB fun t ht => ?_, le_sqrt_mul_sqrt hA hB fun t ht => ?_⟩
  · simpa only [one_mul] using key 1 t abs_one ht
  · simpa only [neg_one_mul] using key (-1) t (by rw [abs_neg, abs_one]) ht

end SeibergWitten.VortexSurface
