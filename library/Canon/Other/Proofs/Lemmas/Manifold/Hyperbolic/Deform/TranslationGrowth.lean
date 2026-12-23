import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Frame
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Increments of potentials of finite energy in a cusp

Above a height, a potential whose weak derivative along a horizontal unit translation has finite
energy `∫ t ‖b‖²` over boxes grows by nothing along that translation: against test functions
stretched over heights of size `N` the increment counts `N` times, and the energy a bounded
number of times.

## Main results

* `Canon.EquivariantForm.eq_zero_of_translate_eq_add`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped ContDiff ENNReal

namespace Canon.EquivariantForm

/-- The product of three functions of one coordinate each. -/
def coordProd (f₀ f₁ f₂ : ℝ → ℝ) (w : Space) : ℝ := f₀ (w 0) * f₁ (w 1) * f₂ (w 2)

/-- A product of smooth functions of the coordinates is smooth. -/
theorem contDiff_coordProd {f₀ f₁ f₂ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) : ContDiff ℝ ∞ (coordProd f₀ f₁ f₂) :=
  ((h₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
    (h₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (h₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

/-- The product is supported in the product of the supports. -/
theorem tsupport_coordProd_subset {f₀ f₁ f₂ : ℝ → ℝ} :
    tsupport (coordProd f₀ f₁ f₂) ⊆
      {w | w 0 ∈ tsupport f₀ ∧ w 1 ∈ tsupport f₁ ∧ w 2 ∈ tsupport f₂} := by
  refine closure_minimal (fun w hw => ?_) (((isClosed_tsupport _).preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (((isClosed_tsupport _).preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        ((isClosed_tsupport _).preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
  simp only [Function.mem_support, coordProd, mul_ne_zero_iff] at hw
  exact ⟨subset_tsupport _ hw.1.1, subset_tsupport _ hw.1.2, subset_tsupport _ hw.2⟩

/-- A product of functions with compact support has compact support. -/
theorem hasCompactSupport_coordProd {f₀ f₁ f₂ : ℝ → ℝ} (h₀ : HasCompactSupport f₀)
    (h₁ : HasCompactSupport f₁) (h₂ : HasCompactSupport f₂) :
    HasCompactSupport (coordProd f₀ f₁ f₂) := by
  refine IsCompact.of_isClosed_subset
    (((isCompact_univ_pi (s := ![tsupport f₀, tsupport f₁, tsupport f₂]) fun i => by
      fin_cases i <;> assumption)).image (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ))
    (isClosed_tsupport _) fun w hw => ?_
  obtain ⟨a, b, c⟩ := tsupport_coordProd_subset hw
  exact ⟨w.ofLp, fun i _ => by fin_cases i <;> assumption, WithLp.toLp_ofLp _ _⟩

/-- The integral of a product is the product of the integrals. -/
theorem integral_coordProd (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ w, coordProd f₀ f₁ f₂ w = (∫ x, f₀ x) * (∫ x, f₁ x) * ∫ x, f₂ x := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (coordProd f₀ f₁ f₂)]
  have h : (fun z : Fin 3 → ℝ => coordProd f₀ f₁ f₂ (WithLp.toLp 2 z)) =
      fun z => ∏ i, (![f₀, f₁, f₂] i) (z i) := by
    funext z
    simp [coordProd, Fin.prod_univ_three]
  rw [h, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  rfl

/-- The integral of a bump over a window of length one is a bump whose derivative is the
difference of two translates. -/
theorem exists_window (f : ContDiffBump (0 : ℝ)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ x, deriv F x = f.normed volume x - f.normed volume (x - 1) := by
  set ρ := f.normed (volume : Measure ℝ)
  have hρ : Continuous ρ := f.continuous_normed
  have hd : ∀ x, HasDerivAt (fun x => ∫ u in (x - 1)..x, ρ u) (ρ x - ρ (x - 1)) x := fun x => by
    have h1 : ∀ y, HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, ρ u) (ρ y) y := fun y =>
      hρ.integral_hasStrictDerivAt 0 y |>.hasDerivAt
    have h2 := (h1 x).fun_sub ((h1 (x - 1)).comp_sub_const x 1)
    refine h2.congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact (intervalIntegral.integral_interval_sub_left (hρ.intervalIntegrable _ _)
      (hρ.intervalIntegrable _ _)).symm
  refine ⟨fun x => ∫ u in (x - 1)..x, ρ u, contDiff_infty_iff_deriv.2 ⟨fun x =>
    (hd x).differentiableAt, ?_⟩, HasCompactSupport.intro
      (isCompact_Icc (a := -f.rOut) (b := f.rOut + 1)) fun x hx => ?_, fun x => (hd x).deriv⟩
  · rw [show deriv (fun x => ∫ u in (x - 1)..x, ρ u) = fun x => ρ x - ρ (x - 1) from
      funext fun x => (hd x).deriv]
    exact f.contDiff_normed.sub (f.contDiff_normed.comp (contDiff_id.sub contDiff_const))
  · refine intervalIntegral.integral_zero_ae (.of_forall fun u hu => ?_)
    refine image_eq_zero_of_notMem_tsupport fun hmem => hx ?_
    rw [f.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    rw [uIoc_of_le (by linarith)] at hu
    exact ⟨by linarith [hu.2, hmem.1], by linarith [hu.1, hmem.2]⟩

/-- **No growth under finite energy.** -/
theorem eq_zero_of_translate_eq_add {a : ℝ} (ha : 0 < a) {k b : Space → ℂ} {d : ℂ}
    (hk : LocallyIntegrableOn k {w : Space | a < w 2})
    (hweak : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {w : Space | a < w 2} →
        ∫ w, fderiv ℝ φ w (EuclideanSpace.single 0 1) • k w = ∫ w, φ w • b w)
    (htr : ∀ᵐ w : Space, a < w 2 → k (w + EuclideanSpace.single 0 1) = k w + d)
    (hfin : ∀ R : ℝ, ∫⁻ w in {w : Space | ‖horizontal w‖ ≤ R ∧ a ≤ w 2},
      ENNReal.ofReal (w 2 * ‖b w‖ ^ 2) < ⊤) : d = 0 := by
  classical
  set e : Space := EuclideanSpace.single 0 1
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let θ : ContDiffBump (3 * a) := ⟨a / 2, a, by linarith, by linarith⟩
  set ρ := f.normed (volume : Measure ℝ)
  obtain ⟨F, hF, hFc, hF'⟩ := exists_window f
  have hρsm : ContDiff ℝ ∞ ρ := f.contDiff_normed
  have hρc : HasCompactSupport ρ := f.hasCompactSupport_normed
  have hρ1 : ∫ x, ρ x = 1 := f.integral_normed
  have hθc : HasCompactSupport (θ : ℝ → ℝ) := θ.hasCompactSupport
  -- the stretched profile
  let Θ : ℕ → ℝ → ℝ := fun n t => θ (t / (n + 1))
  have hN : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
  have hΘsm : ∀ n, ContDiff ℝ ∞ (Θ n) := fun n => θ.contDiff.comp (contDiff_id.div_const _)
  have hΘc : ∀ n, HasCompactSupport (Θ n) := fun n => by
    refine hθc.comp_homeomorph (Homeomorph.mulRight₀ ((n : ℝ) + 1)⁻¹ (inv_ne_zero (hN n).ne'))
  have hΘa : ∀ n, ∀ t ∈ tsupport (Θ n), a < t := fun n t ht => by
    have h1 : t / (n + 1) ∈ tsupport (θ : ℝ → ℝ) := by
      have := tsupport_comp_subset_preimage (θ : ℝ → ℝ)
        (f := fun t : ℝ => t / ((n : ℝ) + 1)) (by fun_prop) ht
      exact this
    rw [θ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h1
    have h2 : 2 * a ≤ t / (n + 1) := by linarith [h1.1]
    rw [le_div_iff₀ (hN n)] at h2
    nlinarith [hN n]
  -- pairing with the potential
  have hint : ∀ {g : Space → ℝ}, Continuous g → HasCompactSupport g →
      tsupport g ⊆ {w : Space | a < w 2} → Integrable fun w => g w • k w := by
    intro g hg hgc hgs
    have h1 : IntegrableOn (fun w => g w • k w) (tsupport g) :=
      (hk.integrableOn_compact_subset hgs hgc).continuousOn_smul hg.continuousOn hgc
    exact h1.integrable_of_forall_notMem_eq_zero fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  have hlhs : ∀ n, ∫ w, fderiv ℝ (coordProd F ρ (Θ n)) w e • k w =
      -(((n : ℝ) + 1) * ∫ t, θ t) • d := by
    intro n
    have hder : ∀ w, fderiv ℝ (coordProd F ρ (Θ n)) w e =
        coordProd ρ ρ (Θ n) w - coordProd ρ ρ (Θ n) (w - e) := by
      intro w
      have h1 : HasLineDerivAt ℝ (coordProd F ρ (Θ n))
          (deriv F (w 0) * ρ (w 1) * Θ n (w 2)) w e := by
        have h2 : HasDerivAt (fun t : ℝ => F (w 0 + t)) (deriv F (w 0)) 0 := by
          have := ((hF.differentiable (by simp)) (w 0 + 0)).hasDerivAt.comp_const_add (w 0) 0
          simpa using this
        refine ((h2.mul_const (ρ (w 1))).mul_const (Θ n (w 2))).congr_of_eventuallyEq
          (.of_forall fun t => ?_)
        simp [coordProd, e]
      rw [← ((contDiff_coordProd hF hρsm (hΘsm n)).differentiable (by simp) w).lineDeriv_eq_fderiv,
        h1.lineDeriv, hF']
      simp [coordProd, e, ρ]
      ring
    have hs : tsupport (coordProd ρ ρ (Θ n)) ⊆ {w : Space | a < w 2} := fun w hw =>
      hΘa n _ (tsupport_coordProd_subset hw).2.2
    have hsm := (contDiff_coordProd hρsm hρsm (hΘsm n)).continuous
    have hc := hasCompactSupport_coordProd hρc hρc (hΘc n)
    have i1 := hint hsm hc hs
    have i2 : Integrable fun w => coordProd ρ ρ (Θ n) (w - e) • k w := by
      refine hint (hsm.comp (continuous_id.sub continuous_const))
        (hc.comp_homeomorph (Homeomorph.subRight e)) fun w hw => ?_
      have h1 : w - e ∈ tsupport (coordProd ρ ρ (Θ n)) :=
        tsupport_comp_subset_preimage _ (f := fun w : Space => w - e) (by fun_prop) hw
      have h2 := hs h1
      simpa [e] using h2
    simp_rw [hder, sub_smul]
    rw [integral_sub i1 i2,
      ← integral_add_right_eq_self (fun w => coordProd ρ ρ (Θ n) (w - e) • k w) e]
    simp only [add_sub_cancel_right]
    have h3 : (fun w => coordProd ρ ρ (Θ n) w • k (w + e)) =ᵐ[volume]
        fun w => coordProd ρ ρ (Θ n) w • k w + coordProd ρ ρ (Θ n) w • d := by
      filter_upwards [htr] with w hw
      by_cases hw2 : w ∈ tsupport (coordProd ρ ρ (Θ n))
      · rw [hw (hs hw2), smul_add]
      · simp [image_eq_zero_of_notMem_tsupport hw2]
    rw [integral_congr_ae h3,
      integral_add i1 ((hsm.integrable_of_hasCompactSupport hc).smul_const d),
      sub_add_cancel_left, integral_smul_const, integral_coordProd, hρ1, one_mul, one_mul]
    have h4 : ∫ t, Θ n t = ((n : ℝ) + 1) * ∫ t, θ t := by
      show ∫ t, θ (t / ((n : ℝ) + 1)) = _
      rw [Measure.integral_comp_div (fun t => θ t), abs_of_pos (hN n), smul_eq_mul]
    rw [h4, neg_smul]
  -- the energy bounds the pairing with the derivative
  obtain ⟨R, hR⟩ : ∃ R, ∀ w : Space, w 0 ∈ tsupport F → w 1 ∈ tsupport ρ →
      ‖horizontal w‖ ≤ R := by
    obtain ⟨R₀, hR₀⟩ := hFc.isBounded.exists_norm_le
    obtain ⟨R₁, hR₁⟩ := hρc.isBounded.exists_norm_le
    refine ⟨R₀ + R₁, fun w h0 h1 => ?_⟩
    have a0 := hR₀ _ h0
    have a1 := hR₁ _ h1
    rw [Real.norm_eq_abs] at a0 a1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [horizontal] using add_le_add a0 a1
  set B : Set Space := {w | ‖horizontal w‖ ≤ R ∧ a ≤ w 2}
  have hBm : MeasurableSet B :=
    (measurableSet_le horizontal.continuous.norm.measurable measurable_const).inter
      (measurableSet_le measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)
  set C : ℝ := (∫ x, F x ^ 2) * (∫ x, ρ x ^ 2) * ∫ t, (θ t : ℝ) ^ 2 / t
  set I : ℝ≥0∞ := ∫⁻ w in B, ENNReal.ofReal (w 2 * ‖b w‖ ^ 2)
  have hrhs : ∀ n, ENNReal.ofReal ‖∫ w, coordProd F ρ (Θ n) w • b w‖ ≤ ENNReal.ofReal C + I := by
    intro n
    set q := coordProd (fun x => F x ^ 2) (fun x => ρ x ^ 2) (fun t => Θ n t ^ 2 / t)
    have hsupp : ∀ w : Space, coordProd F ρ (Θ n) w ≠ 0 → w ∈ B ∧ a < w 2 := fun w hw => by
      obtain ⟨h0, h1, h2⟩ := tsupport_coordProd_subset (subset_tsupport _ hw)
      exact ⟨⟨hR w h0 h1, (hΘa n _ h2).le⟩, hΘa n _ h2⟩
    have hq0 : ∀ w, 0 ≤ q w := fun w => by
      by_cases h2 : Θ n (w 2) = 0
      · simp [q, coordProd, h2]
      · have : a < w 2 := hΘa n _ (subset_tsupport _ h2)
        simp only [q, coordProd]
        positivity [ha.trans this]
    have hqi : Integrable q := by
      have hcont : Continuous fun t => Θ n t ^ 2 / t := by
        refine continuous_iff_continuousAt.2 fun t => ?_
        by_cases ht : t = 0
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport (Θ n)).isOpen_compl.mem_nhds
            (fun hm => by rw [ht] at hm; linarith [hΘa n _ hm])] with s hs
          simp [image_eq_zero_of_notMem_tsupport hs]
        · exact ((hΘsm n).continuous.pow 2).continuousAt.div continuousAt_id ht
      have hq : Continuous q := by
        simp only [q]
        exact (((hF.continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).pow 2).mul
          ((hρsm.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).pow 2)).mul
            (hcont.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      refine hq.integrable_of_hasCompactSupport (hasCompactSupport_coordProd ?_ ?_ ?_)
      · exact hFc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
      · exact hρc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
      · exact (hΘc n).mono fun t ht h0 => ht (by simp [h0])
    have hq : ∫ w, q w = C := by
      rw [integral_coordProd]
      congr 1
      have h5 : (fun t => Θ n t ^ 2 / t) =
          fun t => ((n : ℝ) + 1)⁻¹ * ((fun u => (θ u : ℝ) ^ 2 / u) (t / ((n : ℝ) + 1))) := by
        funext t
        have := hN n
        simp only [Θ]
        field_simp
      rw [h5, integral_const_mul, Measure.integral_comp_div (fun u => (θ u : ℝ) ^ 2 / u),
        abs_of_pos (hN n), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hN n).ne', one_mul]
    calc ENNReal.ofReal ‖∫ w, coordProd F ρ (Θ n) w • b w‖
        ≤ ∫⁻ w, ‖coordProd F ρ (Θ n) w • b w‖ₑ := by
          rw [ofReal_norm]
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ w, (ENNReal.ofReal (q w) +
            B.indicator (fun w => ENNReal.ofReal (w 2 * ‖b w‖ ^ 2)) w) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : coordProd F ρ (Θ n) w = 0
          · simp [hw]
          obtain ⟨hwB, hwa⟩ := hsupp w hw
          have hw2 : 0 < w 2 := ha.trans hwa
          rw [indicator_of_mem hwB, ← ENNReal.ofReal_add (hq0 w) (by positivity), ← ofReal_norm,
            norm_smul, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hqw : q w = coordProd F ρ (Θ n) w ^ 2 / w 2 := by
            simp only [q, coordProd]
            ring
          rw [hqw, div_add' _ _ _ hw2.ne', le_div_iff₀ hw2]
          nlinarith [sq_nonneg (|coordProd F ρ (Θ n) w| - w 2 * ‖b w‖),
            sq_abs (coordProd F ρ (Θ n) w), mul_nonneg (mul_nonneg (abs_nonneg
              (coordProd F ρ (Θ n) w)) hw2.le) (norm_nonneg (b w))]
      _ = ENNReal.ofReal C + I := by
          rw [lintegral_add_left' hqi.1.aemeasurable.ennreal_ofReal, lintegral_indicator hBm,
            ← ofReal_integral_eq_lintegral_ofReal hqi (.of_forall hq0), hq]
  by_contra hd
  have hA : 0 < ∫ t, θ t := θ.integral_pos
  have hI : I ≠ ⊤ := (hfin R).ne
  set M : ℝ := max C 0 + I.toReal
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ((∫ t, θ t) * ‖d‖))
  have hpos : 0 < (∫ t, θ t) * ‖d‖ := mul_pos hA (norm_pos_iff.2 hd)
  have h6 := hrhs n
  rw [← hweak _ (contDiff_coordProd hF hρsm (hΘsm n)) (hasCompactSupport_coordProd hFc hρc (hΘc n))
      fun w hw => hΘa n _ (tsupport_coordProd_subset hw).2.2, hlhs n, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity)] at h6
  have h7 : ENNReal.ofReal C + I ≤ ENNReal.ofReal M := by
    rw [ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  have h8 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (le_max_right _ _) ENNReal.toReal_nonneg)).1 (h6.trans h7)
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

end Canon.EquivariantForm

end
