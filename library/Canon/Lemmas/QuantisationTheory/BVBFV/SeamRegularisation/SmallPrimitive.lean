/-
A small primitive of a closed form with a width which tends to zero in the mean.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.MollifierKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A small primitive

Let `e` be a closed form on `U × (0, w₀)` whose insertion of the width is integrable near a
compact set down to width zero and whose slices at some widths tending to zero tend to zero in the
mean there.  The integral of the inserted form from zero to a width is then only integrable; its
average over translations proportional to the width, corrected by the homotopy of the average, is
a smooth primitive of `e` near the compact set.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.smallPrimitive`: the primitive.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffOn_smallPrimitive`
* `QuantisationTheory.BVBFV.SeamRegularisation.extDeriv_smallPrimitive`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Metric Manifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {q : ℕ}

/-- The restriction of a form to the vectors at one width. -/
def widthSlice (e : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ) (t : ℝ) (y : X) : X [⋀^Fin q]→L[ℝ] ℝ :=
  (e (y, t)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ X ℝ)

/-- The path from the width `w₁` to the width of a point. -/
def widthPath (w₁ : ℝ) (p : (X × ℝ) × ℝ) : X × ℝ :=
  (p.1.1, w₁ + (p.1.2 - w₁) * Real.smoothTransition p.2)

/-- The integral of the inserted form from the width `w₁`. -/
def widthIntegral (w₁ : ℝ) (e : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (z : X × ℝ) :
    (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  ∫ τ in (0 : ℝ)..1, timeInsertion (X × ℝ) q
    ((e (widthPath w₁ (z, τ))).compContinuousLinearMap (fderiv ℝ (widthPath w₁) (z, τ)))

/-- The integral of the inserted form from width zero to `w₁` on the set `A`. -/
def baseIntegral (A : Set X) (w₁ : ℝ) (e : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    X → X [⋀^Fin q]→L[ℝ] ℝ :=
  A.indicator fun y => ∫ t in (0 : ℝ)..w₁, timeInsertion X q (e (y, t))

/-- **The small primitive.** -/
def smallPrimitive (φ : X → ℝ) (μ : Measure X) (A : Set X) (w₁ : ℝ)
    (e : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (z : X × ℝ) : (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  mollify φ μ (widthIntegral w₁ e) z + mollify φ μ (liftForm (baseIntegral A w₁ e)) z -
    mollifyHomotopy φ μ e z

variable {U : Set X} {w₀ w₁ : ℝ} {e : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The pulled-back form on the paths to `w₁` is smooth and closed, with slices the two ends. -/
theorem widthIntegral_properties (hU : IsOpen U) (hw₁ : w₁ ∈ Ioo 0 w₀)
    (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀)) (hcl : ∀ z ∈ U ×ˢ Ioo 0 w₀, extDeriv e z = 0) :
    ContDiffOn ℝ ∞ (fun p : (X × ℝ) × ℝ =>
      (e (widthPath w₁ p)).compContinuousLinearMap (fderiv ℝ (widthPath w₁) p))
      ((U ×ˢ Ioo 0 w₀) ×ˢ univ) ∧
    ∀ (z : X × ℝ), z ∈ U ×ˢ Ioo 0 w₀ → FiniteDimensional ℝ X →
      extDeriv (widthIntegral w₁ e) z = e z - liftForm (widthSlice e w₁) z := by
  have hp : ContDiff ℝ ∞ (widthPath (X := X) w₁) :=
    contDiff_fst.fst.prodMk (contDiff_const.add ((contDiff_fst.snd.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd)))
  have hmaps : MapsTo (widthPath (X := X) w₁) ((U ×ˢ Ioo 0 w₀) ×ˢ univ) (U ×ˢ Ioo 0 w₀) :=
    fun p hp => ⟨hp.1.1, by
      have h := convex_Ioo (0 : ℝ) w₀ hw₁ hp.1.2
        (sub_nonneg.2 (Real.smoothTransition.le_one p.2)) (Real.smoothTransition.nonneg p.2)
        (sub_add_cancel 1 _)
      simp only [smul_eq_mul] at h
      convert h using 1
      simp only [widthPath]
      ring⟩
  have hsm : ContDiffOn ℝ ∞ (fun p : (X × ℝ) × ℝ =>
      (e (widthPath w₁ p)).compContinuousLinearMap (fderiv ℝ (widthPath w₁) p))
      ((U ×ˢ Ioo 0 w₀) ×ˢ univ) :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((he.comp hp.contDiffOn hmaps).prodMk (hp.fderiv_right le_rfl).contDiffOn)
  refine ⟨hsm, fun z hz _ => ContinuousAlternatingMap.ext fun v => ?_⟩
  have hO := hU.prod (isOpen_Ioo (a := (0 : ℝ)) (b := w₀))
  have hd0 : ∀ τ, extDeriv (fun p : (X × ℝ) × ℝ =>
      (e (widthPath w₁ p)).compContinuousLinearMap (fderiv ℝ (widthPath w₁) p)) (z, τ) = 0 :=
    fun τ => by
    refine (extDeriv_pullback ((he.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hmaps (x := (z, τ)) ⟨hz, trivial⟩))) hp.contDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).trans ?_
    rw [hcl _ (hmaps (x := (z, τ)) ⟨hz, trivial⟩)]
    rfl
  have h := extDeriv_integral_timeInsertion_add hO hsm hz 0 1 v
  have h0v : (0 : (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) v = 0 := rfl
  simp only [hd0, map_zero, h0v, intervalIntegral.integral_zero, add_zero] at h
  refine h.trans ?_
  have hslice : ∀ (τ : ℝ) (L : (X × ℝ) →L[ℝ] X × ℝ),
      HasFDerivAt (fun y : X × ℝ => widthPath w₁ (y, τ)) L z →
      ((e (widthPath w₁ (z, τ))).compContinuousLinearMap (fderiv ℝ (widthPath w₁) (z, τ)))
        (fun i => ((v i, 0) : (X × ℝ) × ℝ)) = e (widthPath w₁ (z, τ)) (fun i => L (v i)) := by
    intro τ L hL
    refine congrArg (e (widthPath w₁ (z, τ))) (funext fun i => ?_)
    have hg : HasFDerivAt (widthPath (X := X) w₁) (fderiv ℝ (widthPath (X := X) w₁) (z, τ))
        (z, τ) := (hp.differentiable (by simp) (z, τ)).hasFDerivAt
    have h1 : HasFDerivAt (fun y : X × ℝ => widthPath w₁ (y, τ))
        ((fderiv ℝ (widthPath w₁) (z, τ)).comp (ContinuousLinearMap.inl ℝ (X × ℝ) ℝ)) z :=
      hg.comp (f := fun y : X × ℝ => (y, τ)) z (hasFDerivAt_prodMk_left z τ)
    exact congrArg (fun L : (X × ℝ) →L[ℝ] X × ℝ => L (v i)) (h1.unique hL)
  rw [hslice 1 (ContinuousLinearMap.id ℝ _) ?_,
    hslice 0 ((ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ X ℝ)) ?_]
  · simp [widthPath, liftForm, widthSlice, Function.comp_def]
  · simp only [widthPath, Real.smoothTransition.zero, mul_zero, add_zero]
    exact (hasFDerivAt_fst (p := z)).prodMk (hasFDerivAt_const w₁ z) |>.congr_fderiv
      (ContinuousLinearMap.ext fun y => by simp)
  · simp only [widthPath, Real.smoothTransition.one, mul_one, add_sub_cancel]
    exact hasFDerivAt_id z

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- A smooth map of the line into `(0, w₀)` which is the identity near `[η, w₁]`. -/
theorem exists_widthClamp {η : ℝ} (hη : η ∈ Ioc 0 w₁) (hw₁ : w₁ ∈ Ioo 0 w₀) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, κ t ∈ Ioo 0 w₀) ∧
      ∀ t ∈ Icc η w₁, κ =ᶠ[𝓝 t] id := by
  set b := (w₁ + w₀) / 2 with hb
  set b' := (w₁ + 3 * w₀) / 4 with hb'
  have hbb : 0 < b' - b := by rw [hb, hb']; linarith [hw₁.2]
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition (4 * t / η - 2) * Real.smoothTransition ((b' - t) / (b' - b))
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  refine ⟨fun t => χ t * t + (1 - χ t) * w₁,
    (hχ.mul contDiff_id).add ((contDiff_const.sub hχ).mul contDiff_const), fun t => ?_,
    fun t ht => ?_⟩
  · by_cases h0 : χ t = 0
    · simpa [h0] using hw₁
    have h1 : 0 < 4 * t / η - 2 := not_le.1 fun h =>
      h0 (by simp only [χ, Real.smoothTransition.zero_of_nonpos h, zero_mul])
    have h2 : 0 < b' - t := not_le.1 fun h => h0 (by
      simp only [χ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hbb.le),
        mul_zero])
    have ht0 : 0 < t := by
      rw [sub_pos, lt_div_iff₀ hη.1] at h1
      linarith [hη.1]
    exact convex_Ioo (0 : ℝ) w₀ ⟨ht0, by rw [hb'] at h2; linarith [hw₁.2]⟩ hw₁
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)))
      (add_sub_cancel _ _)
  · filter_upwards [Ioo_mem_nhds (show 3 * η / 4 < t by linarith [ht.1, hη.1])
      (show t < b by rw [hb]; linarith [ht.2, hw₁.2])] with s hs
    have hs1 : χ s = 1 := by
      simp only [χ]
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
      · rw [le_div_iff₀ hbb]; linarith [hs.2]
      · rw [le_sub_iff_add_le, le_div_iff₀ hη.1]; linarith [hs.1]
    simp [hs1]

omit [MeasurableSpace X] [BorelSpace X] in
/-- **From one width to another the slices differ by the differential of the inserted integral.** -/
theorem extDeriv_widthInterval (hU : IsOpen U) (hw₁ : w₁ ∈ Ioo 0 w₀)
    (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀)) (hcl : ∀ z ∈ U ×ˢ Ioo 0 w₀, extDeriv e z = 0)
    {η : ℝ} (hη : η ∈ Ioc 0 w₁) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in η..w₁, timeInsertion X q (e (y, t))) U ∧
      ∀ y ∈ U, extDeriv (fun y => ∫ t in η..w₁, timeInsertion X q (e (y, t))) y =
        widthSlice e w₁ y - widthSlice e η y := by
  obtain ⟨κ, hκ, hκI, hκid⟩ := exists_widthClamp hη hw₁
  set k : X × ℝ → X × ℝ := fun p => (p.1, κ p.2) with hk
  have hkc : ContDiff ℝ ∞ k := contDiff_fst.prodMk (hκ.comp contDiff_snd)
  have hmaps : MapsTo k (U ×ˢ univ) (U ×ˢ Ioo 0 w₀) := fun p hp => ⟨hp.1, hκI _⟩
  set σ : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun p =>
    (e (k p)).compContinuousLinearMap (fderiv ℝ k p) with hσ
  have hσs : ContDiffOn ℝ ∞ σ (U ×ˢ univ) :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((he.comp hkc.contDiffOn hmaps).prodMk (hkc.fderiv_right le_rfl).contDiffOn)
  have heq : ∀ y, ∀ t ∈ Icc η w₁, σ (y, t) = e (y, t) := fun y t ht => by
    have h1 : k =ᶠ[𝓝 (y, t)] id := by
      filter_upwards [continuousAt_snd.eventually (hκid t ht)] with p hp
      exact Prod.ext rfl hp
    rw [hσ]
    dsimp only
    rw [h1.fderiv_eq, h1.self_of_nhds, fderiv_id]
    exact ContinuousAlternatingMap.ext fun v => rfl
  have hint : ∀ y, ∫ t in η..w₁, timeInsertion X q (e (y, t)) =
      ∫ t in η..w₁, timeInsertion X q (σ (y, t)) := fun y =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hη.2] at ht
      simp only [heq y t ht]
  have hs : ContDiffOn ℝ ∞ (fun y => ∫ t in η..w₁, timeInsertion X q (σ (y, t))) U :=
    ParametricInterval.contDiffOn_integral hU ((timeInsertion X q).contDiff.comp_contDiffOn hσs)
  simp only [hint]
  refine ⟨hs, fun y hy => ContinuousAlternatingMap.ext fun v => ?_⟩
  have hd0 : ∀ t, extDeriv σ (y, t) = 0 := fun t => by
    refine (extDeriv_pullback ((he.differentiableOn (by simp)).differentiableAt
      ((hU.prod isOpen_Ioo).mem_nhds (hmaps (x := (y, t)) ⟨hy, trivial⟩))) hkc.contDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).trans ?_
    rw [hcl _ (hmaps (x := (y, t)) ⟨hy, trivial⟩)]
    rfl
  have h := extDeriv_integral_timeInsertion_add hU hσs hy η w₁ v
  have h0v : (0 : X [⋀^Fin (q + 1)]→L[ℝ] ℝ) v = 0 := rfl
  simp only [hd0, map_zero, h0v, intervalIntegral.integral_zero, add_zero] at h
  rw [h, heq y w₁ ⟨hη.2, le_rfl⟩, heq y η ⟨le_rfl, hη.2⟩]
  rfl

variable {φ : X → ℝ} {μ : Measure X} [μ.IsAddHaarMeasure] {c : ℝ} {A U' : Set X}

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
/-- The average sees a form only on the translations in the support of the weight. -/
theorem mollify_congr {p : ℕ} {σ σ' : X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ} {z : X × ℝ}
    (h : ∀ ξ, φ ξ ≠ 0 → σ (widthTranslation ξ z) = σ' (widthTranslation ξ z)) :
    mollify φ μ σ z = mollify φ μ σ' z :=
  integral_congr_ae (Eventually.of_forall fun ξ => by
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · simp only [h ξ hξ])

/-- The average of lifted integrable forms is additive. -/
theorem mollify_liftForm_sub (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c) {p : ℕ}
    {g g' : X → X [⋀^Fin p]→L[ℝ] ℝ} (hg : Integrable g μ) (hg' : Integrable g' μ) {z : X × ℝ}
    (hz : 0 < z.2) :
    mollify φ μ (liftForm (g - g')) z =
      mollify φ μ (liftForm g) z - mollify φ μ (liftForm g') z := by
  obtain ⟨s, k, hs, hzs, -, hk, hQ, h0⟩ := exists_mollifierKernel_bounds (q := p) hφ hsupp hz
  have hc : Continuous fun x => mollifierKernel p φ (z, x) :=
    hQ.continuousOn.comp_continuous (Continuous.prodMk_right z) fun x => ⟨hzs, trivial⟩
  obtain ⟨C, hC⟩ :=
    (HasCompactSupport.intro hk (h0 z hzs)).exists_bound_of_continuous hc
  have hint : ∀ {g : X → X [⋀^Fin p]→L[ℝ] ℝ}, Integrable g μ →
      Integrable (fun x => mollifierKernel p φ (z, x) (g x)) μ := fun {g} hg =>
    (hg.norm.const_mul C).mono'
      ((ContinuousLinearMap.apply ℝ ((X × ℝ) [⋀^Fin p]→L[ℝ] ℝ)
        (E := X [⋀^Fin p]→L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hg.1 hc.aestronglyMeasurable)
      (Eventually.of_forall fun x =>
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC x)
          (norm_nonneg _)))
  rw [mollify_liftForm _ hz, mollify_liftForm _ hz, mollify_liftForm _ hz,
    ← integral_sub (hint hg) (hint hg')]
  simp only [Pi.sub_apply, map_sub]

variable (hU : IsOpen U) (hU' : IsOpen U') (hA : IsCompact A) (hAU : A ⊆ U)
  (hmaps : ∀ y ∈ U', ∀ ξ : X, ‖ξ‖ < c → ∀ w ∈ Ioo (0 : ℝ) w₀, y + w • ξ ∈ A)
  (hw₁ : w₁ ∈ Ioo 0 w₀) (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀))
  (hcl : ∀ z ∈ U ×ˢ Ioo 0 w₀, extDeriv e z = 0)
  (hf : IntegrableOn (fun z => timeInsertion X q (e z)) (A ×ˢ Ioc 0 w₁) (μ.prod volume))
  (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)

include hA hf in
/-- The base integral is integrable. -/
theorem integrable_baseIntegral (hw₁ : 0 ≤ w₁) : Integrable (baseIntegral A w₁ e) μ := by
  rw [baseIntegral, integrable_indicator_iff hA.measurableSet]
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  simp only [intervalIntegral.integral_of_le hw₁]
  exact hf.integral_prod_left

include hU hU' hAU hmaps hw₁ he hcl hf hA hφ hsupp in
/-- **The primitive is smooth.** -/
theorem contDiffOn_smallPrimitive :
    ContDiffOn ℝ ∞ (smallPrimitive φ μ A w₁ e) (U' ×ˢ Ioo 0 w₀) := by
  have hO : IsOpen (U ×ˢ Ioo (0 : ℝ) w₀) := hU.prod isOpen_Ioo
  have hm : ∀ z ∈ U' ×ˢ Ioo (0 : ℝ) w₀, ∀ ξ : X, ‖ξ‖ < c →
      widthTranslation ξ z ∈ U ×ˢ Ioo (0 : ℝ) w₀ := fun z hz ξ hξ => by
    rw [widthTranslation_apply]
    exact ⟨hAU (hmaps _ hz.1 ξ hξ _ hz.2), hz.2⟩
  have hF : ContDiffOn ℝ ∞ (widthIntegral w₁ e) (U ×ˢ Ioo 0 w₀) :=
    ParametricInterval.contDiffOn_integral hO ((timeInsertion (X × ℝ) q).contDiff.comp_contDiffOn
      (widthIntegral_properties hU hw₁ he hcl).1)
  exact ((contDiffOn_mollify hm hφ hsupp (hU'.prod isOpen_Ioo) hF).add
    ((contDiffOn_mollify_liftForm hφ hsupp (integrable_baseIntegral hA hf hw₁.1.le)).mono
      fun z hz => hz.2.1)).sub
    (contDiffOn_mollifyHomotopy hm hφ hsupp (hU'.prod isOpen_Ioo) he)

include hU hU' hAU hmaps hw₁ he hcl hf hA hφ hsupp in
/-- The average of the base integral has as differential the average of the slice. -/
theorem extDeriv_mollify_baseIntegral {η : ℕ → ℝ} (hη : ∀ j, η j ∈ Ioc 0 w₁)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hslice : Tendsto (fun j => ∫ y in A, ‖widthSlice e (η j) y‖ ∂μ) atTop (𝓝 0))
    {z : X × ℝ} (hz : z ∈ U' ×ˢ Ioo 0 w₀) :
    extDeriv (mollify φ μ (liftForm (baseIntegral A w₁ e))) z =
      mollify φ μ (liftForm (widthSlice e w₁)) z := by
  have hO : IsOpen (U ×ˢ Ioo (0 : ℝ) w₀) := hU.prod isOpen_Ioo
  have hO' : IsOpen (U' ×ˢ Ioo (0 : ℝ) w₀) := hU'.prod isOpen_Ioo
  have hm : ∀ z ∈ U' ×ˢ Ioo (0 : ℝ) w₀, ∀ ξ : X, ‖ξ‖ < c →
      widthTranslation ξ z ∈ U ×ˢ Ioo (0 : ℝ) w₀ := fun z hz ξ hξ => by
    rw [widthTranslation_apply]
    exact ⟨hAU (hmaps _ hz.1 ξ hξ _ hz.2), hz.2⟩
  have hsee : ∀ {p : ℕ} (g : X → X [⋀^Fin p]→L[ℝ] ℝ), ∀ z ∈ U' ×ˢ Ioo (0 : ℝ) w₀,
      mollify φ μ (liftForm (A.indicator g)) z = mollify φ μ (liftForm g) z := by
    intro p g z hz
    refine mollify_congr fun ξ hξ => ?_
    have h : (widthTranslation ξ z).1 ∈ A := by
      rw [widthTranslation_apply]
      exact hmaps _ hz.1 ξ (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ))) _ hz.2
    rw [liftForm, indicator_of_mem h]
    rfl
  set J : ℕ → X → X [⋀^Fin q]→L[ℝ] ℝ :=
    fun j y => ∫ t in (η j)..w₁, timeInsertion X q (e (y, t))
  have hJ := fun j => extDeriv_widthInterval hU hw₁ he hcl (hη j)
  have hJi : ∀ j, Integrable (A.indicator (J j)) μ := fun j =>
    (integrable_indicator_iff hA.measurableSet).2
      (((hJ j).1.continuousOn.mono hAU).integrableOn_compact hA)
  have hSi : ∀ t ∈ Ioo (0 : ℝ) w₀, Integrable (A.indicator (widthSlice e t)) μ := fun t ht =>
    (integrable_indicator_iff hA.measurableSet).2 (((Manifold.contDiff_alternating_compContinuousLinearMap.continuous.comp_continuousOn
      ((he.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨hy, ht⟩).prodMk continuousOn_const)).mono hAU).integrableOn_compact hA)
  have hηI : ∀ j, η j ∈ Ioo 0 w₀ := fun j => ⟨(hη j).1, (hη j).2.trans_lt hw₁.2⟩
  have hB := integrable_baseIntegral hA hf hw₁.1.le
  have hstep : ∀ j, extDeriv (mollify φ μ (liftForm (A.indicator (J j)))) z =
      mollify φ μ (liftForm (A.indicator (widthSlice e w₁))) z -
        mollify φ μ (liftForm (A.indicator (widthSlice e (η j)))) z := by
    intro j
    have heq : mollify φ μ (liftForm (A.indicator (J j))) =ᶠ[𝓝 z]
        mollify φ μ (liftForm (J j)) :=
      eventually_of_mem (hO'.mem_nhds hz) fun y hy => hsee _ y hy
    have hsm : ContDiffOn ℝ ∞ (liftForm (J j)) (U ×ˢ Ioo 0 w₀) :=
      Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((hJ j).1.comp contDiff_fst.contDiffOn fun y hy => hy.1).prodMk contDiffOn_const)
    rw [heq.extDeriv_eq, extDeriv_mollify hm hφ hsupp hO hO' hsm hz,
      ← mollify_liftForm_sub hφ hsupp (hSi _ hw₁) (hSi _ (hηI j)) hz.2.1, ← indicator_sub']
    refine mollify_congr fun ξ hξ => ?_
    have hy : (widthTranslation ξ z).1 ∈ A := by
      rw [widthTranslation_apply]
      exact hmaps _ hz.1 ξ (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ))) _ hz.2
    have h := extDeriv_pullback (f := fun y : X × ℝ => y.1) (r := ∞)
      (x := widthTranslation ξ z)
      (((hJ j).1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hAU hy)))
      contDiff_fst.contDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    simp only [fderiv_fst] at h
    rw [(hJ j).2 _ (hAU hy)] at h
    refine h.trans ?_
    rw [liftForm, indicator_of_mem hy]
    rfl
  have hlim : Tendsto (fun j => ∫ y, ‖(baseIntegral A w₁ e - A.indicator (J j)) y‖ ∂μ) atTop
      (𝓝 0) := by
    set f : X × ℝ → ℝ := fun z => ‖timeInsertion X q (e z)‖
    have hfn : Integrable f ((μ.restrict A).prod (volume.restrict (Ioc 0 w₁))) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hf
      exact hf.norm
    have hdom : Tendsto (fun j => ∫ z, (univ ×ˢ Ioc 0 (η j)).indicator f z
        ∂((μ.restrict A).prod (volume.restrict (Ioc 0 w₁)))) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence
        (F := fun j => (univ ×ˢ Ioc 0 (η j)).indicator f) (f := fun _ => (0 : ℝ)) f
        (fun j => hfn.1.indicator (MeasurableSet.univ.prod measurableSet_Ioc)) hfn
        (fun j => Eventually.of_forall fun z =>
          (norm_indicator_le_norm_self f z).trans_eq (by simp [f]))
        (Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_)
      · simpa using h
      rcases le_or_gt z.2 0 with h0 | h0
      · exact Eventually.of_forall fun j =>
          (indicator_of_notMem (fun h => h.2.1.not_ge h0) _).symm
      · filter_upwards [hη0.eventually (gt_mem_nhds h0)] with j hj
        exact (indicator_of_notMem (fun h => hj.not_ge h.2.2) _).symm
    refine squeeze_zero (fun j => integral_nonneg fun y => norm_nonneg _) (fun j => ?_) hdom
    have hsecs : ∀ᵐ y ∂μ.restrict A,
        IntegrableOn (fun t => timeInsertion X q (e (y, t))) (Ioc 0 w₁) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hf
      exact hf.prod_right_ae
    have hfi : Integrable ((univ ×ˢ Ioc 0 (η j)).indicator f)
        ((μ.restrict A).prod (volume.restrict (Ioc 0 w₁))) :=
      hfn.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    rw [integral_prod _ hfi, baseIntegral, ← indicator_sub',
      show (fun y => ‖A.indicator ((fun y => ∫ t in (0 : ℝ)..w₁, timeInsertion X q (e (y, t))) -
          J j) y‖) = A.indicator fun y => ‖((fun y => ∫ t in (0 : ℝ)..w₁,
            timeInsertion X q (e (y, t))) - J j) y‖ from funext fun y => norm_indicator_eq_indicator_norm _ _,
      integral_indicator hA.measurableSet]
    refine integral_mono_ae ?_ hfi.integral_prod_left ?_
    · exact ((((integrable_indicator_iff hA.measurableSet).1 hB)).sub
        ((integrable_indicator_iff hA.measurableSet).1 (hJi j))).norm
    filter_upwards [hsecs] with y hy
    have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ w₁ →
        IntervalIntegrable (fun t => timeInsertion X q (e (y, t))) volume a b := fun h0 hab hb =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (hy.mono_set (Ioc_subset_Ioc h0 hb))
    simp only [Pi.sub_apply, J]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl (hη j).1.le (hη j).2) (hi (hη j).1.le (hη j).2 le_rfl), add_sub_cancel_right,
      intervalIntegral.integral_of_le (hη j).1.le]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hind : (fun t => (univ ×ˢ Ioc 0 (η j)).indicator f (y, t)) =
        (Ioc 0 (η j)).indicator fun t => f (y, t) := funext fun t => by
      by_cases ht : t ∈ Ioc 0 (η j) <;> simp [ht]
    rw [hind, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioc_right (hη j).2)]
  obtain ⟨C, hC⟩ := exists_norm_mollify_liftForm_le (μ := μ) (q := q) hφ hsupp hz.2.1
  obtain ⟨C', hC'⟩ := exists_norm_mollify_liftForm_le (μ := μ) (q := q + 1) hφ hsupp hz.2.1
  have hfd : Tendsto (fun j => fderiv ℝ (mollify φ μ (liftForm (A.indicator (J j)))) z) atTop
      (𝓝 (fderiv ℝ (mollify φ μ (liftForm (baseIntegral A w₁ e))) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (by simpa using hlim.const_mul C)
    have hdiff : ∀ {g : X → X [⋀^Fin q]→L[ℝ] ℝ}, Integrable g μ →
        DifferentiableAt ℝ (mollify φ μ (liftForm g)) z := fun hg =>
      ((contDiffOn_mollify_liftForm hφ hsupp hg).differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hz.2.1)
    have heq : mollify φ μ (liftForm (baseIntegral A w₁ e - A.indicator (J j))) =ᶠ[𝓝 z]
        fun y => mollify φ μ (liftForm (baseIntegral A w₁ e)) y -
          mollify φ μ (liftForm (A.indicator (J j))) y :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds hz.2.1)
        fun y hy => mollify_liftForm_sub hφ hsupp hB (hJi j) hy
    rw [norm_sub_rev, ← fderiv_fun_sub (hdiff hB) (hdiff (hJi j)), ← heq.fderiv_eq]
    exact (hC _ (hB.sub (hJi j))).2
  have hval : Tendsto (fun j => extDeriv (mollify φ μ (liftForm (A.indicator (J j)))) z) atTop
      (𝓝 (mollify φ μ (liftForm (widthSlice e w₁)) z)) := by
    simp only [hstep]
    rw [← hsee (widthSlice e w₁) z hz]
    have h0 : Tendsto (fun j => mollify φ μ (liftForm (A.indicator (widthSlice e (η j)))) z)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
        (by simpa using hslice.const_mul C')
      refine ((hC' _ (hSi _ (hηI j))).1).trans_eq ?_
      simp only [norm_indicator_eq_indicator_norm, integral_indicator hA.measurableSet]
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_nhds_unique
    (((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (X × ℝ) ℝ).continuous.tendsto _).comp hfd)
    hval

include hU hU' hAU hmaps hw₁ he hcl hf hA hφ hsupp in
/-- **It is a primitive.** -/
theorem extDeriv_smallPrimitive (hone : ∫ ξ, φ ξ ∂μ = 1) {η : ℕ → ℝ}
    (hη : ∀ j, η j ∈ Ioc 0 w₁) (hη0 : Tendsto η atTop (𝓝 0))
    (hslice : Tendsto (fun j => ∫ y in A, ‖widthSlice e (η j) y‖ ∂μ) atTop (𝓝 0))
    {z : X × ℝ} (hz : z ∈ U' ×ˢ Ioo 0 w₀) :
    extDeriv (smallPrimitive φ μ A w₁ e) z = e z := by
  have hO : IsOpen (U ×ˢ Ioo (0 : ℝ) w₀) := hU.prod isOpen_Ioo
  have hO' : IsOpen (U' ×ˢ Ioo (0 : ℝ) w₀) := hU'.prod isOpen_Ioo
  have hm : ∀ z ∈ U' ×ˢ Ioo (0 : ℝ) w₀, ∀ ξ : X, ‖ξ‖ < c →
      widthTranslation ξ z ∈ U ×ˢ Ioo (0 : ℝ) w₀ := fun z hz ξ hξ => by
    rw [widthTranslation_apply]
    exact ⟨hAU (hmaps _ hz.1 ξ hξ _ hz.2), hz.2⟩
  have hFp := widthIntegral_properties hU hw₁ he hcl
  have hF : ContDiffOn ℝ ∞ (widthIntegral w₁ e) (U ×ˢ Ioo 0 w₀) :=
    ParametricInterval.contDiffOn_integral hO
      ((timeInsertion (X × ℝ) q).contDiff.comp_contDiffOn hFp.1)
  have hd : ∀ {g : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ}, ContDiffOn ℝ ∞ g (U' ×ˢ Ioo 0 w₀) →
      DifferentiableAt ℝ g z := fun hg =>
    (hg.differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hz)
  have h1 := hd (contDiffOn_mollify (μ := μ) hm hφ hsupp hO' hF)
  have h2 := hd ((contDiffOn_mollify_liftForm hφ hsupp
    (integrable_baseIntegral hA hf hw₁.1.le)).mono fun z hz => hz.2.1)
  have h3 := hd (contDiffOn_mollifyHomotopy (μ := μ) hm hφ hsupp hO' he)
  have hsplit : mollify φ μ (extDeriv (widthIntegral w₁ e)) z +
      mollify φ μ (liftForm (widthSlice e w₁)) z = mollify φ μ e z := by
    have hi : ∀ {σ : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ},
        ContDiffOn ℝ ∞ σ (U ×ˢ Ioo 0 w₀) → Integrable (fun ξ => φ ξ •
          (σ (widthTranslation ξ z)).compContinuousLinearMap (widthTranslation ξ)) μ := by
      intro σ hσ
      exact ((contDiffOn_integral_smul (μ := μ) hφ hsupp hO'
        (contDiffOn_translated hm hσ)).1.continuousOn.comp_continuous
          (Continuous.prodMk_right z) fun ξ => ⟨hz, mem_univ ξ⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : X) c) fun ξ hξ => by
          rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport
            (show ξ ∉ tsupport φ from fun h => hξ (ball_subset_closedBall (hsupp h))), zero_smul])
    have hsl : ContDiffOn ℝ ∞ (liftForm (widthSlice e w₁)) (U ×ˢ Ioo 0 w₀) :=
      Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
          ((he.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun y hy =>
            ⟨hy.1, hw₁⟩).prodMk contDiffOn_const)).prodMk contDiffOn_const)
    have hdF : ContDiffOn ℝ ∞ (extDeriv (widthIntegral w₁ e)) (U ×ˢ Ioo 0 w₀) :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (X × ℝ) ℝ).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hO le_rfl)
    rw [mollify, mollify, mollify, ← integral_add (hi hdF) (hi hsl)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    dsimp only
    rw [← smul_add, hFp.2 _ (hm z hz ξ (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ))))
      inferInstance]
    refine congrArg (φ ξ • ·) (ContinuousAlternatingMap.ext fun v => ?_)
    exact sub_add_cancel _ _
  unfold smallPrimitive
  rw [show (fun z => mollify φ μ (widthIntegral w₁ e) z +
      mollify φ μ (liftForm (baseIntegral A w₁ e)) z - mollifyHomotopy φ μ e z) =
        (mollify φ μ (widthIntegral w₁ e) + mollify φ μ (liftForm (baseIntegral A w₁ e))) +
          (-1 : ℝ) • mollifyHomotopy φ μ e from funext fun y => by
      simp [sub_eq_add_neg],
    extDeriv_add (h1.add h2) (h3.const_smul (-1 : ℝ)), extDeriv_add h1 h2, _root_.extDeriv_smul,
    extDeriv_mollify hm hφ hsupp hO hO' hF hz,
    extDeriv_mollify_baseIntegral hU hU' hA hAU hmaps hw₁ he hcl hf hφ hsupp hη hη0 hslice hz,
    extDeriv_mollifyHomotopy hm hφ hsupp hone hO hO' he hcl hz, hsplit]
  simp

end QuantisationTheory.BVBFV.SeamRegularisation
