/-
Estimates for operators with walls behind two edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.BehindBarrier
import Canon.Lemmas.SeibergWitten.DiscSurface.WallAdjoint

/-!
# Estimates for operators with walls

An operator with walls behind two edges with different directions bounds its functions, and so does
its adjoint. Behind a barrier in one of the walls the functions are small.

## Main result

* `SeibergWitten.DiscSurface.exists_isWallOperator_le`
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

section Reflection

variable {K κ ℓ r : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}

/-- The reflection that exchanges the edges. -/
private def edgeFlip (ℓ : ℝ) (z : ℂ) : ℂ := ℓ - conj z

private theorem fderiv_comp_edgeFlip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f (edgeFlip ℓ z)) (v : ℂ) :
    fderiv ℝ (f ∘ edgeFlip ℓ) z v = -fderiv ℝ f (edgeFlip ℓ z) (conj v) := by
  have h1 : HasFDerivAt (edgeFlip ℓ) (-(conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.const_sub _
  rw [(hf.hasFDerivAt.comp z h1).fderiv]
  simp

private theorem integral_comp_edgeFlip (f : ℂ → ℝ) : ∫ z, f (edgeFlip ℓ z) = ∫ z, f z := by
  have h1 := conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding
    fun z => f (ℓ - z)
  exact h1.trans (integral_sub_left_eq_self f volume (ℓ : ℂ))

private theorem setIntegral_comp_edgeFlip (f : ℂ → ℝ) (x : ℝ) :
    ∫ z in {z : ℂ | z.re < x}, f (edgeFlip ℓ z) = ∫ z in {z : ℂ | ℓ - z.re < x}, f z := by
  have h1 : MeasurableSet {z : ℂ | ℓ - z.re < x} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator (isOpen_lt continuous_re continuous_const).measurableSet,
    ← integral_indicator h1, ← integral_comp_edgeFlip (ℓ := ℓ)]
  simp [indicator, edgeFlip]

/-- The reflection exchanges the walls. -/
private theorem IsWalled.flip (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) :
    IsWalled K κ ℓ r q p (edgeFlip ℓ ⁻¹' U) {x | ℓ - x ∈ B} (m ∘ edgeFlip ℓ)
      (fun z => -c (edgeFlip ℓ z)) fun z => -S (edgeFlip ℓ z) := by
  have hre (z : ℂ) : (edgeFlip ℓ z).re = ℓ - z.re := by simp [edgeFlip]
  have hf : ContDiff ℝ ∞ (edgeFlip ℓ) := contDiff_const.sub conjCLE.contDiff
  have hd {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : edgeFlip ℓ z ∈ U) :
      fderiv ℝ (f ∘ edgeFlip ℓ) z I = fderiv ℝ f (edgeFlip ℓ z) I := by
    rw [fderiv_comp_edgeFlip ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)), conj_I,
      map_neg, neg_neg]
  have hdc {z : ℂ} (hz : edgeFlip ℓ z ∈ U) : fderiv ℝ (fun z => -c (edgeFlip ℓ z)) z I =
      -fderiv ℝ c (edgeFlip ℓ z) I := by
    rw [fderiv_fun_neg, neg_apply]
    exact congrArg _ (hd h.contDiffOn_shear hz)
  exact {
    norm_left := h.norm_right
    norm_right := h.norm_left
    measurableSet := (measurable_const.sub measurable_id) h.measurableSet
    volume_le := ((Measure.measurePreserving_sub_left volume ℓ).measure_preimage
      h.measurableSet.nullMeasurableSet).trans_le h.volume_le
    contDiffOn_mass := h.contDiffOn_mass.comp hf.contDiffOn fun z hz => hz
    contDiffOn_shear := (h.contDiffOn_shear.comp hf.contDiffOn fun z hz => hz).neg
    continuousOn := (h.continuousOn.comp hf.continuous.continuousOn fun z hz => hz).neg
    page := fun z hz hz' => by
      obtain ⟨h1, h2, h3⟩ := h.page _ hz (by rw [hre]; constructor <;> linarith [hz'.1, hz'.2])
      exact ⟨h1, by rw [h2, neg_zero], by rwa [norm_neg]⟩
    layer := fun z hz hz' => by
      obtain ⟨h1, h2, h3, h4⟩ := h.layer _ hz (by rwa [hre])
      exact ⟨h1, by rwa [abs_neg], by rwa [hd h.contDiffOn_mass hz], by rwa [hdc hz, abs_neg]⟩
    mass := fun z hz hz' hz0 => by
      obtain ⟨h1, h2, h3, h4⟩ := h.mass _ hz (by rwa [hre]) fun h' => hz0 (by
        rw [hre] at h'
        constructor <;> linarith [h'.1, h'.2])
      exact ⟨h1, by rw [h2, neg_zero], by rwa [hd h.contDiffOn_mass hz],
        by rw [hdc hz, h4, neg_zero]⟩
    left := fun z hz hz' a => by
      refine (h.right _ hz (by rw [hre]; linarith) a).trans_eq' ?_
      rw [← norm_neg]
      congr 1
      simp
      ring
    right := fun z hz hz' a => by
      refine (h.left _ hz (by rw [hre]; linarith) a).trans_eq' ?_
      rw [← norm_neg]
      congr 1
      simp
      ring }

end Reflection

section Factors

variable {K κ ℓ r τ : ℝ} {p q : ℂ} {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}

/-- Operators with walls without the factor in front of them. -/
private theorem IsWallOperator.exists_walled (h : IsWallOperator K κ ℓ r τ p q V B m c A A' Q)
    (hV : IsOpen V) : ∃ (N : ℂ → ℂ) (S : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ N V ∧
      IsWalled K κ ℓ r p q V B m c S ∧ (∀ z ∈ V, ‖N z - τ‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K) ∧
      ∀ w, IsPlaneTest V w → ∀ X : Set ℂ,
        ∫ z in X, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2 ≤
          64 / 49 * ∫ z in X, ‖planeOperator A A' Q w z‖ ^ 2 := by
  obtain ⟨-, M, N, S, hM, hN, hS, h, hF⟩ := h
  refine ⟨N, S, hN, h, fun z hz => ⟨(hF z hz).2.1, (hF z hz).2.2.1⟩, fun w hw X => ?_⟩
  have hw0 {z : ℂ} (hz : z ∉ tsupport w) : w z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hd0 {z : ℂ} (hz : z ∉ tsupport w) (v : ℂ) : fderiv ℝ w z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  let D (z : ℂ) : ℂ := N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)
  have hD : ContinuousOn D V := ((hN.continuousOn.mul (hd I).continuousOn).add
    (continuous_const.mul (hd 1)).continuousOn).add
      (hS.continuousOn.clm_apply hw.contDiff.continuous.continuousOn)
  have hP (z : ℂ) (hz : z ∈ V) : planeOperator A A' Q w z = M z * D z := by
    obtain ⟨-, -, -, -, h4⟩ := hF z hz
    simp only [planeOperator, (h4 _).1, (h4 _).2.1, (h4 _).2.2, D]
    ring
  have hPi : Integrable fun z => ‖planeOperator A A' Q w z‖ ^ 2 :=
    hw.integrable hV (((hM.continuousOn.mul hD).congr hP).norm.pow 2) fun z hz => by
      simp [planeOperator, hd0 hz, hw0 hz]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hPi.integrableOn.const_mul _)
    (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport w
  · have h4 : 7 / 8 ≤ ‖M z‖ := by
      have h4 := norm_sub_norm_le (1 : ℂ) (M z)
      rw [norm_one, norm_sub_rev] at h4
      linarith [(hF z (hw.tsupport_subset hz)).1]
    beta_reduce
    rw [hP z (hw.tsupport_subset hz), norm_mul, mul_pow]
    nlinarith [sq_nonneg ‖D z‖, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7 / 8) h4]
  · simp only [hd0 hz, hw0 hz, mul_zero, map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity

/-- Operators with walls bound their functions. -/
private theorem exists_integral_norm_sq_le {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0,
      ∀ {r τ : ℝ} {p q : ℂ} {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
        {w : ℂ → ℂ}, 0 < r → r ≤ r₀ → IsOpen V → IsWallOperator K κ ℓ r τ p q V B m c A A' Q →
        θ ≤ ‖p - q‖ → IsPlaneTest V w →
          ∫ z, ‖w z‖ ^ 2 ≤ C * ℓ ^ 2 * ∫ z, ‖planeOperator A A' Q w z‖ ^ 2 := by
  obtain ⟨c₀, hc₀, C, h1⟩ := exists_integral_norm_sq_le_of_walls hK hθ
  refine ⟨c₀, hc₀, 64 / 49 * max 0 C, by positivity, fun κ ℓ hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 κ ℓ hκ hℓ hκℓ
  refine ⟨r₀, hr₀, fun {r τ p q V B m c A A' Q w} hr hr0 hV hW hpq hw => ?_⟩
  obtain ⟨N, S, hN, h, hF, hD⟩ := hW.exists_walled hV
  obtain ⟨h4, -⟩ := h1 hr hr0 hV h (.inl hpq) hW.abs_sign hN.continuousOn
    (fun z hz => (hF z hz).1) hw
  have hD := hD w hw univ
  rw [setIntegral_univ, setIntegral_univ] at hD
  calc _ ≤ C * ℓ ^ 2 * ∫ z, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2 := h4
    _ ≤ max 0 C * ℓ ^ 2 * (64 / 49 * ∫ z, ‖planeOperator A A' Q w z‖ ^ 2) := by
      gcongr
      exact le_max_right _ _
    _ = _ := by ring

end Factors

/-- **Operators with walls** behind two edges with different directions bound their functions, and
so do their adjoints. Behind a barrier the functions are small. -/
theorem exists_isWallOperator_le {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) : ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r τ : ℝ} {p q : ℂ}
      {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {w : ℂ → ℂ}, 0 < r → r ≤ r₀ →
      IsOpen V → (∀ z ∈ V, ∀ x : ℝ, (x + z.im * I : ℂ) ∈ V) →
      IsWallOperator K κ ℓ r τ p q V B m c A A' Q → θ ≤ ‖p - q‖ → IsPlaneTest V w →
        let E := ∫ z, ‖planeOperator A A' Q w z‖ ^ 2
        ∫ z, ‖w z‖ ^ 2 ≤ C * ℓ ^ 2 * ∫ z, ‖planeAdjoint A A' Q w z‖ ^ 2 ∧
        ∫ z, ‖w z‖ ^ 2 ≤ C * ℓ ^ 2 * E ∧ ∀ x₀ x₁ : ℝ,
          (IsBarrier a r V B m x₀ x₁ → ∫ z in {z : ℂ | z.re < x₁}, ‖w z‖ ^ 2 ≤ r ^ 2 *
            (δ * E + 4 * ∫ z in {z : ℂ | z.re < x₀}, ‖planeOperator A A' Q w z‖ ^ 2)) ∧
          (IsBarrier a r {z | ℓ - conj z ∈ V} {x | ℓ - x ∈ B} (fun z => m (ℓ - conj z)) x₀ x₁ →
            ∫ z in {z : ℂ | ℓ - z.re < x₁}, ‖w z‖ ^ 2 ≤ r ^ 2 *
              (δ * E + 4 * ∫ z in {z : ℂ | ℓ - z.re < x₀}, ‖planeOperator A A' Q w z‖ ^ 2)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := exists_integral_norm_sq_le hK hθ
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := exists_integral_norm_sq_le (mul_pos two_pos hK) hθ
  obtain ⟨c₃, hc₃, h3⟩ := exists_integral_le_of_barrier hK hθ
  refine ⟨min c₁ (min c₂ c₃), by positivity, C₁ + 64 / 49 * C₂, by positivity, fun δ hδ => ?_⟩
  obtain ⟨a, h3⟩ := h3 (3 / 4 * δ) (by positivity)
  refine ⟨a, fun κ ℓ hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₁, hr₁, h1⟩ := h1 κ ℓ hκ hℓ (hκℓ.trans (min_le_left _ _))
  obtain ⟨r₂, hr₂, h2⟩ := h2 κ ℓ hκ hℓ (hκℓ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨r₃, hr₃, h3⟩ := h3 κ ℓ hκ hℓ (hκℓ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min r₁ (min r₂ r₃), by positivity, ?_⟩
  intro r τ p q V B m c A A' Q w hr hr0 hV hVx hW hpq hw E
  obtain ⟨N, S, hN, h, hF, hDX⟩ := hW.exists_walled hV
  replace hDX := hDX w hw
  let D (z : ℂ) : ℂ := N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)
  have hDE : ∫ z, ‖D z‖ ^ 2 ≤ 64 / 49 * E := by simpa using hDX univ
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  have hle (X : Set ℂ) : r ^ 2 * (3 / 4 * δ * (∫ z, ‖D z‖ ^ 2) + 3 * ∫ z in X, ‖D z‖ ^ 2) ≤
      r ^ 2 * (δ * E + 4 * ∫ z in X, ‖planeOperator A A' Q w z‖ ^ 2) := by
    have h4 : 0 ≤ ∫ z in X, ‖planeOperator A A' Q w z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h5 := mul_le_mul_of_nonneg_left hDE hδ.le
    have h6 := mul_nonneg hδ.le hE
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg r)
    · linarith
    · linarith [hDX X]
  refine ⟨?_, ?_, fun x₀ x₁ => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · obtain ⟨M, A₂, A₂', Q₂, hM, hM1, hW₂, -, hadj⟩ := hW.exists_adjoint hV hK.le hκ hr
    have hw₂ : IsPlaneTest V fun z => M z * w z := ⟨hw.contDiff_clm_apply hV (S := fun z => M z •
      ContinuousLinearMap.id ℝ ℂ) (hM.smul contDiffOn_const), hw.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right (f := M) (g := w)).trans hw.tsupport_subset⟩
    have h4 := h2 hr (hr0.trans ((min_le_right _ _).trans (min_le_left _ _))) hV hW₂ hpq hw₂
    rw [← hadj w hw] at h4
    have h5 : ∫ z, ‖w z‖ ^ 2 ≤ 64 / 49 * ∫ z, ‖M z * w z‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
        ((hw₂.integrable hV (hw₂.contDiff.continuous.norm.pow 2).continuousOn fun z hz => by
          have h6 : M z * w z = 0 := Function.notMem_support.1 fun h => hz (subset_tsupport _ h)
          simp only [Pi.pow_apply, h6, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]).const_mul _) (.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport w
      · have h6 := hM1 z (hw.tsupport_subset hz)
        simp only [norm_mul, mul_pow]
        nlinarith [sq_nonneg ‖w z‖, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7 / 8) h6]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have h6 : 0 ≤ ∫ z, ‖planeAdjoint A A' Q w z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h7 : 0 ≤ C₁ * ℓ ^ 2 * ∫ z, ‖planeAdjoint A A' Q w z‖ ^ 2 := by positivity
    linarith
  · have h4 := h1 hr (hr0.trans (min_le_left _ _)) hV hW hpq hw
    have h5 : 0 ≤ 64 / 49 * C₂ * ℓ ^ 2 * E := by positivity
    linarith
  · exact (h3 hr (hr0.trans ((min_le_right _ _).trans (min_le_right _ _))) hV hVx h hpq hW.abs_sign
      hN hF hw hb).trans (hle _)
  · have hf : ContDiff ℝ ∞ (edgeFlip ℓ) := contDiff_const.sub conjCLE.contDiff
    have hw' : IsPlaneTest (edgeFlip ℓ ⁻¹' V) (w ∘ edgeFlip ℓ) := ⟨hw.contDiff.comp hf,
      hw.hasCompactSupport.comp_homeomorph
        (conjLIE.toHomeomorph.trans (Homeomorph.subLeft (ℓ : ℂ))),
      (tsupport_comp_subset_preimage w hf.continuous).trans (preimage_mono hw.tsupport_subset)⟩
    have h4 (z : ℂ) : ‖-N (edgeFlip ℓ z) * fderiv ℝ (w ∘ edgeFlip ℓ) z I +
        I * fderiv ℝ (w ∘ edgeFlip ℓ) z 1 + (-S (edgeFlip ℓ z)) ((w ∘ edgeFlip ℓ) z)‖ ^ 2 =
          ‖D (edgeFlip ℓ z)‖ ^ 2 := by
      have h6 := hw.contDiff.differentiable (by simp) (edgeFlip ℓ z)
      rw [fderiv_comp_edgeFlip h6, fderiv_comp_edgeFlip h6, ← norm_neg (D _)]
      congr 2
      simp [D]
      ring
    have h5 := h3 hr (hr0.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hV.preimage hf.continuous) (fun z hz x => by
        have h6 : edgeFlip ℓ (x + z.im * I) = (ℓ - x : ℝ) + (edgeFlip ℓ z).im * I := by
          simp [edgeFlip, Complex.ext_iff]
        rw [mem_preimage, h6]
        exact hVx _ hz _) (h.flip hV) (by rwa [norm_sub_rev]) (τ := -τ)
      (by rw [abs_neg, hW.abs_sign]) (N := fun z => -N (edgeFlip ℓ z))
      (hN.comp hf.contDiffOn fun z hz => hz).neg (fun z hz => by
        have h6 := (hF _ hz).1
        refine ⟨by rwa [← norm_neg, neg_sub', ← ofReal_neg] at h6, ?_⟩
        have h7 := fderiv_comp_edgeFlip (ℓ := ℓ) (f := N) (z := z)
          ((hN.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) I
        rw [fderiv_fun_neg, neg_apply, norm_neg]
        refine (congrArg norm h7).trans_le ?_
        simpa using (hF _ hz).2) hw' hb
    simp only [h4] at h5
    rw [integral_comp_edgeFlip fun z => ‖D z‖ ^ 2,
      setIntegral_comp_edgeFlip fun z => ‖D z‖ ^ 2] at h5
    exact (setIntegral_comp_edgeFlip _ _).symm.trans_le (h5.trans (hle _))

end SeibergWitten.DiscSurface
