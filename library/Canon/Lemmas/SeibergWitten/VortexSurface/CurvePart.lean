/-
The integral over a part of a holomorphic curve in a parametrisation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# The integral over a part of a curve

The integral over a holomorphic curve is the integral for the area in a parametrisation. This only
has to be one of the curve where the function is not zero, so the function need not vanish near the
boundary of the part.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.curveIntegral_eq_setIntegral`
* `SeibergWitten.VortexSurface.IsCurveSetting.curveIntegral_eq_of_inner_eq_zero`: conformal
  parametrisations.
-/

open Complex Filter Manifold MeasureTheory Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Functions near `x` that vanish for small `x`. -/
private theorem exists_cut {δ : ℝ} (hδ : 0 < δ) : ∃ s : ℝ → ℝ, Continuous s ∧ s 0 = 0 ∧ ∀ x,
    |x - s x| ≤ δ ∧ |x - s x| ≤ √δ * √|x| ∧ (s x ≠ 0 → δ ≤ |x|) := by
  refine ⟨fun x => max (x - δ) 0 + min (x + δ) 0, by fun_prop, by simp [hδ.le], fun x => ?_⟩
  have h1 : |x - (max (x - δ) 0 + min (x + δ) 0)| = min |x| δ := by
    rcases le_total δ x with h | h
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg (hδ.le.trans h),
        min_eq_right h, add_zero, sub_sub_cancel, abs_of_pos hδ]
    · rw [max_eq_right (by linarith), zero_add]
      rcases le_total x (-δ) with h' | h'
      · rw [min_eq_left (by linarith), sub_add_cancel_left, abs_neg, abs_of_pos hδ,
          abs_of_nonpos (by linarith), min_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), sub_zero, min_eq_left (abs_le.2 ⟨h', h⟩)]
  rw [h1]
  refine ⟨min_le_right _ _, ?_, fun h => ?_⟩
  · rw [← Real.sqrt_mul hδ.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) hδ.le
  · by_contra! h2
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    refine h (show max (x - δ) 0 + min (x + δ) 0 = 0 from ?_)
    rw [max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The integral over a part of a curve** in a parametrisation of the part where the function is
not zero. -/
theorem IsCurveSetting.curveIntegral_eq_setIntegral (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hFi : InjOn F U) {h h' : ℂ → ℍ[ℝ]}
    (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) (h z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) (h' z) ∧
      LinearIndependent ℝ ![h z, h' z]) {f : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (hF0 : ∀ z ∈ U, f (F z).1 (F z).2 ≠ 0 → F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (hfF : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ F '' K) : curveIntegral e σ foot f =
      ∫ z in K, f (F z).1 (F z).2 * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  set a : ℂ → ℝ := fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)
  have ha : ContinuousOn a U := by
    have h1 := continuousOn_of_mfderiv_eq he hU hF fun z hz => (hh z hz).1
    have h2 := continuousOn_of_mfderiv_eq he hU hF fun z hz => (hh z hz).2.1
    exact (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt
  have hfF' : ContinuousOn (fun z => f (F z).1 (F z).2) U :=
    hf.continuous.comp_continuousOn hF.continuousOn
  have hq : IsCurveFunction σ Ω fun t y => √|f t y| :=
    hf.of_eq_zero hf hf.continuous.abs.sqrt fun t y h _ => by rw [h, abs_zero, Real.sqrt_zero]
  have hadd {g₁ g₂ g : ℝ → Y → ℝ} (h₁ : IsCurveFunction σ Ω g₁) (h₂ : IsCurveFunction σ Ω g₂) :=
    curveIntegral_add (h := g) hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le h₁ h₂
  have hle {g₁ g₂ : ℝ → Y → ℝ} (h₁ : IsCurveFunction σ Ω g₁) (h₂ : IsCurveFunction σ Ω g₂) :=
    curveIntegral_le hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le h₁ h₂
  have key (δ : ℝ) (hδ : 0 < δ) :
      |curveIntegral e σ foot f - ∫ z in K, f (F z).1 (F z).2 * a z| ≤
        √δ * curveIntegral e σ foot (fun t y => √|f t y|) + δ * ∫ z in K, a z := by
    obtain ⟨s, hs, hs0, hs1⟩ := exists_cut hδ
    have hg : IsCurveFunction σ Ω fun t y => s (f t y) :=
      hf.of_eq_zero hf (hs.comp hf.continuous) fun t y h _ => by rw [h, hs0]
    have hr : IsCurveFunction σ Ω fun t y => f t y - s (f t y) :=
      hf.of_eq_zero hg (hf.continuous.sub hg.continuous) fun t y h h' => by rw [h', h, sub_zero]
    have hq' (c : ℝ) : IsCurveFunction σ Ω fun t y => c * √|f t y| :=
      hq.of_eq_zero hq (continuous_const.mul hq.continuous) fun t y h _ => by rw [h, mul_zero]
    have h1 (c : ℝ) : curveIntegral e σ foot (fun t y => c * √|f t y|) =
        c * curveIntegral e σ foot fun t y => √|f t y| := by
      rw [hadd hq hq c 0 fun t y _ => by ring]
      ring
    have h2 : |curveIntegral e σ foot f - curveIntegral e σ foot fun t y => s (f t y)| ≤
        √δ * curveIntegral e σ foot fun t y => √|f t y| := by
      have h3 := hadd (g := fun t y => f t y - s (f t y)) hf hg 1 (-1) fun t y _ => by ring
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at h3
      rw [← h3]
      refine abs_le.2 ⟨?_, ?_⟩
      · rw [← neg_mul, ← h1]
        exact hle (hq' _) hr fun t y _ => by linarith [(abs_le.1 (hs1 (f t y)).2.1).1]
      · rw [← h1]
        exact hle hr (hq' _) fun t y _ => (abs_le.1 (hs1 _).2.1).2
    have h3 : (curveIntegral e σ foot fun t y => s (f t y)) =
        ∫ z in K, s (f (F z).1 (F z).2) * a z := by
      have hK' : IsClosed (K ∩ (fun z => f (F z).1 (F z).2) ⁻¹' {x | δ ≤ |x|}) :=
        (hfF'.mono hKU).preimage_isClosed_of_isClosed hK.isClosed
          (isClosed_le continuous_const continuous_abs)
      rw [curveIntegral_eq_integral hS.contMDiff_field hS.field_ne_zero hS.contMDiff
        hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le
        (hfF'.isOpen_inter_preimage hU isOpen_ne) (hK.of_isClosed_subset hK' inter_subset_left)
        (fun z hz => ⟨hKU hz.1, abs_pos.1 (hδ.trans_le hz.2)⟩) (hF.mono inter_subset_left)
        (hFi.mono inter_subset_left) (fun z hz => hF0 z hz.1 hz.2) (fun z hz => hh z hz.1)
        hg.continuous fun t y ht hy => ?_]
      · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet inter_subset_left
          fun z hz => mul_eq_zero_of_left ?_ _).symm
        by_contra h4
        exact hz.2 ⟨hz.1, (hs1 _).2.2 h4⟩
      · obtain ⟨z, hz, hzt⟩ := hfF t y ht fun h4 => hy (by rw [h4, hs0])
        refine ⟨z, ⟨hz, ?_⟩, hzt⟩
        show δ ≤ |f (F z).1 (F z).2|
        rw [hzt]
        exact (hs1 _).2.2 hy
    have i1 : IntegrableOn (fun z => f (F z).1 (F z).2 * a z) K :=
      ((hfF'.mul ha).mono hKU).integrableOn_compact hK
    have i2 : IntegrableOn (fun z => s (f (F z).1 (F z).2) * a z) K :=
      (((hs.comp_continuousOn hfF').mul ha).mono hKU).integrableOn_compact hK
    have i3 : IntegrableOn a K := (ha.mono hKU).integrableOn_compact hK
    have h4 : |(∫ z in K, s (f (F z).1 (F z).2) * a z) - ∫ z in K, f (F z).1 (F z).2 * a z| ≤
        δ * ∫ z in K, a z := by
      rw [abs_sub_comm, ← integral_sub i1 i2, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (i3.const_mul δ) (.of_forall fun z => ?_)
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hs1 _).1 (Real.sqrt_nonneg _)
    exact (abs_sub_le _ _ _).trans (add_le_add h2 (h3 ▸ h4))
  have h1 : Tendsto (fun δ => √δ * curveIntegral e σ foot (fun t y => √|f t y|) +
      δ * ∫ z in K, a z) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)))

/-- The integral over a part of a curve in a conformal parametrisation. -/
theorem IsCurveSetting.curveIntegral_eq_of_inner_eq_zero
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : ℂ → ℝ × Y} (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U)
    (hFi : InjOn F U) {h h' : ℂ → ℍ[ℝ]}
    (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) (h z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) (h' z) ∧
      h z ≠ 0 ∧ ‖h' z‖ = ‖h z‖ ∧ ⟪h z, h' z⟫ = 0) {f : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f)
    (hF0 : ∀ z ∈ U, f (F z).1 (F z).2 ≠ 0 → F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (hfF : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ F '' K) : curveIntegral e σ foot f =
      ∫ z in K, f (F z).1 (F z).2 * ‖h z‖ ^ 2 := by
  rw [hS.curveIntegral_eq_setIntegral hU hK hKU hF hFi (fun z hz => ⟨(hh z hz).1, (hh z hz).2.1,
    LinearIndependent.pair_iff.2 fun s t h0 => ?_⟩) hf hF0 hfF]
  · refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
    obtain ⟨-, -, -, h1, h2⟩ := hh z (hKU hz)
    rw [h1, h2, zero_pow two_ne_zero, sub_zero, ← mul_pow, Real.sqrt_sq (by positivity), sq]
  · obtain ⟨-, -, h1, h2, h3⟩ := hh z hz
    have h4 := congrArg (⟪h z, ·⟫) h0
    have h5 := congrArg (⟪h' z, ·⟫) h0
    simp only [inner_add_right, real_inner_smul_right, h3, real_inner_comm (h z) (h' z),
      real_inner_self_eq_norm_sq, h2, mul_zero, add_zero, zero_add, inner_zero_right, mul_eq_zero,
      pow_eq_zero_iff two_ne_zero, norm_eq_zero, h1, or_false] at h4 h5
    exact ⟨h4, h5⟩

end SeibergWitten.VortexSurface
