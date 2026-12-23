/-
The two-form of the zeros of a solution on complex lines.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LinearCoordinates
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBounds
import Canon.Lemmas.SeibergWitten.LargeField.LocalThick

/-!
# The negative part of the two-form of the zeros

The two-form of the zeros of a solution with a large perturbation is nearly nonnegative on complex
lines, and it vanishes off a set of small volume. So the integral of its negative part is small, in
all coordinates.

## Main results

* `SeibergWitten.LargeField.exists_neg_le_boxForm`: it is nearly nonnegative.
* `SeibergWitten.LargeField.exists_lintegral_neg_le`: the integral of its negative part.
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.LargeField

open EmbeddedContact VortexSurface FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V W : Set (ℂ × ℂ)} (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J)

include hdir hn hv hv1 hb hV hΦ in
/-- Near a point the two-form of the zeros of solutions of the expected size is nearly nonnegative
on complex lines. -/
theorem exists_neg_le_boxForm_nhds {κ : ℝ} (hκ : 0 ≤ κ) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ V) :
    ∃ N ∈ 𝓝 p₀, ∃ C, ∀ r, C ≤ r → 0 < r → ∀ z τ, MonopoleFloer.IsSmoothFamily z →
      IsWindingForm he u v z τ →
      (∀ p ∈ V, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
        ∀ p ∈ N, ∀ x, -(C * √r * ‖x‖ ^ 2) ≤ boxForm Φ τ p ![x, J p x] := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  have hJJ (p) (hp : p ∈ V) (x) : J p (J p x) = -x := hΦ.injective_boxDeriv p hp (by
    rw [hΦ.boxDeriv_apply p hp, hΦ.boxDeriv_apply p hp, hX.apply_apply, map_neg])
  obtain ⟨L, ρ, K, hρ, hρV, hJ⟩ := exists_isNearlyStandard_comp hV hΦ.contDiffOn hJJ hp₀
  let Ψ (q : ℂ × ℂ) : ℂ × ℂ := p₀ + L q
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_const.add L.contDiff
  have hΨd (q) : fderiv ℝ Ψ q = L := (L.hasFDerivAt.const_add p₀).fderiv
  have hΨV : MapsTo Ψ (ball 0 ρ) V := hρV
  have hΦΨ := hΦ.comp hV isOpen_ball hΨ.contDiffOn
    (fun p _ q _ h => L.injective (add_left_cancel h)) hΨV
    (fun q _ => by rw [hΨd]; exact L.injective)
    (J₁ := fun q => (L.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp
      ((J (p₀ + L q)).comp (L : ℂ × ℂ →L[ℝ] ℂ × ℂ)))
    (contDiffOn_const.clm_comp ((hΦ.contDiffOn.comp hΨ.contDiffOn hΨV).clm_comp contDiffOn_const))
    (fun q _ x => by
      rw [hΨd]
      exact L.apply_symm_apply _)
  obtain ⟨ρ', hρ', C, hC⟩ := exists_isThickCurve_ball (he := he) (u := u) hdir hn hv hv1 hb
    isOpen_ball hΦΨ hJ hκ (mem_ball_self hρ)
  let Λ : ℂ × ℂ →L[ℝ] ℂ × ℂ := L.symm
  have hN : (fun p => L.symm (p - p₀)) ⁻¹' (ball 0 ρ ∩ ball 0 ρ') ∈ 𝓝 p₀ :=
    ((isOpen_ball.inter isOpen_ball).preimage (by fun_prop)).mem_nhds (by simp [hρ, hρ'])
  refine ⟨_, hN, |C| * (1 + ‖Λ‖ ^ 2), fun r hr hr0 z τ hz hτ h p hp x => ?_⟩
  have hp1 : Ψ (L.symm (p - p₀)) = p := by simp [Ψ]
  have h1 := (hC r (by nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg ‖Λ‖]) hr0 z τ hz hτ
    fun q hq => h _ (hΨV hq)).neg_le (L.symm (p - p₀)) hp.2 (L.symm x)
  rw [boxForm_comp τ ((hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds (hΨV hp.1))).of_le (by simp))
    (hΨ.differentiable (by simp) _), hΨd, comp_apply_pair, hp1] at h1
  change -(C / (1 / √r) * ‖Λ (x)‖ ^ 2) ≤
    boxForm Φ τ p ![L (L.symm x), L (L.symm (J (Ψ (L.symm (p - p₀))) (L (L.symm x))))] at h1
  rw [hp1, L.apply_symm_apply, L.apply_symm_apply, div_div_eq_mul_div, div_one] at h1
  refine le_trans (neg_le_neg ?_) h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (Λ.le_opNorm x) 2
  rw [mul_pow] at h2
  calc C * √r * ‖Λ x‖ ^ 2 ≤ |C| * √r * (‖Λ‖ ^ 2 * ‖x‖ ^ 2) := by gcongr; exact le_abs_self C
    _ ≤ |C| * √r * ((1 + ‖Λ‖ ^ 2) * ‖x‖ ^ 2) := by gcongr; linarith
    _ = _ := by ring

include hdir hn hv hv1 hb hV hΦ in
/-- The two-form of the zeros of solutions of the expected size is nearly nonnegative on complex
lines. -/
theorem exists_neg_le_boxForm {κ : ℝ} (hκ : 0 ≤ κ) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKV : K ⊆ V) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z τ, MonopoleFloer.IsSmoothFamily z →
      IsWindingForm he u v z τ →
      (∀ p ∈ V, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
        ∀ p ∈ K, ∀ x, -(C * √r * ‖x‖ ^ 2) ≤ boxForm Φ τ p ![x, J p x] := by
  refine hK.induction_on ⟨1, one_pos, fun r _ z τ _ _ _ p hp => hp.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, fun r hr z τ hz hτ hb p hp => h r hr z τ hz hτ hb p (hst hp)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, fun r hr z τ hz hτ hb p hp x => ?_⟩
    rcases hp with hp | hp
    · refine le_trans (neg_le_neg ?_) (h r (by linarith) z τ hz hτ hb p hp x)
      gcongr
      linarith
    · refine le_trans (neg_le_neg ?_) (h' r (by linarith) z τ hz hτ hb p hp x)
      gcongr
      linarith
  · intro p hp
    obtain ⟨N, hN, C, h⟩ := exists_neg_le_boxForm_nhds (he := he) hdir hn hv hv1 hb hV hΦ hκ
      (hKV hp)
    refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, |C| + 1, by positivity,
      fun r hr z τ hz hτ hb q hq x => ?_⟩
    have h1 := abs_nonneg C
    have h2 := le_abs_self C
    refine le_trans (neg_le_neg ?_) (h r (by linarith) (by linarith) z τ hz hτ hb q hq x)
    gcongr
    linarith

include hΦ hV in
/-- Integrals in coordinates are bounded by those on the cylinder. -/
theorem exists_integral_comp_le [MeasurableSpace Y] [BorelSpace Y] {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKV : K ⊆ V) {S : ℝ} (hS : 0 ≤ S) {U : Set Y}
    (hΦU : MapsTo Φ V (Ioo (-S) S ×ˢ U)) : ∃ C, 0 ≤ C ∧ ∀ g : ℝ × Y → ℝ, Continuous g →
      (∀ x, 0 ≤ g x) →
        ∫ p in K, g (Φ p) ≤ C * ∫ t in (-S)..S, ∫ y in U, g (t, y) ∂frameVolume e := by
  have hd : ContinuousOn (fun p => |(boxMatrix he Φ p).det|) K :=
    ((continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).mono hKV).abs
  obtain ⟨c, hc, h1⟩ := hK.exists_forall_le' hd (a := 0) fun p hp =>
    abs_pos.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p (hKV hp))).ne_zero
  refine ⟨1 / c, by positivity, fun g hg hg0 => ?_⟩
  have h4 := setIntegral_image_eq (g := g) he hV hΦ.contMDiffOn hK.measurableSet hKV
    (hΦ.injOn.mono hKV) (fun p hp => hΦ.injective_boxDeriv p (hKV hp)) hg.aestronglyMeasurable
  have h5 := setIntegral_le_integral_integral (g := fun t y => g (t, y)) he (by exact hg)
    (fun t y => hg0 _) hS (B := Φ '' K) (U := U) (image_subset_iff.2 fun p hp =>
      ⟨Ioo_subset_Ioc_self (hΦU (hKV hp)).1, (hΦU (hKV hp)).2⟩)
  have h6 : ContinuousOn (fun p => g (Φ p)) K :=
    hg.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono hKV)
  rw [one_div, le_inv_mul_iff₀ hc, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on ((continuousOn_const.mul h6).integrableOn_compact hK)
    ((hd.mul h6).integrableOn_compact hK) hK.measurableSet fun p hp => ?_) (h4.symm.trans_le h5)
  exact mul_le_mul_of_nonneg_right (h1 p hp) (hg0 _)

include hdir hn hv hv1 hb hV hΦ in
/-- **The negative part** of the two-form of the zeros on complex lines has a small integral. -/
theorem exists_lintegral_neg_le [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 ≤ κ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKV : K ⊆ V) {S : ℝ} (hS : 0 ≤ S) {U : Set Y}
    (hΦU : MapsTo Φ V (Ioo (-S) S ×ˢ U)) (D : ℝ) (x : ℂ × ℂ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z τ,
      MonopoleFloer.IsSmoothFamily z → IsWindingForm he u v z τ →
      (∀ p ∈ V, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) → mass he u v r z S U ≤ D →
        ∫⁻ p in K, ENNReal.ofReal (-boxForm Φ τ p ![x, J p x]) ≤ ENNReal.ofReal (C / √r) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_neg_le_boxForm (he := he) hdir hn hv hv1 hb hV hΦ hκ hK hKV
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_comp_le (he := he) hV hΦ hK hKV hS hΦU
  refine ⟨C₁ + 4 * C₁ * ‖x‖ ^ 2 * C₂ * |D|, by positivity, fun r hr z τ hz hτ hb hD => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  let g (q : ℝ × Y) : ℝ := r * |1 - ‖alphaPath he u v z q.1 q.2‖ ^ 2|
  have hg : Continuous g := continuous_const.mul (continuous_const.sub (ContMDiff.continuous
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz)))).abs
  have hg0 (q) : 0 ≤ g q := by positivity
  set c := 4 * C₁ * ‖x‖ ^ 2 / √r with hc
  have h₃ (p) (hp : p ∈ K) : -boxForm Φ τ p ![x, J p x] ≤ c * g (Φ p) := by
    by_cases hZ : Φ p ∈ smallSet he u v z
    · have h4 := h₁ r (le_trans (le_add_of_nonneg_right (by positivity)) hr) z τ hz hτ hb p hp x
      have h5 : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 := hZ
      have h6 : r / 4 ≤ g (Φ p) := by
        have h7 := le_abs_self (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2)
        change r / 4 ≤ r * _
        nlinarith
      calc _ ≤ C₁ * √r * ‖x‖ ^ 2 := by linarith
        _ = c * (r / 4) := by
          rw [hc, div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.2 hr0).ne', mul_right_comm,
            mul_assoc C₁, Real.mul_self_sqrt hr0.le]
          ring
        _ ≤ _ := by gcongr
    · have h4 : boxForm Φ τ p ![x, J p x] = 0 := by
        rw [boxForm, hτ.eq_zero hdir hn hv hv1 hz hZ]
        rfl
      have := hg0 (Φ p)
      rw [h4, neg_zero]
      positivity
  have h₄ : IntegrableOn (fun p => c * g (Φ p)) K := (continuousOn_const.mul
    (hg.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono hKV))).integrableOn_compact hK
  refine (setLIntegral_mono' hK.measurableSet fun p hp => ENNReal.ofReal_le_ofReal (h₃ p hp)).trans
    ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h₄ (ae_of_all _ fun p => by
    have := hg0 (Φ p)
    positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₅ : ∫ p in K, g (Φ p) ≤ C₂ * |D| :=
    (h₂ g hg hg0).trans (mul_le_mul_of_nonneg_left (hD.trans (le_abs_self D)) hC₂)
  calc _ ≤ c * (C₂ * |D|) := by gcongr
    _ = (4 * C₁ * ‖x‖ ^ 2 * C₂ * |D|) / √r := by rw [hc]; ring
    _ ≤ _ := by gcongr; linarith

end SeibergWitten.LargeField
