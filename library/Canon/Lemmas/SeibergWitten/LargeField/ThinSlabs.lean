/-
Stationary solutions with small masses for a smooth family of structures.
-/
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBalls
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradient
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradientMean
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small masses for families of structures

The curvature of a stationary solution for a large field without divergence has no divergence, so
its flux through a thin slab is bounded by the mass near it. If the spinor is shorter than that of
the vacuum at a point, then the flux through a slab at this point is not small. So the spinor is
nearly as long as that of the vacuum where the mass is small. The constants are the same for all
structures of a smooth family that are near.

## Main result

* `SeibergWitten.LargeField.exists_cutOff_le_norm_sq_family`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The flux of a field without divergence through a thin slab. -/
private theorem mul_integral_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g g' h : Y → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hg' : Continuous g') (hg0 : ∀ y, 0 ≤ g' y) (hgg : ∀ y ∈ tsupport g, g' y = 1) {D : ℝ}
    (hD : ∀ y k, |frameDeriv e k g y| ≤ D) {X : Y → Fin 3 → ℝ}
    (hX : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ X)
    (hX0 : ∀ y, FrameHodge.codifferential he (fun k y => X y k) y = 0) (s a : ℝ) :
    s * ∫ y, g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * ((fun k => frameDeriv e k h y) ⬝ᵥ X y)
        ∂frameVolume e ≤ 5 * D * ∫ y, g' y * ‖X y‖ ∂frameVolume e := by
  set θ : Y → ℝ := fun y => Real.arctan (s * (h y - a))
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ := Real.contDiff_arctan.contMDiff.comp
    (contMDiff_const.mul (hh.sub contMDiff_const))
  have h1 (k : Fin 3) (y : Y) : frameDeriv e k (fun y => g y * θ y) y =
      s * (g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * frameDeriv e k h y) +
        θ y * frameDeriv e k g y := by
    have h2 : HasDerivAt (fun t => Real.arctan (s * (t - a)))
        (1 / (1 + (s * (h y - a)) ^ 2) * (s * 1)) (h y) :=
      (Real.hasDerivAt_arctan _).comp (h y) (((hasDerivAt_id (h y)).sub_const a).const_mul s)
    have h3 := FlowAsymptotics.frameDeriv_comp_real (e := e) k
      ((hh y).mdifferentiableAt (by simp)) h2
    refine (frameDeriv_mul_of_contMDiff (e := e) hg hθ k y).trans ?_
    rw [show frameDeriv e k θ y = _ from h3, smul_eq_mul]
    ring
  obtain ⟨h2, h3⟩ := integral_sum_frameDeriv_mul_eq_zero he (g := fun y => g y * θ y) (hg.mul hθ)
    (κ := fun k y => X y k) (fun k => contMDiff_pi_space.1 hX k) fun y => by
      simpa [FrameHodge.codifferential] using hX0 y
  have := isFiniteMeasure_frameVolume he
  have hint {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL : Continuous fun y k => frameDeriv e k h y :=
    (FrameHodge.contMDiff_frameDeriv_pi he hh).continuous
  have hG : Continuous fun y k => frameDeriv e k g y :=
    (FrameHodge.contMDiff_frameDeriv_pi he hg).continuous
  have h0 (y : Y) : 1 + (s * (h y - a)) ^ 2 ≠ 0 := by positivity
  have i1 : Integrable (fun y => s * (g y * (1 + (s * (h y - a)) ^ 2)⁻¹ *
      ((fun k => frameDeriv e k h y) ⬝ᵥ X y))) (frameVolume e) :=
    hint (continuous_const.mul ((hg.continuous.mul ((continuous_const.add ((continuous_const.mul
      (hh.continuous.sub continuous_const)).pow 2)).inv₀ h0)).mul (hL.dotProduct hX.continuous)))
  have i2 : Integrable (fun y => θ y * ((fun k => frameDeriv e k g y) ⬝ᵥ X y)) (frameVolume e) :=
    hint (hθ.continuous.mul (hG.dotProduct hX.continuous))
  have h4 : ∫ y, s * (g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * ((fun k => frameDeriv e k h y) ⬝ᵥ X y))
      ∂frameVolume e = -∫ y, θ y * ((fun k => frameDeriv e k g y) ⬝ᵥ X y) ∂frameVolume e := by
    rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h3]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h1, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← integral_const_mul, h4, ← integral_neg, ← integral_const_mul]
  refine integral_mono i2.neg ((hint (hg'.mul hX.continuous.norm)).const_mul _) fun y => ?_
  by_cases hy : y ∈ tsupport g
  · have h5 := abs_dotProduct_le (fun k => frameDeriv e k g y) (X y)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD y 0)
    have h6 : ‖fun k => frameDeriv e k g y‖ ≤ D := (pi_norm_le_iff_of_nonneg hD0).2 (hD y)
    have h7 : |θ y| ≤ 5 / 3 := by
      have h8 := Real.pi_lt_d2
      exact abs_le.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (s * (h y - a))],
        by linarith [Real.arctan_lt_pi_div_two (s * (h y - a))]⟩
    rw [hgg y hy, one_mul]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    calc |θ y| * |(fun k => frameDeriv e k g y) ⬝ᵥ X y| ≤ 5 / 3 * (3 * (D * ‖X y‖)) := by
          gcongr
          exact h5.trans (by gcongr)
      _ = 5 * D * ‖X y‖ := by ring
  · have h5 (k : Fin 3) : frameDeriv e k g y = 0 := by
      have h6 := notMem_tsupport_iff_eventuallyEq.1 hy
      refine Eq.trans ?_ (FrameHodge.frameDeriv_constant (e := e) (0 : ℝ) k y)
      rw [frameDeriv, frameDeriv, h6.mfderiv_eq]
      rfl
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD y 0)
    simp only [h5, dotProduct, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hg0 y) (norm_nonneg _))

/-- The mass in a thin slab is small, if the mass near it is bounded by an integral over the
field. -/
private theorem mul_integral_norm_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g g' h : Y → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hg' : Continuous g') (hg1 : ∀ y, 0 ≤ g y) (hg0 : ∀ y, 0 ≤ g' y)
    (hgg : ∀ y ∈ tsupport g, g' y = 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ y k, |frameDeriv e k g y| ≤ D) {F V : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F)
    (hF0 : ∀ y, FrameHodge.codifferential he (fun k y => F y k) y = 0)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V)
    (hV0 : ∀ y, FrameHodge.codifferential he (fun k y => V y k) y = 0) {c K M b s : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (a : ℝ) (h1 : ∀ y ∈ tsupport g',
      ‖F y‖ ≤ 8 / c * -((fun k => frameDeriv e k h y) ⬝ᵥ F y) + K ∧
        ‖F y‖ ≤ 8 / c * -(V y ⬝ᵥ F y) + K ∧ c ^ 2 ≤ (fun k => frameDeriv e k h y) ⬝ᵥ V y)
    (hM : ∀ y, ‖V y‖ ≤ M) (hb : ∫ y, g' y * -(V y ⬝ᵥ F y) ∂frameVolume e ≤ b) :
    s * ∫ y, g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * ‖F y‖ ∂frameVolume e ≤
      8 / c * (5 * D * (8 / c * b + K * ∫ y, g' y ∂frameVolume e)) +
        K * (5 * D * (M * ∫ y, g' y ∂frameVolume e) / c ^ 2) := by
  have := isFiniteMeasure_frameVolume he
  have hint {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  set L : Y → Fin 3 → ℝ := fun y k => frameDeriv e k h y
  have hL : Continuous L := (FrameHodge.contMDiff_frameDeriv_pi he hh).continuous
  have h2 := mul_integral_le he hg hh hg' hg0 hgg hD hF hF0 (-s) a
  have h3 := mul_integral_le he hg hh hg' hg0 hgg hD hV hV0 s a
  set W : Y → ℝ := fun z => (1 + (s * (h z - a)) ^ 2)⁻¹
  have hW1 (z : Y) : 1 + (s * (h z - a)) ^ 2 ≠ 0 := by positivity
  have hW : Continuous W := (continuous_const.add ((continuous_const.mul
    (hh.continuous.sub continuous_const)).pow 2)).inv₀ hW1
  have hW0 (z : Y) : 0 ≤ W z := by positivity
  simp only [neg_mul, neg_sq] at h2
  change -(s * ∫ z, g z * W z * (L z ⬝ᵥ F z) ∂frameVolume e) ≤ _ at h2
  change s * ∫ z, g z * W z * (L z ⬝ᵥ V z) ∂frameVolume e ≤ _ at h3
  have hgg' (z : Y) (hz : g z ≠ 0) : z ∈ tsupport g' :=
    subset_tsupport g' (by simp [hgg z (subset_tsupport g hz)])
  have hgW : Continuous fun z => g z * W z := hg.continuous.mul hW
  have h4 : ∫ z, g' z * ‖F z‖ ∂frameVolume e ≤ 8 / c * b + K * ∫ y, g' y ∂frameVolume e := by
    have i1 : Integrable (fun z => 8 / c * (g' z * -(V z ⬝ᵥ F z))) (frameVolume e) :=
      (hint (hg'.mul (hV.continuous.dotProduct hF.continuous).neg)).const_mul _
    have i2 : Integrable (fun z => K * g' z) (frameVolume e) := (hint hg').const_mul K
    refine (integral_mono (hint (hg'.mul hF.continuous.norm)) (i1.add i2) fun z => ?_).trans ?_
    · by_cases hz : z ∈ tsupport g'
      · refine (mul_le_mul_of_nonneg_left (h1 z hz).2.1 (hg0 z)).trans_eq ?_
        simp only [Pi.add_apply]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      gcongr
  have h5 : s * ∫ z, g z * W z ∂frameVolume e ≤
      5 * D * (M * ∫ y, g' y ∂frameVolume e) / c ^ 2 := by
    have h5 : ∫ z, g z * W z * c ^ 2 ∂frameVolume e ≤
        ∫ z, g z * W z * (L z ⬝ᵥ V z) ∂frameVolume e := by
      refine integral_mono ((hint hgW).mul_const _) (hint (hgW.mul (hL.dotProduct hV.continuous)))
        fun z => ?_
      by_cases hz : g z = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (h1 z (hgg' z hz)).2.2 (mul_nonneg (hg1 z) (hW0 z))
    have h6 : ∫ z, g' z * ‖V z‖ ∂frameVolume e ≤ M * ∫ y, g' y ∂frameVolume e := by
      rw [← integral_const_mul]
      refine integral_mono (hint (hg'.mul hV.continuous.norm)) ((hint hg').const_mul _) fun z => ?_
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hM z) (hg0 z))
    rw [le_div_iff₀ (by positivity), mul_assoc, ← integral_mul_const]
    refine (mul_le_mul_of_nonneg_left h5 hs).trans (h3.trans ?_)
    gcongr
  have i1 : Integrable (fun z => 8 / c * -(g z * W z * (L z ⬝ᵥ F z))) (frameVolume e) :=
    (hint (hgW.mul (hL.dotProduct hF.continuous)).neg).const_mul _
  have i2 : Integrable (fun z => K * (g z * W z)) (frameVolume e) := (hint hgW).const_mul K
  have h6 := integral_mono (hint (hgW.mul hF.continuous.norm)) (i1.add i2) fun z => by
    by_cases hz : g z = 0
    · simp [hz]
    · refine (mul_le_mul_of_nonneg_left (h1 z (hgg' z hz)).1
        (mul_nonneg (hg1 z) (hW0 z))).trans_eq ?_
      simp only [Pi.add_apply]
      ring
  rw [integral_add' i1 i2, integral_const_mul, integral_const_mul, integral_neg] at h6
  refine (mul_le_mul_of_nonneg_left h6 hs).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm, mul_neg]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    gcongr
  · rw [mul_left_comm]
    gcongr

omit [T2Space Y] in
/-- The mass in a thin slab is not small, if it is large on a set. -/
private theorem le_integral_norm {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g h : Y → ℝ}
    (hg : Continuous g) (hh : Continuous h) (hg1 : ∀ y, 0 ≤ g y) {F : Y → Fin 3 → ℝ}
    (hF : Continuous F) {B : Set Y} (hB : MeasurableSet B) {k s a : ℝ}
    (h1 : ∀ y ∈ B, g y = 1 ∧ |s * (h y - a)| ≤ 1 ∧ k ≤ ‖F y‖) (hk : 0 ≤ k) :
    k / 2 * (frameVolume e).real B ≤
      ∫ y, g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * ‖F y‖ ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hW1 (z : Y) : 1 + (s * (h z - a)) ^ 2 ≠ 0 := by positivity
  have i1 : Integrable (fun y => g y * (1 + (s * (h y - a)) ^ 2)⁻¹ * ‖F y‖) (frameVolume e) :=
    ((hg.mul ((continuous_const.add ((continuous_const.mul
      (hh.sub continuous_const)).pow 2)).inv₀ hW1)).mul hF.norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h2 := setIntegral_mono_on (integrable_const (k / 2)).integrableOn i1.integrableOn hB
    fun y hy => by
      obtain ⟨h2, h3, h4⟩ := h1 y hy
      have h5 : 2⁻¹ ≤ (1 + (s * (h y - a)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [(sq_le_one_iff_abs_le_one _).2 h3])
      rw [h2, one_mul, div_eq_inv_mul]
      exact mul_le_mul h5 h4 hk (by positivity)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
  exact h2.trans (setIntegral_le_integral i1 (ae_of_all _ fun z =>
    mul_nonneg (mul_nonneg (hg1 z) (by positivity)) (norm_nonneg _)))

/-- The constants. -/
private theorem lt_of_constants {c c' c₃ C₀ D J K M : ℝ} (hc : 0 < c) (hc₃ : 0 < c₃) (hD : 0 < D)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hM : 0 ≤ M) (hc' : c' = c₃ * c ^ 2 / (4 * 320 * D))
    (h : D * J ≤ c₃ / (4 * (40 / c * (8 / c * |C₀| + K) + 5 * K * M / c ^ 2 + 1))) :
    8 / c * (5 * D * (8 / c * (C₀ * J + c') + K * J)) + K * (5 * D * (M * J) / c ^ 2) < c₃ := by
  set A := 40 / c * (8 / c * |C₀| + K) + 5 * K * M / c ^ 2
  have hA : 0 ≤ A := by positivity
  have h1 : A * (D * J) ≤ c₃ / 4 := by
    refine (mul_le_mul_of_nonneg_left h hA).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 8 / c * (5 * D * (8 / c * c')) = c₃ / 4 := by
    rw [hc']
    field_simp
    ring
  have h3 : 8 / c * (5 * D * (8 / c * (C₀ * J))) ≤ 8 / c * (5 * D * (8 / c * (|C₀| * J))) := by
    gcongr
    exact le_abs_self C₀
  have h4 : A * (D * J) = 8 / c * (5 * D * (8 / c * (|C₀| * J))) + 8 / c * (5 * D * (K * J)) +
      K * (5 * D * (M * J) / c ^ 2) := by
    simp only [A]
    field_simp
    ring
  calc _ = 8 / c * (5 * D * (8 / c * (C₀ * J))) + 8 / c * (5 * D * (8 / c * c')) +
        8 / c * (5 * D * (K * J)) + K * (5 * D * (M * J) / c ^ 2) := by ring
    _ ≤ A * (D * J) + c₃ / 4 := by linarith
    _ < c₃ := by linarith

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A function that increases along a vector. -/
private theorem exists_frameDeriv_pos {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {y₀ : Y} {b : Fin 3 → ℝ}
    (hb : b ≠ 0) : ∃ h : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      0 < (fun k => frameDeriv e k h y₀) ⬝ᵥ b := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction (𝓡 3) y₀) := inferInstance
  set φ := extChartAt (𝓡 3) y₀
  let v (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := e k y₀
  let w : EuclideanSpace ℝ (Fin 3) := ∑ k, b k • v k
  have hw : w ≠ 0 := fun h => hb <| funext <|
    Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y₀)) b h
  set ψ : Y → EuclideanSpace ℝ (Fin 3) := fun y => χ y • φ y
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ψ :=
    χ.contMDiff_smul contMDiffOn_extChartAt
  have hψφ : ψ =ᶠ[𝓝 y₀] φ := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [ψ, hy]
  have hd (k : Fin 3) : frameDeriv e k ψ y₀ = v k := by
    have h1 := mfderiv_extChartAt_self (I := 𝓡 3) (x := y₀)
    rw [frameDeriv, hψφ.mfderiv_eq, h1]
    rfl
  refine ⟨fun y => innerSL ℝ w (ψ y), (innerSL ℝ w).contMDiff.comp hψ, ?_⟩
  have h1 (k : Fin 3) : frameDeriv e k (fun y => innerSL ℝ w (ψ y)) y₀ =
      innerSL ℝ w (frameDeriv e k ψ y₀) :=
    frameDeriv_clm_apply e k (innerSL ℝ w) ((hψ y₀).mdifferentiableAt (by simp))
  have h2 : (fun k => frameDeriv e k (fun y => innerSL ℝ w (ψ y)) y₀) ⬝ᵥ b = innerSL ℝ w w := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (map_sum (innerSL ℝ w) (fun k => b k • v k) _).symm
    refine (congrArg (· * b k) ((h1 k).trans (congrArg _ (hd k)))).trans ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [h2]
  exact real_inner_self_pos.2 hw

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v)

include hE hdir hn hΩ hv

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The length of the spinor of a solution does not change fast. -/
private theorem exists_abs_frameDeriv_norm_sq_le : ∃ m, 0 < m ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x,
    IsPath (he p) (u p) (v p) 0 r (fun _ => x) → ∀ y k,
      |frameDeriv (e p) k (fun y => ‖x.2 y‖ ^ 2) y| ≤ m * √r := by
  have hb : IsSmoothFunctionFamily fun (_ : Λ) (_ : Y) => (0 : Fin 3 → ℝ) :=
    isSmoothFunctionFamily_const contMDiff_const
  obtain ⟨κ, hκ, h1⟩ := exists_gradientNorm_sq_le_add_family hE hdir hn hΩ hv hb
  obtain ⟨κ₁, hκ₁, h2⟩ := exists_norm_sq_spinor_le_sqrt_family hE hdir hn hΩ hv hb
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ =>
    (show IsSmoothFunctionFamily fun p y => imQ (v p y) from imQCLM.contMDiff.comp hv)
  refine ⟨V + κ₁ + κ * (V ^ 2 + 1), by positivity, fun p hp r hr x hx y k => ?_⟩
  have hr0 : 0 < r := by linarith
  have hs := Real.sqrt_pos.2 hr0
  have hsr := Real.sq_sqrt hr0.le
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  have h3 : |frameDeriv (e p) k (fun y => ‖x.2 y‖ ^ 2) y| ≤ _ :=
    abs_pathDeriv_norm_sq_le (he := he p) (a := fun _ => x.1) (hdir p) (hn p) hφ (some k) 0 y
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hφ.contMDiff 0).continuous
  have h4 := h2 p hp r hr _ B hx (fun _ => hB ()) 0 y
  have h5 := h1 p hp r hr x hx y
  have h6 := hvV () p hp y
  rw [norm_imQ_eq] at h6
  have h7 : v p y ⬝ᵥ v p y ≤ V ^ 2 := (Real.sqrt_le_left hV).1 h6
  have h8 : r ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have h9 : r ^ (1 / 3 : ℝ) ≤ r := by
    conv_rhs => rw [← Real.rpow_one r]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  set G := gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0 y
  refine h3.trans (le_of_mul_le_mul_right ?_ hs)
  have h10 : ‖x.2 y‖ ^ 2 * r ≤ (V + κ₁) * r := by
    have h11 := mul_le_mul_of_nonneg_left h8 hκ₁.le
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    linarith
  have h11 : G ^ 2 ≤ κ * (V ^ 2 + 1) * r := by
    refine h5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have := mul_le_mul_of_nonneg_left h7 hr0.le
    linarith
  have h12 := sq_nonneg (‖x.2 y‖ * √r - G)
  change 2 * (‖x.2 y‖ * G) * √r ≤ _
  rw [mul_assoc (V + κ₁ + _), ← sq, hsr]
  have h13 : (‖x.2 y‖ * √r) ^ 2 = ‖x.2 y‖ ^ 2 * r := by rw [mul_pow, hsr]
  linarith

/-- **Small masses are near the vacuum**, for a smooth family of structures: if the defect of a
solution has a small integral near a point, its spinor is at least as long as that of the vacuum at
the points near it, up to a small number. -/
theorem exists_cutOff_le_norm_sq_family
    (hdiv : ∀ p y, FrameHodge.codifferential (he p) (fun k y => v p y k) y = 0) {p₀ : Λ} {y₀ : Y}
    (h0 : v p₀ y₀ ≠ 0) {N : Set Y} (hN : N ∈ 𝓝 y₀) (C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : Y → ℝ) (c R : ℝ), 0 < c ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, 0 ≤ g y) ∧
      tsupport g ⊆ N ∧ ∀ᶠ q : Λ × Y in 𝓝 (p₀, y₀), q.1 ∈ Ω → ∀ r ≥ R, ∀ x,
        IsPath (he q.1) (u q.1) (v q.1) 0 r (fun _ => x) →
        ∫ y, g y * (r * (v q.1 y ⬝ᵥ (v q.1 y - spinorVector (direction (he q.1) (u q.1) y)
          (x.2 y)))) ∂frameVolume (e q.1) ≤ C₀ * ∫ y, g y ∂frameVolume (e q.1) + c →
            √(v q.1 q.2 ⬝ᵥ v q.1 q.2) ≤ ‖x.2 q.2‖ ^ 2 + δ := by
  have hb : IsSmoothFunctionFamily fun (_ : Λ) (_ : Y) => (0 : Fin 3 → ℝ) :=
    isSmoothFunctionFamily_const contMDiff_const
  obtain ⟨h, hh, hpos⟩ := exists_frameDeriv_pos (he p₀) (y₀ := y₀) h0
  have hLs : IsSmoothFunctionFamily fun p y k => frameDeriv (e p) k h y :=
    contMDiff_pi_space.2 fun k => hE.frameDeriv (isSmoothFunctionFamily_const hh) k
  set L : Λ → Y → Fin 3 → ℝ := fun p y k => frameDeriv (e p) k h y
  set w : Λ × Y → ℝ := fun q => √(v q.1 q.2 ⬝ᵥ v q.1 q.2)
  have hw : Continuous w := (hv.continuous.dotProduct hv.continuous).sqrt
  have hw0 : 0 < w (p₀, y₀) := Real.sqrt_pos.2 ((Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _).lt_of_ne' (dotProduct_self_eq_zero.not.2 h0))
  -- the field near the point
  obtain ⟨c, hc, hcw, hcL⟩ : ∃ c > 0, c < w (p₀, y₀) ∧ c * w (p₀, y₀) < L p₀ y₀ ⬝ᵥ v p₀ y₀ := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, c < w (p₀, y₀) ∧ c * w (p₀, y₀) < L p₀ y₀ ⬝ᵥ v p₀ y₀ :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hw0).and
        ((continuous_mul_const _).continuousAt.eventually_lt_const (by simpa using hpos)))
    obtain ⟨c, h2, hc⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨c, hc, h2⟩
  have h1 : ∀ᶠ q : Λ × Y in 𝓝 p₀ ×ˢ 𝓝 y₀, c < w q ∧ c * w q < L q.1 q.2 ⬝ᵥ v q.1 q.2 ∧
      |w q - w (p₀, y₀)| < δ / 16 ∧ q.2 ∈ N := by
    rw [← nhds_prod_eq]
    have hLv : Continuous fun q : Λ × Y => L q.1 q.2 ⬝ᵥ v q.1 q.2 :=
      hLs.continuous.dotProduct hv.continuous
    refine (hw.continuousAt.eventually_const_lt hcw).and
      (((continuous_const.mul hw).continuousAt.eventually_lt hLv.continuousAt hcL).and
        ((((hw.sub continuous_const).abs.tendsto' _ 0 (by simp [w])).eventually_lt_const
          (by positivity)).and
          (continuous_snd.continuousAt.eventually hN)))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  -- the constants
  obtain ⟨M₁, hM₁, hLM⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hLs
  obtain ⟨M₂, hM₂, hvM⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hv
  obtain ⟨K, ε', hK, hε', h2⟩ := exists_mul_norm_sub_spinorVector_le_family hE hdir hn hΩ hv hb
    (by positivity : 0 ≤ M₁ + M₂) hc
  obtain ⟨m, hm, h3⟩ := exists_abs_frameDeriv_norm_sq_le hE hdir hn hΩ hv
  obtain ⟨C, hC, h4⟩ := hE.exists_ball he hΩ y₀
  obtain ⟨t, ht, htm, htM⟩ : ∃ t > 0, C * m * t ≤ δ / 4 ∧ C * M₁ * t ≤ 1 := by
    have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, C * m * t < δ / 4 ∧ C * M₁ * t < 1 :=
      nhdsWithin_le_nhds (((continuous_const_mul _).continuousAt.eventually_lt_const
        (by simpa using hδ)).and ((continuous_const_mul _).continuousAt.eventually_lt_const
          (by simp)))
    obtain ⟨t, h6, ht⟩ := (h5.and self_mem_nhdsWithin).exists
    exact ⟨t, ht, h6.1.le, h6.2.le⟩
  set K' := K * (c ^ 2)⁻¹
  set c₃ := δ * t ^ 3 / (8 * C)
  have hc₃ : 0 < c₃ := by positivity
  -- the cut-offs
  obtain ⟨g, g', D, hD, hg, hg', hg1, hg'1, hg'N, hgg, hgy, h5⟩ :=
    hE.exists_cutOff he hΩ (Filter.inter_mem hQ hN)
      (ε := c₃ / (4 * (40 / c * (8 / c * |C₀| + K') + 5 * K' * M₂ / c ^ 2 + 1))) (by positivity)
  obtain ⟨t₀, ht₀, h6⟩ := h4 _ (Filter.inter_mem hgy hQ)
  refine ⟨g', c₃ * c ^ 2 / (4 * 320 * D), max 1 ((t / t₀) ^ 2), by positivity, hg',
    fun y => (hg'1 y).1, hg'N.trans inter_subset_right, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [hP.prod_mk (h6.and hQ)] with ⟨p, y⟩ ⟨hqP, hqB, hqQ⟩ hqΩ r hr x hx hI
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hs := Real.sqrt_pos.2 hr0
  have hsr := Real.sq_sqrt hr0.le
  have hts : t / √r ≤ t₀ := by
    rw [div_le_iff₀ hs, mul_comm, ← div_le_iff₀ ht₀]
    exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)
  obtain ⟨B, hB, hBm, h7⟩ := hqB (t / √r) (by positivity) hts
  obtain ⟨h8, h9⟩ := h7 p hqΩ
  by_contra! hy
  -- the curvature
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  have hx1 := (isPath_const_iff.1 hx).1.1
  obtain ⟨b, -, hxb⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hφ.contMDiff 0).continuous
  set F : Y → Fin 3 → ℝ := MonopoleFloer.starCurvature (he p) (u p) x.1
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F := contMDiff_pi_space.2 fun k =>
    (isSmoothFunctionFamily_starCurvature (hdir p) (isSmoothFunctionFamily_const hx1) k).contMDiff 0
  have hFx (z : Y) : F z = -(r • (v p z - spinorVector (direction (he p) (u p) z) (x.2 z))) :=
    funext fun k => by
      have h10 := (isPath_const_iff.1 hx).2.1 z k
      simp only [Pi.zero_apply, add_zero] at h10
      rw [show F z k = _ from h10]
      simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hFn (z : Y) : ‖F z‖ = r * ‖v p z - spinorVector (direction (he p) (u p) z) (x.2 z)‖ := by
    rw [hFx, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le]
  have h10 (z : Y) (hz : Q z) (l : Fin 3 → ℝ) (hl : ‖l‖ ≤ M₁ + M₂)
      (hlv : c * w (p, z) ≤ l ⬝ᵥ v p z) : ‖F z‖ ≤ 8 / c * -(l ⬝ᵥ F z) + K' := by
    have h11 := h2 p hqΩ r hr1 _ b hx (fun _ => hxb ()) 0 z l hl (by
      have h12 : 0 ≤ ε' * r ^ (-(1 / 3) : ℝ) := by positivity
      change c * w (p, z) - _ ≤ _
      linarith)
    rw [hFn, hFx, dotProduct_neg, neg_neg, dotProduct_smul, smul_eq_mul]
    refine h11.trans (add_le_add_right (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_)
      hK) _)
    exact (pow_le_pow_left₀ hc.le (hPQ hqP hz).1.le 2).trans
      (le_add_of_nonneg_right (by positivity))
  have h11 := mul_integral_norm_le (he p) hg hh hg'.continuous (fun y => (hg1 y).1)
    (fun y => (hg'1 y).1) hgg hD.le (h5 p hqΩ).1 hF (fun z => by
      rw [FrameHodge.codifferential, neg_eq_zero]
      exact sum_frameDeriv_starCurvature (hdir p) (hn p) hx1 z) (hv.contMDiff p) (hdiv p) hc
    (by positivity : 0 ≤ K') hs.le (h y) (fun z hz => ?_) (hvM () p hqΩ)
    (b := C₀ * ∫ y, g' y ∂frameVolume (e p) + c₃ * c ^ 2 / (4 * 320 * D))
    (le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun z => ?_)) hI)
  · have h12 : c₃ ≤ √r * (r * (δ / 4) / 2 * (frameVolume (e p)).real B) := by
      have h12 : √r ^ 3 = √r * r := by rw [pow_succ, hsr, mul_comm]
      rw [div_pow, div_le_iff₀ (by positivity), h12] at h8
      have h13 := mul_le_mul_of_nonneg_left h8 hδ.le
      simp only [c₃]
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine (h12.trans ((mul_le_mul_of_nonneg_left (le_integral_norm (he p) hg.continuous
      hh.continuous (fun y => (hg1 y).1) hF.continuous hBm (a := h y)
        (fun z hz => ⟨(hB hz).1, ?_, ?_⟩) (by positivity)) hs.le).trans h11)).not_gt
          (lt_of_constants hc hc₃ hD (integral_nonneg fun z => (hg'1 z).1) (by positivity) hM₂ rfl
            (h5 p hqΩ).2)
    · have h13 := h9 h M₁ hh (fun z k => (norm_le_pi_norm (L p z) k).trans (hLM () p hqΩ z)) z hz
      rw [abs_mul, abs_of_pos hs]
      refine (mul_le_mul_of_nonneg_left h13 hs.le).trans ((Eq.le ?_).trans htM)
      field_simp
    · have h13 := abs_le.1 (h9 _ _ ((isSmoothFunctionFamily_norm_sq hφ).contMDiff 0)
        (h3 p hqΩ r hr1 x hx) z hz)
      have h14 : C * (m * √r) * (t / √r) = C * m * t := by field_simp
      have h15 := abs_lt.1 (hPQ hqP (hB hz).2).2.2.1
      have h16 := abs_lt.1 (hPQ hqP hqQ).2.2.1
      have h17 := abs_le.1 (abs_norm_sq_sub_sqrt_le (hn p z) (x.2 z) (v p z))
      rw [h14] at h13
      rw [hFn, norm_sub_rev]
      simp only [w] at h15 h16
      refine mul_le_mul_of_nonneg_left ?_ hr0.le
      linarith [h13.2, h17.1, h15.1, h16.2]
  · obtain ⟨h12, h13, -⟩ := hPQ hqP (hg'N hz).1
    refine ⟨h10 z (hg'N hz).1 _ ((hLM () p hqΩ z).trans (le_add_of_nonneg_right hM₂)) h13.le,
      h10 z (hg'N hz).1 _ ((hvM () p hqΩ z).trans (le_add_of_nonneg_left hM₁)) ?_, ?_⟩
    · have h14 : w (p, z) ^ 2 = v p z ⬝ᵥ v p z :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      rw [← h14, sq]
      exact mul_le_mul_of_nonneg_right h12.le (Real.sqrt_nonneg _)
    · rw [sq]
      exact (mul_le_mul_of_nonneg_left h12.le hc.le).trans h13.le
  · simp only [hFx, dotProduct_neg, neg_neg, dotProduct_smul, smul_eq_mul]

end SeibergWitten.LargeField
