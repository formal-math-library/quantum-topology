/-
Test fields over a part of a three-manifold near a line of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatIntegral
import Canon.Lemmas.SeibergWitten.ZeroLine.NearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionHessian

/-!
# Test fields near a line of zeros

In the coordinates of a flat region a test field is a pair of functions on the product of two
complex planes: its slow and its fast part. If the fields are near the solutions on the planes
across a line of zeros, then the estimates for the linearised equations hold for this pair.

## Main results

* `SeibergWitten.ZeroLine.integral_integral_mono`: double integrals of larger functions.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pair_le`: the pair of functions and its estimates.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- Double integrals of larger functions. -/
theorem integral_integral_mono {f g : ℂ → ℂ → ℝ} (hg : Integrable fun p : ℂ × ℂ => g p.1 p.2)
    (h0 : ∀ b z, 0 ≤ f b z) (h : ∀ b z, f b z ≤ g b z) :
    ∫ b, ∫ z, f b z ≤ ∫ b, ∫ z, g b z := by
  refine integral_mono_of_nonneg (.of_forall fun b => integral_nonneg (h0 b))
    hg.integral_prod_left ?_
  filter_upwards [hg.prod_right_ae] with b hb
  exact integral_mono_of_nonneg (.of_forall (h0 b)) hb (.of_forall (h b))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- Test fields near the solutions on the planes, in terms of slow and fast parts. -/
theorem IsNearSlices.exists_pair_le {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {W : ℝ → Y → SpinorPair}, IsTestField {q | q.2 ∈ f '' D} W →
      ∃ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (S E : ℂ → ℂ → ℝ),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) ∧
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) ∧
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) ∧
        (∀ b z : ℂ, (b.im, z) ∉ D → x b z = 0 ∧ y b z = 0) ∧ (∀ b z : ℂ, (b.im, z) ∈ D →
          ‖slowHalf s v (-v) n (W (s * b.re) (f (b.im, z)))‖ = ‖x b z‖ ∧
          ‖W (s * b.re) (f (b.im, z)) - slowHalf s v (-v) n (W (s * b.re) (f (b.im, z)))‖ =
            ‖y b z‖) ∧
        Integrable (fun p : ℂ × ℂ => S p.1 p.2) ∧ Integrable (fun p : ℂ × ℂ => E p.1 p.2) ∧
        (∀ b z, 0 ≤ S b z) ∧ (∀ b z, ‖fderiv ℝ (fun b => x b z) b‖ ^ 2 ≤ E b z ∧
          ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 ≤ E b z ∧ ‖fderiv ℝ (y b) z‖ ^ 2 ≤ E b z ∧
          ‖betaSection μ (g b.im) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤ E b z) ∧
        Integrable (fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2) ∧
        ∫ b, ∫ z, ‖x b z‖ ^ 2 ≤ pathMean e W ^ 2 ∧
        ∫ b, ∫ z, S b z = pathMean e (pathHessian he u s A φ W) ^ 2 ∧
        ∫ b, ∫ z, E b z ≤ C * pathMean e (pathHessian he u s A φ W) ^ 2 ∧
        ∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2 ≤ C * ∫ b, ∫ z, (S b z +
          (1 + fieldSize (c b.im) μ z) * ‖x b z‖ ^ 2) := by
  obtain ⟨ε, C, hε, hC, h2⟩ := exists_integral_le_baseHessian hκ
  refine ⟨ε / 6, C, by positivity, hC,
    fun {e he u v m n w D f μ c g A φ} hN hn hA hφ s hs W hW => ?_⟩
  have hf := hN.isFlatRegion
  obtain ⟨x, y, S, hx, hy, hxc, hyc, hS, hSb, h0, hD⟩ := hN.exists_pair_hessian hn hs hA hφ hW
  have hcb : ContDiff ℝ ∞ fun b : ℂ => c b.im := hN.contDiff.comp imCLM.contDiff
  have hg (b : ℂ) : IsPotential κ (c b.im) μ (g b.im) := hN.isPotential b.im
  have hcd (b : ℂ) : ‖fderiv ℝ (fun b : ℂ => c b.im) b‖ ≤ ε * ‖μ‖ := by
    have k1 := ((hN.contDiff.differentiable (by simp) b.im).hasDerivAt.comp_hasFDerivAt b
      imCLM.hasFDerivAt).fderiv
    refine (congrArg norm k1).trans_le ((norm_smul _ _).trans_le ?_)
    rw [imCLM_norm, mul_one]
    exact (hN.abs_deriv_le b.im).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [mul_div_cancel₀ ε (by norm_num : (6 : ℝ) ≠ 0)] at hSb
  obtain ⟨i1, i2⟩ := h2 hN.rate_ne_zero hcb hcd hg x y S hx hy hxc hyc hS hSb
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- square means in the coordinates
  have key {V : ℝ → Y → SpinorPair} (hV : IsTestField {q | q.2 ∈ f '' D} V) :
      ∃ P : ℂ × ℂ → SpinorPair, Integrable (fun p => ‖P p‖ ^ 2) ∧
      ∫ b, ∫ z, ‖P (b, z)‖ ^ 2 = pathMean e V ^ 2 ∧
      (∀ b z : ℂ, (b.im, z) ∈ D → P (b, z) = V (s * b.re) (f (b.im, z))) ∧
        ∀ b z : ℂ, (b.im, z) ∉ D → P (b, z) = 0 := by
    obtain ⟨P, hP, hPc, hP1, hP0⟩ := hf.exists_pull he hN.injOn hss hV
    refine ⟨P, integrable_norm_sq hP.continuous hPc, ?_, hP1,
      fun b z hb => (hP0 b z hb).self_of_nhds⟩
    rw [hf.pathMean_sq_eq he hN.injOn hV.1.continuous hV.2.1 (fun t y hy =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => V p.1 p.2) (x := (t, y))
        fun h => hy (hV.2.2 h)) hs]
    refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun z => ?_))
    by_cases hb : (b.im, z) ∈ D
    · simp only [indicator_of_mem hb, hP1 b z hb]
    · simp only [indicator_of_notMem hb, (hP0 b z hb).self_of_nhds, Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero]
  obtain ⟨P, hPi, hP2, hP1, hP0⟩ := key (hf.isTestField_pathHessian hn hN.direction_eq hA hφ s hW)
  obtain ⟨G, hGi, hG2, hG1, hG0⟩ := key hW
  have hSP (b z : ℂ) : ‖P (b, z)‖ ^ 2 = ‖S b z‖ ^ 2 := by
    by_cases hb : (b.im, z) ∈ D
    · rw [hP1 b z hb, (hD b z hb).2.2]
    · rw [hP0 b z hb, (h0 b z hb).2.2, norm_zero, norm_zero]
  have hxG (b z : ℂ) : ‖x b z‖ ^ 2 ≤ ‖G (b, z)‖ ^ 2 := by
    by_cases hb : (b.im, z) ∈ D
    · rw [hG1 b z hb, ← (hD b z hb).1]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_slowHalf_le hf.dotProduct_line.le
        (by simp [hf.dotProduct_line]) hN.isFlatFrame.spinorDirection.le s _) 2
    · rw [(h0 b z hb).1, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  simp only [hSP] at hP2 hPi
  have i3 := i2 (fun _ => 1) 1 contDiff_const (by simp) (by simp)
  simp only [one_pow, one_mul] at i3
  refine ⟨x, y, fun b z => ‖S b z‖ ^ 2, _, hx, hy, hxc, hyc,
    fun b z hb => ⟨(h0 b z hb).1, (h0 b z hb).2.1⟩,
    fun b z hb => ⟨(hD b z hb).1, (hD b z hb).2.1⟩, hPi,
    integrable_norm_sq_terms hκ hN.rate_ne_zero hcb hg hx hy hxc hyc, fun b z => sq_nonneg _,
    fun b z => ?_, integrable_norm_sq hx.continuous hxc,
    (integral_integral_mono hGi (fun _ _ => sq_nonneg _) hxG).trans_eq hG2, hP2, hP2 ▸ i1, i3⟩
  have k1 : 0 ≤ fieldSize (c b.im) μ z * ‖y b z‖ ^ 2 := by
    unfold fieldSize
    positivity
  have k2 : 0 ≤ ‖betaSection μ (g b.im) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) := by positivity
  have k3 := sq_nonneg ‖fderiv ℝ (fun b => x b z) b‖
  have k4 := sq_nonneg ‖fderiv ℝ (fun b => y b z) b‖
  have k5 := sq_nonneg ‖fderiv ℝ (y b) z‖
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end SeibergWitten.ZeroLine
