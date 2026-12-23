/-
The linearised Seiberg-Witten equations near a line of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatIntegral
import Canon.Lemmas.SeibergWitten.ZeroLine.NearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionHessian
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionIntegral

/-!
# The linearised equations near a line of zeros

Near a line of zeros of the perturbation a solution of the Seiberg-Witten equations is near the
solutions of `ZeroLine.Basic` on the planes across the line. At such a field the linearised
equations and their formal adjoint are invertible, and the bound grows where the part `β` of the
solutions is small.

## Main result

* `SeibergWitten.ZeroLine.IsNearSlices.exists_pathMean_le`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The linearised equations near a line of zeros are invertible.** -/
theorem IsNearSlices.exists_pathMean_le {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ B : Y → ℝ, Continuous B → (∀ p ∈ D, |B (f p)| ≤ ‖betaSection μ (g p.1) p.2‖) →
        ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ V : ℝ → Y → SpinorPair,
          IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V →
            pathMean e (fun t y => B y • V t y) ≤ C * pathMean e (pathHessian he u s A φ V) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_le_baseHessian hκ
  refine ⟨ε / 6, √(2 * C), by positivity, by positivity, fun {e he u v m n w D f μ c g A φ}
    hN hu hA hφ B hB hBβ s hs V hV => ?_⟩
  obtain ⟨x, y, S, hx, hy, hxc, hyc, hS, hSb, h0, hxy⟩ := hN.exists_pair_hessian hu hs hA hφ hV
  have hf := hN.isFlatRegion
  have hcs : ContDiff ℝ ∞ fun b : ℂ => c b.im := hN.contDiff.comp imCLM.contDiff
  have hd (b : ℂ) : ‖fderiv ℝ (fun b : ℂ => c b.im) b‖ ≤ ε * ‖μ‖ := by
    have h1 : HasFDerivAt (fun b : ℂ => c b.im) (deriv c b.im • imCLM) b :=
      (hN.contDiff.differentiable (by simp) b.im).hasDerivAt.comp_hasFDerivAt b imCLM.hasFDerivAt
    rw [h1.fderiv, norm_smul, imCLM_norm, mul_one]
    exact (hN.abs_deriv_le b.im).trans (by gcongr; linarith)
  have hH := hf.isTestField_pathHessian hu hN.direction_eq hA hφ s hV
  have h1 := (h hN.rate_ne_zero hcs hd (fun b => hN.isPotential b.im) x y S hx hy hxc hyc hS
    fun b z => (hSb b z).trans_eq (by ring)).1
  have h2 : pathMean e (pathHessian he u s A φ V) ^ 2 = ∫ b, ∫ z, ‖S b z‖ ^ 2 := by
    rw [hf.pathMean_sq_eq he hN.injOn hH.1.continuous hH.2.1 (fun t y hy => ?_) hs]
    · refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun z => ?_))
      by_cases hp : (b.im, z) ∈ D
      · simp only [indicator_of_mem hp, (hxy b z hp).2.2]
      · simp only [indicator_of_notMem hp, (h0 b z hp).2.2]
        simp
    · exact image_eq_zero_of_notMem_tsupport (x := (t, y))
        (f := fun q : ℝ × Y => pathHessian he u s A φ V q.1 q.2) fun h => hy (hH.2.2 h)
  have hT := integrable_norm_sq_terms hκ hN.rate_ne_zero hcs (fun b => hN.isPotential b.im) hx hy
    hxc hyc
  have h3 : pathMean e (fun t y => B y • V t y) ^ 2 ≤
      2 * ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
        ‖fderiv ℝ (y b) z‖ ^ 2 + ‖betaSection μ (g b.im) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
        fieldSize (c b.im) μ z * ‖y b z‖ ^ 2) := by
    rw [hf.pathMean_sq_eq he hN.injOn (F := fun t y => B y • V t y)
      ((hB.comp continuous_snd).smul hV.1.continuous)
      (hV.2.1.mono fun q hq hq' => hq (by simp [show V q.1 q.2 = 0 from hq']))
      (fun t y hy => ?_) hs, ← integral_const_mul]
    · refine integral_mono_of_nonneg (.of_forall fun b => integral_nonneg fun z =>
        indicator_nonneg (fun _ _ => sq_nonneg _) _) (hT.integral_prod_left.const_mul 2) ?_
      filter_upwards [hT.prod_right_ae] with b hb
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z =>
        indicator_nonneg (fun _ _ => sq_nonneg _) _) (hb.const_mul 2) (.of_forall fun z => ?_)
      have h0 : 0 ≤ fieldSize (c b.im) μ z := by unfold fieldSize; positivity
      by_cases hp : (b.im, z) ∈ D
      · obtain ⟨h1, h2, -⟩ := hxy b z hp
        have h3 := norm_add_le (slowHalf s v (-v) n (V (s * b.re) (f (b.im, z))))
          (V (s * b.re) (f (b.im, z)) - slowHalf s v (-v) n (V (s * b.re) (f (b.im, z))))
        rw [add_sub_cancel, h1, h2] at h3
        refine (indicator_of_mem hp _).trans_le ?_
        rw [norm_smul]
        refine (pow_le_pow_left₀ (by positivity) (mul_le_mul (hBβ _ hp) h3 (norm_nonneg _)
          (norm_nonneg _)) 2).trans ?_
        rw [mul_pow]
        have h4 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖x b z‖) (b := ‖y b z‖))
          (sq_nonneg ‖betaSection μ (g b.im) z‖)
        have h5 := mul_nonneg h0 (sq_nonneg ‖y b z‖)
        refine h4.trans ?_
        linarith [sq_nonneg ‖fderiv ℝ (fun b => x b z) b‖, sq_nonneg ‖fderiv ℝ (fun b => y b z) b‖,
          sq_nonneg ‖fderiv ℝ (y b) z‖]
      · exact (indicator_of_notMem hp _).trans_le (by positivity)
    · rw [show V t y = 0 from image_eq_zero_of_notMem_tsupport (x := (t, y))
        (f := fun q : ℝ × Y => V q.1 q.2) fun h => hy (hV.2.2 h), smul_zero]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (pathMean_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), h2, mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)

end SeibergWitten.ZeroLine
