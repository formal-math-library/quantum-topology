/-
Solutions with a large perturbation are thick near times of bounded energy.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SlabMass
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions near times of bounded energy

If the integrals of the curvature over pieces of length one are bounded along a sequence of
solutions and times, up to the roots of the masses, then the zeros of these solutions are thick
curves near these times.

## Main results

* `SeibergWitten.LargeField.isThickFormAt_of_abs_integral_le`: this statement.
* `SeibergWitten.LargeField.exists_neg_le_integral`: the masses are bounded below.
* `SeibergWitten.LargeField.isThickFormAt_of_forall_abs_le`: the case of bounded integrals over the
  slices.
-/

open EmbeddedContact Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hb in
/-- The mass is bounded below. -/
theorem exists_neg_le_integral (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s, -C ≤ ∫ t in (s - 1)..(s + 2), ∫ y,
        r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e := by
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  have := isFiniteMeasure_frameVolume he
  let V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨κ + 3 * (κ * V), by positivity, fun r hr z B hz hB s => ?_⟩
  have hr : κ ≤ r := le_trans (le_add_of_nonneg_right (by positivity)) hr
  have h4 : Continuous fun p : ℝ × Y => r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2) :=
    continuous_const.mul (continuous_const.sub (ContMDiff.continuous
      (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth))))
  have h5 (t : ℝ) : -(κ * V) ≤ ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e := by
    have h5 := integral_mono (μ := frameVolume e) (f := fun _ => -κ) (integrable_const _)
      ((h4.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun y => ?_
    · simpa [V, mul_comm] using h5
    · have h6 := (mul_nonneg (hκ.le.trans hr) (sq_nonneg _)).trans (h₁ r hr z B hz hB t y)
      have h7 := mul_nonneg (hκ.le.trans hr) ((mul_nonneg_iff_right_nonneg_of_pos hκ).1 h6)
      rw [mul_add, mul_div_cancel₀ _ (hκ.trans_le hr).ne'] at h7
      simp only [Function.comp_apply]
      exact neg_le_iff_add_nonneg.2 h7
  have h6 := intervalIntegral.integral_mono (μ := volume) (show s - 1 ≤ s + 2 from
      le_add_of_le_of_nonneg (sub_le_self _ zero_le_one) zero_le_two)
    intervalIntegrable_const
    ((MonopoleFloer.continuous_integral_frameVolume he h4).intervalIntegrable _ _) h5
  rw [intervalIntegral.integral_const, smul_eq_mul] at h6
  linarith

end

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
  [MeasurableSpace Y] [BorelSpace Y]
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsPath he u v b (r n) (z n))
  (hB : ∀ n, ∃ B, ∀ t y, ‖(z n t).2 y‖ ≤ B ∧
    gradientNorm he u (fun t => (z n t).1) (fun t => (z n t).2) t y ≤ B)
  {D : ℝ} (hD : ∀ n s, ∫ t in s..(s + 1), ∫ y,
    (‖imQ fun k => deriv (fun s => (z n s).1 y k) t‖ ^ 2 +
      r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r n)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsWindingForm he u v (z n) (τ n))

include hdir hn hb hb0 hr hz hB hD hτ in
/-- **Solutions with bounded energy** near a sequence of times have thick zeros there. -/
theorem isThickFormAt_of_abs_integral_le (hα : IsReebFrame o he α v) {a : ℕ → ℝ} {Λ : ℝ}
    (h : ∀ᶠ n in atTop, |∫ t in a n..(a n + 1), ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
      MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e| ≤
        Λ * √(Λ + ∫ t in (a n - 1)..(a n + 2), ∫ y,
          r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2) ∂frameVolume e)) (x : ℝ × Y) :
    IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ a x := by
  obtain ⟨C, hC, h1⟩ := exists_integral_le_of_energy (he := he) hdir hn hα.contMDiff
    hα.dotProduct_self hb hα.codifferential_eq_zero hb0 (contMDiff_pi_space.2 hα.contMDiff_apply)
    hα.dotProduct_eq_one D Λ
  refine isThickFormAt_of_integral_le hdir hn hb hr hz hB hD hτ hα (fun R =>
    ⟨C * (1 + |R|) ^ 4, ?_⟩) x
  filter_upwards [h, hr.eventually_ge_atTop C] with n h2 h3 s hs
  obtain ⟨B, hB⟩ := hB n
  refine (h1 (r n) h3 (z n) B (hz n) (fun t y => (hB t y).1) (hD n) (a n) h2 (a n + s)).trans ?_
  rw [add_sub_cancel_left]
  have h4 : |s| ≤ |R| := (abs_le.2 hs).trans (le_abs_self R)
  gcongr

include hdir hn hb hb0 hr hz hB hD hτ in
/-- **Solutions with slices of bounded energy** near a sequence of times have thick zeros there. -/
theorem isThickFormAt_of_forall_abs_le (hα : IsReebFrame o he α v) {a : ℕ → ℝ} {Λ : ℝ}
    (h : ∀ᶠ n in atTop, ∀ t ∈ Icc (a n) (a n + 1), |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
      MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e| ≤ Λ) (x : ℝ × Y) :
    IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ a x := by
  obtain ⟨κ, hκ, h₁⟩ := exists_neg_le_integral (he := he) hdir hn hb hα.contMDiff
    hα.dotProduct_self
  refine isThickFormAt_of_abs_integral_le hdir hn hb hb0 hr hz hB hD hτ hα (Λ := |Λ| + κ + 1) ?_ x
  filter_upwards [h, hr.eventually_ge_atTop κ] with n h2 h3
  obtain ⟨B, hB⟩ := hB n
  have h6 := h₁ (r n) h3 (z n) B (hz n) (fun t y => (hB t y).1) (a n)
  have h7 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => ∫ y,
    (fun k => α y fun _ => e k y) ⬝ᵥ MonopoleFloer.starCurvature he u (z n t).1 y ∂frameVolume e)
    (a := a n) (b := a n + 1) (C := Λ) fun t ht => h2 t
      (Ioc_subset_Icc_self (uIoc_of_le (le_add_of_nonneg_right zero_le_one : a n ≤ a n + 1) ▸ ht))
  rw [add_sub_cancel_left, abs_one, mul_one] at h7
  refine h7.trans ((le_abs_self Λ).trans ?_)
  refine le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right hκ.le) zero_le_one)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 ?_))
  linarith [abs_nonneg Λ]

end SeibergWitten.LargeField
