/-
The flux of the curvature of solutions through small one-forms.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureMass
import Canon.Lemmas.SeibergWitten.MovingPath.FlowMass
import Canon.Lemmas.SeibergWitten.MovingPath.MassInTime
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux

/-!
# The flux of the curvature through small one-forms

We consider solutions for large multiples of a moving field whose energies in unit intervals of time
are at most a multiple of the strength. Where the field is not small, the mean of their curvature in
such an interval is bounded. So its flux through small one-forms that live for a unit of time is
small.

## Main results

* `SeibergWitten.MovingPath.exists_forall_setLIntegral_enorm_starCurvature_le`: the mean.
* `SeibergWitten.MovingPath.exists_forall_abs_curvatureFlux_le`: the flux.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {K K' : Set Y} (D E : ℝ) {c : ℝ}

include hdir hn

/-- **The mean of the curvature** in unit intervals of time is bounded where the field is not small,
if the mass of the solution is bounded there. -/
theorem exists_forall_setLIntegral_enorm_starCurvature_le (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ {F : ℝ → Y → Fin 3 → ℝ} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}, C ≤ r →
      IsSmoothFunctionFamily F →
      (∀ t y, derivSize e 3 F t y ≤ D ∧ (y ∈ K' → c ≤ F t y ⬝ᵥ F t y)) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      (∀ s, ∫ p in Icc (s - 1) (s + 2) ×ˢ K',
        |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume e)) ≤ E) →
      (∀ R, ∫ p in Icc (-R) R ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r) →
      ∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ K, ‖starCurvature he u (z p.1).1 p.2‖ₑ
        ∂(volume.prod (frameVolume e)) ≤ .ofReal C := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D', hD'⟩ := exists_isFieldAt he (Real.sqrt_pos.2 hc) D
  obtain ⟨C, hC, h1⟩ := MovingPath.exists_setIntegral_norm_starCurvature_le (he := he) (u := u) hdir
    hn D' |E| hK hK' hKK'
  refine ⟨C, by linarith, fun {F r z} h4 hFs hF hz h2 h3 s => ?_⟩
  have hr1 : 1 ≤ r := hC.trans h4
  have hr0 : 0 < r := by linarith
  obtain ⟨l, v, hlv, h5⟩ := hD' F hFs
  have h6 (t : ℝ) (y : Y) (hy : y ∈ K') := h5 t y (Real.sqrt_le_sqrt ((hF t y).2 hy))
  have h7 (t : ℝ) (y : Y) : IsPathAt he u l v r (scaledPath r z) t y :=
    isPathAt_of_timeDeriv_eq (w := fun t => r • F t) hr0 hz.1
      (fun t => hz.2 t trivial) (.of_forall fun q => by
        rw [mul_smul, (hlv q.1 q.2).2]; rfl)
  have hB : Continuous fun p : ℝ × Y => starCurvature he u (z p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he)
      (a := fun t => (z t).1) hdir hz.1.1 k).continuous
  rw [← ofReal_integral_norm_eq_lintegral_enorm
    (hB.continuousOn.integrableOn_compact (isCompact_Icc.prod hK))]
  refine ENNReal.ofReal_le_ofReal (h1 l v r _ h4
    (fun t y hy => ⟨(h6 t y hy).2 (hF t y).1, h7 t y⟩) s ?_ ?_)
  · have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1.1
    have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.1.2
    have h8 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
      continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply ha k).deriv.continuous.pow 2
    have h9 := h8.add (hφ.deriv.continuous.norm.pow 2)
    have hI (R : ℝ) : IsCompact (Icc (-R) R ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
    have h10 : Icc (s - 1) (s + 2) ×ˢ K' ⊆ Icc (-(|s| + 2)) (|s| + 2) ×ˢ univ :=
      prod_mono (Icc_subset_Icc (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))
        (subset_univ _)
    refine (setIntegral_mono_set (h8.continuousOn.integrableOn_compact (hI (|s| + 2)))
      (.of_forall fun p => Finset.sum_nonneg fun k _ => sq_nonneg _) h10.eventuallyLE).trans
        ((setIntegral_mono (h8.continuousOn.integrableOn_compact (hI _))
          (h9.continuousOn.integrableOn_compact (hI _)) fun p =>
            le_add_of_nonneg_right (sq_nonneg _)).trans ((h3 _).trans ?_))
    exact (mul_le_mul_of_nonneg_right (le_abs_self E) hr0.le).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 two_ne_zero) (abs_nonneg E))
  · refine (setIntegral_congr_fun (measurableSet_Icc.prod hK'.measurableSet)
      fun p hp => ?_).trans_le ((h2 s).trans (le_abs_self E))
    have h8 : ‖(√r)⁻¹ • (z p.1).2 p.2‖ ^ 2 = ‖(z p.1).2 p.2‖ ^ 2 / r := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hr0.le, inv_mul_eq_div]
    change r * |l p.1 p.2 - ‖(√r)⁻¹ • (z p.1).2 p.2‖ ^ 2| = _
    rw [h8, (h6 p.1 p.2 hp.2).1, ← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0, mul_sub,
      mul_div_cancel₀ _ hr0.ne']

/-- **The flux of the curvature** of a solution through one-forms that live for a unit of time,
where the field is not small, is at most a multiple of their size. -/
theorem exists_forall_abs_curvatureFlux_le [Nonempty Y] (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ {F : ℝ → Y → Fin 3 → ℝ} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}, C ≤ r →
      IsSmoothFunctionFamily F →
      (∀ t y, derivSize e 3 F t y ≤ D ∧ (y ∈ K' → c ≤ F t y ⬝ᵥ F t y)) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
      (∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ E * r) →
      ∀ {W : ℝ → Y → Fin 3 → ℝ} {s η : ℝ}, (∀ t y, ‖W t y‖ ≤ η) →
        (∀ t y, W t y ≠ 0 → t ∈ Icc s (s + 1) ∧ y ∈ K) → |curvatureFlux he u W z| ≤ C * η := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨L, hL, hKL, hLK'⟩ := exists_compact_between hK isOpen_interior hKK'
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_mass_le (he := he) hdir hn D E hc hL hK' hLK'
  obtain ⟨C₂, hC₂, h2⟩ := exists_forall_setLIntegral_enorm_starCurvature_le (he := he) hdir hn D
    (max C₁ E) hK hL hKL hc
  refine ⟨max C₁ (3 * C₂), by positivity, fun {F r z} hr hFs hF hz hv hE W s η hW hWK => ?_⟩
  have hr1 := (le_max_left _ _).trans hr
  have hr2 : C₂ ≤ r := by linarith [(le_max_right _ _).trans hr]
  have h3 := h2 hr2 hFs (fun t y => ⟨(hF t y).1, fun h => (hF t y).2 (interior_subset (hLK' h))⟩) hz
    (fun s => (h1 hr1 hFs hF hz hE s).trans (le_max_left _ _)) (fun R => ?_) s
  · have h0 : 0 ≤ η := (norm_nonneg _).trans (hW 0 (Classical.arbitrary Y))
    have hB : Continuous fun p : ℝ × Y => starCurvature he u (z p.1).1 p.2 :=
      continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he)
        (a := fun t => (z t).1) hdir hz.1.1 k).continuous
    have h4 : ‖curvatureFlux he u W z‖ₑ ≤ .ofReal (3 * η) * .ofReal C₂ := by
      refine ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t =>
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono
          (g := fun y => (Icc s (s + 1) ×ˢ K).indicator (fun p : ℝ × Y =>
            .ofReal (3 * η) * ‖starCurvature he u (z p.1).1 p.2‖ₑ) (t, y)) fun y => ?_))).trans ?_
      · by_cases h : W t y = 0
        · simp [h]
        · beta_reduce
          rw [indicator_of_mem (show (t, y) ∈ Icc s (s + 1) ×ˢ K from hWK t y h), ← ofReal_norm,
            ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((abs_dotProduct_le _ _).trans ?_)
          rw [mul_assoc]
          gcongr
          exact hW t y
      · rw [← lintegral_prod _ ((hB.measurable.enorm.const_mul _).indicator
          (measurableSet_Icc.prod hK.measurableSet)).aemeasurable,
          lintegral_indicator (measurableSet_Icc.prod hK.measurableSet),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    refine h4.trans ?_
    rw [mul_right_comm]
    gcongr
    exact le_max_right _ _
  · have h4 : E * r ≤ max C₁ E * r := mul_le_mul_of_nonneg_right (le_max_right _ _) (hC₂.trans hr2)
    rcases le_or_gt (-R) R with h | h
    · exact (setIntegral_velocity he hz.1 h).trans_le ((hv _ _ h).trans h4)
    · rw [Icc_eq_empty h.not_ge, empty_prod, setIntegral_empty]
      have := hC₂.trans hr2
      positivity

end SeibergWitten.MovingPath
