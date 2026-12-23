/-
Rules for uniform estimates on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Rules for uniform estimates

The norms on the product of the line with a closed three-manifold do not change under translations
along the line. So uniform estimates for the linearised Seiberg-Witten equations hold for limits of
translates, too. We also allow larger powers of the width.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.mono`: larger powers.
* `SeibergWitten.VortexSurface.IsUniformlyOnto.of_shift`: limits of translates.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a translate. -/
theorem pathDeriv_comp_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ)
    (f : ℝ → Y → W) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun s => f (c + s)) t y h =
      VortexSurface.pathDeriv e f (c + t) y h := by
  simp only [VortexSurface.pathDeriv]
  rw [deriv_comp_const_add (f := fun s => f s y)]

variable [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' m m' : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
  {χ χ' : ℝ → Y → ℝ} {A A' φ φ' : ℝ → Y → ℍ[ℝ]}

/-- Uniform estimates with a larger power. -/
theorem IsUniformlyOnto.mono (h : IsUniformlyOnto he u v m τ ρ χ A φ) {τ' : ℝ} (hτ : τ ≤ τ')
    (hρ : 1 ≤ ρ) : IsUniformlyOnto he u v m τ' ρ χ A φ := by
  have h1 : ρ ^ τ ≤ ρ ^ τ' := Real.rpow_le_rpow_of_exponent_le hρ hτ
  have h0 (f : ℝ → Y → SpinorPair) : 0 ≤ pathMean e f := Real.sqrt_nonneg _
  exact ⟨h.continuous_cutoff, h.continuous_plane, h.cutoff_mem, h.dotProduct_plane_le,
    fun F U hF hU => (h.abs_inner_le F U hF hU).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (add_nonneg (h0 _) (mul_nonneg (by positivity) (h0 _))))
        (h0 _)),
    fun V hV => (h.pathFour_sq_le V hV).trans (by
      have := h0 V
      have := h0 (pathHessian he u 1 A φ V)
      gcongr),
    fun V hV => (h.pathFour_fastVariation_le V hV).trans (by
      have := h0 V
      have := h0 (pathHessian he u 1 A φ V)
      gcongr)⟩

/-- Small variations with a larger power. -/
theorem IsSlowlySmall.mono {V : ℝ → Y → SpinorPair} (h : IsSlowlySmall he u v m τ ρ χ V) {τ' : ℝ}
    (hτ : τ ≤ τ') (hρ : 1 ≤ ρ) : IsSlowlySmall he u v m τ' ρ χ V := fun s =>
  ⟨(h s).1.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)),
    (h s).2.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))⟩

variable (he) [CompactSpace Y] {E : Type*} [NormedAddCommGroup E]

include he

/-- Translations preserve integrals. -/
theorem integral_comp_add [NormedSpace ℝ E] (c : ℝ) (f : ℝ → Y → E) :
    ∫ p : ℝ × Y, f (c + p.1) p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, f p.1 p.2 ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h : MeasurePreserving ((MeasurableEquiv.addLeft c).prodCongr (MeasurableEquiv.refl Y))
      (volume.prod (frameVolume e)) (volume.prod (frameVolume e)) :=
    (measurePreserving_add_left volume c).prod (.id _)
  exact h.integral_comp' fun p => f p.1 p.2

/-- The norm in mean square of a translate. -/
theorem pathMean_comp_add (c : ℝ) (f : ℝ → Y → E) :
    pathMean e (fun s => f (c + s)) = pathMean e f :=
  congrArg Real.sqrt (integral_comp_add he c fun t y => ‖f t y‖ ^ 2)

/-- Integrals over intervals after a translation. -/
private theorem setIntegral_comp_add (c : ℝ) (f : ℝ → Y → ℝ) (s : ℝ) :
    ∫ p in Set.Icc s (s + 1) ×ˢ (Set.univ : Set Y), f (c + p.1) p.2
        ∂(volume.prod (frameVolume e)) =
      ∫ p in Set.Icc (c + s) (c + s + 1) ×ˢ (Set.univ : Set Y), f p.1 p.2
        ∂(volume.prod (frameVolume e)) := by
  classical
  have h := integral_comp_add he c fun t y =>
    (Set.Icc (c + s) (c + s + 1) ×ˢ (Set.univ : Set Y)).indicator
      (fun p : ℝ × Y => f p.1 p.2) (t, y)
  have hm (s : ℝ) : MeasurableSet (Set.Icc s (s + 1) ×ˢ (Set.univ : Set Y)) :=
    measurableSet_Icc.prod .univ
  rw [integral_indicator (hm _)] at h
  rw [← h, ← integral_indicator (hm _)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h1 : p ∈ Set.Icc s (s + 1) ×ˢ (Set.univ : Set Y) ↔
      (c + p.1, p.2) ∈ Set.Icc (c + s) (c + s + 1) ×ˢ (Set.univ : Set Y) := by
    simp [add_assoc]
  simp only [Set.indicator_apply, h1]

/-- The norm in mean square of a translate on an interval. -/
theorem windowMean_comp_add (c : ℝ) (f : ℝ → Y → E) (s : ℝ) :
    windowMean e (fun s => f (c + s)) s = windowMean e f (c + s) :=
  congrArg Real.sqrt (setIntegral_comp_add he c (fun t y => ‖f t y‖ ^ 2) s)

/-- The norm with exponent four of a translate on an interval. -/
theorem windowFour_comp_add (c : ℝ) (f : ℝ → Y → E) (s : ℝ) :
    windowFour e (fun s => f (c + s)) s = windowFour e f (c + s) :=
  congrArg (fun x => √√x) (setIntegral_comp_add he c (fun t y => ‖f t y‖ ^ 4) s)

/-- The norm with exponent four of a translate. -/
theorem pathFour_comp_add (c : ℝ) (f : ℝ → Y → E) :
    pathFour e (fun s => f (c + s)) = pathFour e f := by
  simp only [pathFour, windowFour_comp_add he]
  rw [integral_add_left_eq_self (μ := volume) (fun s => windowFour e f s ^ 2) c]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The linearised equations of a translate. -/
private theorem pathHessian_shift {R c : ℝ}
    (H : ∀ t, |t| ≤ R → A (c + t) = A' t ∧ φ (c + t) = φ' t) {F : ℝ → Y → SpinorPair}
    (hF : ∀ t y, R < |t| → F t y = 0) (s t : ℝ) (y : Y) :
    pathHessian he u s A φ (fun t => F (-c + t)) (c + t) y = pathHessian he u s A' φ' F t y := by
  have h1 (h : ℍ[ℝ]) : VortexSurface.pathDeriv e (fun t => F (-c + t)) (c + t) y h =
      VortexSurface.pathDeriv e F t y h := by
    rw [pathDeriv_comp_add, neg_add_cancel_left]
  simp only [pathHessian, h1, neg_add_cancel_left]
  by_cases ht : |t| ≤ R
  · rw [(H t ht).1, (H t ht).2]
  · rw [hF t y (not_le.1 ht)]
    simp [fieldTerm]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- Translates of test fields. -/
theorem IsTestField.comp_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W}
    (hF : IsTestField Set.univ F) (c : ℝ) : IsTestField Set.univ fun t => F (c + t) := by
  let T : ℝ × Y ≃ₜ ℝ × Y := (Homeomorph.addLeft c).prodCongr (.refl Y)
  exact ⟨hF.1.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd),
    hF.2.1.comp_homeomorph T, Set.subset_univ _⟩

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- Test fields vanish at late times. -/
theorem IsTestField.exists_forall_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set (ℝ × Y)} {F : ℝ → Y → W} (hF : IsTestField Ω F) :
    ∃ R, ∀ t y, R < |t| → F t y = 0 := by
  obtain ⟨R, hR⟩ := (hF.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
  refine ⟨R, fun t y ht => ?_⟩
  by_contra h
  exact ht.not_ge (hR t ⟨(t, y), subset_tsupport _ h, rfl⟩)

/-- **Uniform estimates for limits of translates.** -/
theorem IsUniformlyOnto.of_shift (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hχ : Continuous fun p : ℝ × Y => χ' p.1 p.2) (hm : Continuous fun p : ℝ × Y => m' p.1 p.2)
    (H : ∀ R : ℝ, ∃ c, ∀ t, |t| ≤ R → v (c + t) = v' t ∧ m (c + t) = m' t ∧ χ (c + t) = χ' t ∧
      A (c + t) = A' t ∧ φ (c + t) = φ' t) : IsUniformlyOnto he u v' m' τ ρ χ' A' φ' := by
  have hmean {G G' : ℝ → Y → SpinorPair} (c : ℝ) (h : ∀ t y, G (c + t) y = G' t y) :
      pathMean e G = pathMean e G' := by
    rw [← pathMean_comp_add he c]
    exact congrArg (pathMean e) (funext fun t => funext (h t))
  have hfour {G G' : ℝ → Y → SpinorPair} (c : ℝ) (h : ∀ t y, G (c + t) y = G' t y) :
      pathFour e G = pathFour e G' := by
    rw [← pathFour_comp_add he c]
    exact congrArg (pathFour e) (funext fun t => funext (h t))
  refine ⟨hχ, hm, fun t y => ?_, fun t y => ?_, fun F U hF hU => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · obtain ⟨c, hc⟩ := H |t|
    rw [← (hc t le_rfl).2.2.1]
    exact h.cutoff_mem _ _
  · obtain ⟨c, hc⟩ := H |t|
    rw [← (hc t le_rfl).2.1]
    exact h.dotProduct_plane_le _ _
  · obtain ⟨R, hR⟩ := hF.exists_forall_eq_zero
    obtain ⟨R', hR'⟩ := hU.exists_forall_eq_zero
    obtain ⟨c, hc⟩ := H (max R R')
    have h1 := h.abs_inner_le _ _ (hF.comp_add (-c)) (hU.comp_add (-c))
    rw [integral_comp_add he (-c) fun t y => ⟪F t y, U t y⟫, pathMean_comp_add he (-c) F,
      hmean c (pathHessian_shift he (fun t ht => (hc t ht).2.2.2)
        (fun t y ht => hR' t y ((le_max_right _ _).trans_lt ht)) (-1))] at h1
    rwa [hmean (G' := fun t y => χ' t y • slowValue (v' t y) (m' t y) (direction he u y) (F t y)) c
      fun t y => ?_] at h1
    simp only [neg_add_cancel_left]
    by_cases ht : |t| ≤ max R R'
    · rw [(hc t ht).1, (hc t ht).2.1, (hc t ht).2.2.1]
    · rw [hR t y ((le_max_left _ _).trans_lt (not_le.1 ht))]
      simp [slowValue, betaPart, Prod.mk_zero_zero]
  · obtain ⟨R, hR⟩ := hV.exists_forall_eq_zero
    obtain ⟨c, hc⟩ := H R
    have h1 := h.pathFour_sq_le _ (hV.comp_add (-c))
    rwa [pathFour_comp_add he (-c) V, pathMean_comp_add he (-c) V,
      hmean c (pathHessian_shift he (fun t ht => (hc t ht).2.2.2) hR 1)] at h1
  · obtain ⟨R, hR⟩ := hV.exists_forall_eq_zero
    obtain ⟨c, hc⟩ := H R
    have h1 := h.pathFour_fastVariation_le _ (hV.comp_add (-c))
    rw [pathMean_comp_add he (-c) V,
      hmean c (pathHessian_shift he (fun t ht => (hc t ht).2.2.2) hR 1)] at h1
    rwa [hfour (G' := fastVariation he u v' m' χ' V) c fun t y => ?_] at h1
    simp only [fastVariation, neg_add_cancel_left]
    by_cases ht : |t| ≤ R
    · rw [(hc t ht).1, (hc t ht).2.1, (hc t ht).2.2.1]
    · rw [hR t y (not_le.1 ht)]
      simp [slowPart, alphaPart, Prod.mk_zero_zero]

end SeibergWitten.VortexSurface
