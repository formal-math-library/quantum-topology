/-
The linearised Seiberg-Witten equations as operators on paths, after gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Linearised equations after gauge transformations

A path of pairs can be turned by a gauge transformation that depends on the time. This changes
neither the estimates for the linearised equations nor the operators on square integrable paths, if
the coordinates of the variations are turned as well.

## Main results

* `SeibergWitten.VortexSurface.exists_pathMean_le_turn`: **estimates** after a gauge transformation.
* `SeibergWitten.VortexSurface.IsPairOperator.of_gaugeField`,
  `SeibergWitten.VortexSurface.IsPairOperator.of_turnVariation`: **operators** after a gauge
  transformation.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Products of changes of gauge. -/
theorem gaugePair_gaugePair (hu0 : ∀ y, u y ≠ 0) (y : Y) (a b : ℂ) (V : SpinorPair) :
    gaugePair (direction he u y) a (gaugePair (direction he u y) b V) =
      gaugePair (direction he u y) (b * a) V :=
  WithLp.ofLp_injective 2 (Prod.ext rfl
    (spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) _ _ _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H} {R : SquarePaths H →L[ℝ] SquarePaths H}
  {b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}

/-- Pair operators in other coordinates. -/
private theorem IsPairOperator.of_map {A' φ' : ℝ → Y → ℍ[ℝ]}
    (h : IsPairOperator he u ι R b A φ) {T : (ℝ → Y → SpinorPair) → ℝ → Y → SpinorPair}
    (hT : ∀ V, IsTestField univ V → IsTestField univ (T V) ∧ ∃ W, IsTestField univ W ∧ T W = V)
    (hι : ∀ V, ι' V = ι (T V)) (hs : ∀ V, IsTestField univ V → ∀ s,
      pathHessian he u s A φ (T V) = T (pathHessian he u s A' φ' V)) :
    IsPairOperator he u ι' R b A' φ' := by
  refine ⟨h.dense.mono ?_, fun {f V} hV hf => ?_, h.dense_adjoint.mono ?_, fun {f V} hV hf => ?_⟩
  · rintro f ⟨V, hV, hf⟩
    obtain ⟨W, hW, rfl⟩ := (hT V hV).2
    exact ⟨W, hW, hf.trans (hι W).symm⟩
  · exact (h.apply_eq (hT V hV).1 (hf.trans (hι V))).trans
      ((congrArg ι (hs V hV 1)).trans (hι _).symm)
  · rintro f ⟨V, hV, hf⟩
    obtain ⟨W, hW, rfl⟩ := (hT V hV).2
    exact ⟨W, hW, hf.trans (hι W).symm⟩
  · exact (h.adjoint_apply_eq (hT V hV).1 (hf.trans (hι V))).trans
      ((congrArg ι (hs V hV (-1))).trans (hι _).symm)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {θ : ℝ → Y → ℝ}
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
include hu hu0 hθ

/-- The linearised equations at a path of pairs which is in another static gauge. -/
private theorem pathHessian_gaugePair_static
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => exp (θ t y * I)) (fun y => imPart (A t y), φ t))) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) (s : ℝ) :
    pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        (fun t y => gaugePair (direction he u y) (g y) (V t y)) =
      fun t y => gaugePair (direction he u y) (g y) (pathHessian he u s
        (fun t y => A t y - 2 * pathGradient e θ t y)
        (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) V t y) := by
  have hW : IsTestField univ (turnVariation he u (fun t y => -θ t y) V) :=
    hV.turnVariation hu0 hu hθ.neg
  have h0 : V = turnVariation he u θ (turnVariation he u (fun t y => -θ t y) V) :=
    funext₂ fun t y => (turnVariation_turnVariation_neg hu0).symm
  have h1 (t : ℝ) (y : Y) (W : ℝ → Y → SpinorPair) :
      gaugePair (direction he u y) (g y) (turnVariation he u θ W t y) =
        gaugePair (direction he u y) (exp (θ t y * I) * g y) (W t y) :=
    gaugePair_gaugePair hu0 y _ _ _
  funext t y
  rw [h0, pathHessian_turnVariation hu0 hu hθ hW, h1]
  simp only [h1]
  exact pathHessian_gaugePair hu hu0 hθ hθA hg hz hW.1 s t y

variable [MeasurableSpace Y] [BorelSpace Y] in
/-- **Estimates in another gauge**, up to products with variations of the connection. -/
theorem exists_pathMean_le_turn {k : ℕ} {W : Fin k → ℝ → Y → SpinorPair}
    (hW : ∀ i t y, (W i t y).snd = 0)
    (h : ∃ C, ∀ V, IsTestField univ V → pathMean e V ≤ C * (pathMean e (pathHessian he u 1 A φ V) +
      ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)) :
    ∃ C, ∀ V, IsTestField univ V → pathMean e V ≤ C * (pathMean e (pathHessian he u 1
      (fun t y => A t y - 2 * pathGradient e θ t y)
      (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) V) +
        ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun V hV => ?_⟩
  have hV' : IsTestField univ (turnVariation he u (fun t y => -θ t y) V) :=
    hV.turnVariation hu0 hu hθ.neg
  have h0 : V = turnVariation he u θ (turnVariation he u (fun t y => -θ t y) V) :=
    funext₂ fun t y => (turnVariation_turnVariation_neg hu0).symm
  have h1 (V : ℝ → Y → SpinorPair) : pathMean e (turnVariation he u θ V) = pathMean e V := by
    simp only [pathMean, norm_turnVariation hu0]
  have h2 : pathHessian he u 1 (fun t y => A t y - 2 * pathGradient e θ t y)
      (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) V =
        turnVariation he u θ (pathHessian he u 1 A φ (turnVariation he u (fun t y => -θ t y) V)) :=
    funext₂ fun t y => by
      conv_lhs => rw [h0]
      exact pathHessian_turnVariation hu0 hu hθ hV'
  have h3 (i : Fin k) (t : ℝ) (y : Y) : ⟪W i t y, V t y⟫ =
      ⟪W i t y, turnVariation he u (fun t y => -θ t y) V t y⟫ := by
    have h4 : (W i t y).ofLp.2 = 0 := hW i t y
    simp only [WithLp.prod_inner_apply, h4, inner_zero_left]
    rfl
  have h4 := hC _ hV'
  rw [← h1, ← h0, ← h1 (pathHessian _ _ _ _ _ _), ← h2] at h4
  simpa only [h3] using h4

/-- **Pair operators in another static gauge.** -/
theorem IsPairOperator.of_gaugeField
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => exp (θ t y * I)) (fun y => imPart (A t y), φ t)))
    (hι : ∀ V, ι' V = ι fun t y => gaugePair (direction he u y) (g y) (V t y))
    (h : IsPairOperator he u ι R b (fun t y => imQ ((z t).1 y)) fun t => (z t).2) :
    IsPairOperator he u ι' R b (fun t y => A t y - 2 * pathGradient e θ t y)
      fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) := by
  have h1 {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      IsTestField univ fun t y => gaugePair (direction he u y) (g y) (V t y) :=
    hV.gaugePair hu hu0 (c := fun p => g p.2) (hg.1.comp contMDiff_snd) fun p => hg.2 p.2
  refine h.of_map (fun V hV => ⟨h1 hg hV, _, h1 (inv_mem_gaugeGroup hg) hV,
    funext₂ fun t y => ?_⟩) hι fun V hV => pathHessian_gaugePair_static hu hu0 hθ hθA hg hz hV
  have h0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  rw [gaugePair_gaugePair hu0, inv_mul_cancel₀ h0]
  exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, spinorSMul]))

/-- **Pair operators in turned coordinates.** -/
theorem IsPairOperator.of_turnVariation
    (hι : ∀ V, ι' V = ι (turnVariation he u θ V))
    (h : IsPairOperator he u ι R b (fun t y => A t y - 2 * pathGradient e θ t y)
      fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) :
    IsPairOperator he u ι' R b A φ :=
  h.of_map (fun _ hV => ⟨hV.turnVariation hu0 hu hθ, _, hV.turnVariation hu0 hu hθ.neg,
    funext₂ fun _ _ => turnVariation_turnVariation_neg hu0⟩) hι
      fun _ hV _ => funext₂ fun _ _ => pathHessian_turnVariation hu0 hu hθ hV

end SeibergWitten.VortexSurface
