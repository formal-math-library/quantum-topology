/-
The products of clocks with variations, for operators on paths.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockRow
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators

/-!
# Clocks and operators on paths

The clock of a family of monopoles is a product with a field. Along a holomorphic curve this is the
product with the mode of a normal field, up to a negative factor, if the linearised equations are
small. We show this for test fields, and carry it to all paths in a Hilbert space.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.abs_inner_add_le`
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_clockField_add_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open scoped Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- **Products with variations**, for an operator on paths: estimates for test fields are estimates
for all paths. -/
theorem IsPairOperator.abs_inner_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsPairOperator he u ι R b A φ)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W → ⟪ι V, ι W⟫ =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {c f : ℝ → Y → SpinorPair} (hc : IsTestField univ c) (hf : IsTestField univ f) {m E D : ℝ}
    (hcf : ∀ V, IsTestField univ V →
      |(∫ p : ℝ × Y, ⟪c p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        m * ∫ p : ℝ × Y, ⟪f p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          E * pathMean e V + D * pathMean e (pathHessian he u 1 A φ V)) (w : SquarePaths H) :
    |⟪ι c, R w⟫ + m * ⟪ι f, R w⟫| ≤ E * ‖R w‖ + D * ‖greenOperator R b w‖ := by
  have hιn {V : ℝ → Y → SpinorPair} := norm_eq_pathMean_of_inner hι (V := V)
  refine closure_minimal (t := {w | |⟪ι c, R w⟫ + m * ⟪ι f, R w⟫| ≤
    E * ‖R w‖ + D * ‖greenOperator R b w‖}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) (h.dense w)
  rintro w ⟨V, hV, hw⟩
  have h1 := hcf V hV
  change |⟪ι c, R w⟫ + m * ⟪ι f, R w⟫| ≤ E * ‖R w‖ + D * ‖greenOperator R b w‖
  rwa [h.apply_eq hV hw, hw, hι c V hc hV, hι f V hf hV, hιn hV,
    hιn (hV.pathHessian hu hu0 hA hφ 1)]

/-- **The product with the field of a clock** is the one with the mode of its normal field, for
variations on which the linearised equations are small. -/
theorem IsCurveSetting.exists_abs_integral_clockField_add_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω)
    (hσ : IsTransverseSection he u v σ) : ∃ N > 0, ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∃ D : ℝ,
      ∀ A φ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω,
          ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
            ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
        ∀ V, IsTestField univ V →
          |(∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
            N / ρ * ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
              V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
            N / ρ * (C / ρ * pathMean e V) + D * pathMean e (pathHessian he u 1 A φ V) := by
  obtain ⟨C, ρ₀, h1⟩ := h.exists_clock hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ
  have hN : 0 < 2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 (integral_norm_modeValue_sq_pos hg hκ
      (a := 1) (b := 1) (.inl one_ne_zero)))
  generalize 2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) = N at h1 hN
  refine ⟨N, hN, |C| / N, max 1 ρ₀, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨U, hU, -, h2⟩ := h1 ρ hρ
  refine ⟨|C| / ρ ^ 2 + pathMean e U, fun A φ hA hφ hAφ V hV => ?_⟩
  have h3 := (h2 A φ hA hφ hAφ).2 V hV
  have h4 := hU.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ (-1)
  have h5 := hV.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ 1
  have h6 : ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2 - pathHessian he u (-1) A φ U p.1 p.2,
      V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u 1 A φ V p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) := by
    have h7 := integral_inner_pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ hU hV
      (-1)
    rw [neg_neg] at h7
    rw [← h7, ← integral_sub ((isTestField_clockField hb hbc hη).isCompactPath.integrable_inner he
      hV.isCompactPath) (h4.isCompactPath.integrable_inner he hV.isCompactPath)]
    simp only [inner_sub_left]
  rw [h6] at h3
  have h7 := hU.isCompactPath.abs_integral_inner_le he h5.isCompactPath
  generalize ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = x
    at h3 ⊢
  generalize ∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u 1 A φ V p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = y at h3 h7
  generalize ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
    V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = z at h3 ⊢
  have h8 : x + N / ρ * z = (ρ * (x - y) + N * z) / ρ + y := by
    field_simp
    ring
  have h9 : N / ρ * (|C| / N / ρ * pathMean e V) + (|C| / ρ ^ 2 + pathMean e U) *
      pathMean e (pathHessian he u 1 A φ V) = |C| / ρ * (pathMean e V +
        pathMean e (pathHessian he u 1 A φ V)) / ρ +
          pathMean e U * pathMean e (pathHessian he u 1 A φ V) := by
    field_simp
    ring
  rw [h8, h9]
  refine (abs_add_le _ _).trans (add_le_add ?_ h7)
  rw [abs_div, abs_of_pos hρ0]
  refine div_le_div_of_nonneg_right (h3.trans ?_) hρ0.le
  gcongr
  · exact add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  · exact le_abs_self C

end SeibergWitten.VortexSurface
