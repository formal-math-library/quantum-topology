/-
The modes of the second type of functions on a wide strip are bounded by the functions.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# The size of the modes of the second type

The functions on the wide strip of a holomorphic curve are coupled to fields along the curve by
their modes of both types. The coupling by the modes of the second type is bounded by the constant
of the strip.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_le_of_comode_eq`
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **The coupling by the modes of the second type is bounded** by the constant of the strip. -/
theorem IsWide.exists_norm_le_of_comode_eq (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : IsEdgeCutoff p₁ q η) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτZ : Disjoint (tsupport τ) X.Z) : ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest α β a → IsPlanePath a x →
        N x = ι (X.comode he u κ₀ f ρ (cutStrip η τ a))) → ∀ x, ‖N x‖ ≤ √(2 * K) * ‖x‖ := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_pathMean_comode_le hf hκ₀
  have hη0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc (q' j false - r / 2) (q' j true + r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => hs
    ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩
  have hηs (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η j s = 0 := hη0 j s fun h1 =>
    hs ⟨by linarith [(hX.hasBarriers.left j).1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.2, h1.2]⟩
  refine ⟨ρ₀, fun {ρ H _ _ ι N} hρ hι hN x => ?_⟩
  refine dense_stripPath.induction (P := fun x => ‖N x‖ ≤ √(2 * K) * ‖x‖) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨a, ha, hx⟩
  have h2 := isPlaneTest_cutStrip hr hη.contDiff hη0 hτ hτZ ha.contDiff ha.hasCompactSupport
  obtain ⟨h3, h4⟩ := h1 ρ _ hρ h2
  have h5 := hx.integral_norm_cutStrip_sq_le hη.mem_Icc hηs hτ1 (continuous_of_isPlaneTest h2).1
    (continuous_of_isPlaneTest h2).2
  rw [hN a x ha hx, norm_eq_pathMean_of_inner hι h3]
  refine (Real.le_sqrt_of_sq_le h4).trans ?_
  rw [Real.sqrt_mul' _ (integral_nonneg fun _ => sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_left (norm_nonneg x) |>.2 h5) (Real.sqrt_nonneg _)

end SeibergWitten.VortexSurface.WideCurve
