/-
The linearised equations along a static curve are coupled to its strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.EndCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactCouplings

/-!
# Couplings along a static curve

Let a holomorphic curve and its wide strip not move. Then any static operator which is the
linearised equation at a pair of fields is coupled to the functions on the strip, without errors.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isStaticEnd_of_isPairOperator`
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {X : WideCurve Y g}

/-- **Static operators at a pair of fields are coupled to the strip** of a curve that does not move,
at all late scales. -/
theorem IsWide.exists_isStaticEnd_of_isPairOperator {Z : StripSize g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H} {R : PathOperator H}
      {β : H →L[ℝ] H} {A φ : Y → ℍ[ℝ]}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) →
      (∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
        ι₀ (x • V) = x • ι₀ V) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      ∃ s, s.β₂ = β ∧ X.IsStaticEnd he u Z f η ρ A φ ι R s := by
  have h1 : Disjoint (tsupport fun _ : ℂ => (1 : ℝ)) X.Z := by simp [hXZ]
  have h2 (z : ℂ) : (fun _ : ℂ => (1 : ℝ)) z ∈ Icc (0 : ℝ) 1 := by simp
  have h3 : √(2 * Z.K) ≤ 8 * (Z.K + 1) :=
    Real.sqrt_le_iff.2 ⟨by linarith [Z.K_pos], by nlinarith [Z.K_pos]⟩
  obtain ⟨_, ρ₁, -, k1⟩ := hX.exists_couplings Z.r_pos hf one_half_pos hη contDiff_const h2 h1
  obtain ⟨ρ₂, k2⟩ := hX.exists_norm_le_of_comode_eq Z.r_pos hf one_half_pos hη contDiff_const h2 h1
  obtain ⟨ρ₃, k3⟩ := hX.exists_isStaticEnd hs hXZ hS hf hη
  refine ⟨max ρ₁ (max ρ₂ ρ₃), fun {ρ H _ _ _ ι ι₀ R β A φ} hρ hι hι₀ hι₁ hR => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨N, N', -, -, k4, k5⟩ := k1 hρ.1 hι
  obtain ⟨n, n', -, k6⟩ := k3 hρ.2.2 hι₀ hι₁ k4 k5 fun x => (k2 hρ.2.1 hι (fun a x ha hx =>
    (k4 a x ha hx).2) x).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg x))
  exact ⟨_, rfl, k6 hR⟩

end SeibergWitten.VortexSurface.WideCurve
