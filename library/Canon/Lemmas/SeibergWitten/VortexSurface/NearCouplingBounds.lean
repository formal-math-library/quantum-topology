/-
Bounds of near couplings between functions on a wide strip and fields along its curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps

/-!
# Bounds of near couplings

Operators between paths are the modes of functions on a wide strip, up to small errors. On smooth
functions they have a bound that does not depend on the width of the vortices.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_apply_le_of_near`: **the bound.**
* `SeibergWitten.VortexSurface.exists_norm_nearCoupling_le`: the bound for strips whose numbers are
  chosen in the right order.
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe v

/-- **Near couplings are bounded** on smooth functions, with a constant that does not depend on the
scale `ρ`. -/
theorem WideCurve.IsWide.exists_norm_apply_le_of_near {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {Z : StripSize g} {X : WideCurve Y g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f)
    {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ {ε ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y : SquarePaths (IntervalFunctions g Z.α Z.β)}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N' → IsStripTest Z.α Z.β a → IsPlanePath a x →
        IsPlanePath (wideOperator X.S X.m X.c a) y →
          ‖N (dilatedPath Z.c_pos x)‖ ≤ (C + ε) * (‖x‖ + ‖y‖) := by
  have hr := Z.r_pos
  have hη' (j : Fin g) : ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2), η j s = 0 :=
    ⟨hη.contDiff j, hη.mem_Icc j, fun s hs => hη.eq_zero fun h1 => hs
      ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
        by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩⟩
  obtain ⟨C, ρ₀, hC, h1⟩ := hX.exists_modeMaps hr hf (by norm_num) hη' hτ hτ1 hτZ
  refine ⟨C, ρ₀, hC, fun {ε ρ A φ H _ _ _ ι N N' a x y} hρ hι h ha hx hy => ?_⟩
  obtain ⟨F, F', hF, hFa, -⟩ := h1 hρ hι
  have h2 := h.norm_sub_le ha hx hy
  rw [← hFa a x ha hx] at h2
  calc _ = ‖F x + (N (dilatedPath Z.c_pos x) - F x)‖ := by rw [add_sub_cancel]
    _ ≤ C * ‖x‖ + ε * (‖x‖ + ‖y‖) := (norm_add_le _ _).trans (add_le_add (hF x).1 h2)
    _ ≤ _ := by linarith [mul_nonneg hC (norm_nonneg y)]

/-- **Near couplings are bounded** on smooth functions, for all wide strips whose numbers are chosen
in the right order. -/
theorem exists_norm_nearCoupling_le {g : ℕ} (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {X : WideCurve Y g}, X.Z = C →
      X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' → ∃ K, 0 ≤ K ∧ ∀ᶠ ρ in atTop,
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {A φ : ℝ → Y → ℍ[ℝ]}
        {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNearCoupling he u Z f η τ 1 ρ A φ ι N N' →
      ∀ {a} {x y : SquarePaths (IntervalFunctions g Z.α Z.β)}, IsStripTest Z.α Z.β a →
        IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
          ‖N (dilatedPath Z.c_pos x)‖ ≤ K * (‖x‖ + ‖y‖) := by
  refine (holdsForStrips_disjoint_tsupport B).mono fun Z η τ C hη ⟨δ, Z₁, hτ⟩ h1
    {Y} _ _ _ _ _ _ _ e he u X hXC hX => ?_
  obtain ⟨K, ρ₀, hK, h2⟩ := hX.exists_norm_apply_le_of_near hf hη hτ.contDiff hτ.mem_Icc (by
    rw [hXC]
    exact h1.2.2.2.1)
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop ρ₀] with ρ hρ H _ _ _ ι A φ N N' hι h a x y ha hx hy
  exact h2 hρ hι h ha hx hy

end SeibergWitten.VortexSurface
