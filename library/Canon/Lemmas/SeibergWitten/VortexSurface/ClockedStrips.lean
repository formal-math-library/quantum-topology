/-
Lines with one clock have the sign of the clock on their strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BesideCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.SharedSigns

/-!
# Lines with one clock

The linearised equations along a holomorphic curve with one clock have the sign of the equation on
the strip of the curve with the same clock, up to the signs of their ends.

## Main result

* `SeibergWitten.VortexSurface.exists_hasStripSign_clock`
-/

open Filter FloerAnalysis Manifold MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- **A line with one clock has the sign of the clock on its strip**, if the equation on the strip
with this clock is invertible. There are no further columns. -/
theorem exists_hasStripSign_clock {g : ℕ} (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z ξ χ C =>
    ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {G : Fin 0 → ℝ → ℝ → Y → SpinorPair}
      {b₀ : ℝ → ℝ} {η : Y → Fin 3 → ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
      {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {Q : Partner Y g}
      {v : ℝ → Y → Fin 3 → ℝ} {T : Set ℂ}
      {w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ}, X.Z = C →
      X.HasLine (n := 1) he u Z f θ G (fun _ _ => clockField he b₀ η) A φ z →
      X.HasPartner he u v Z f θ G A φ Q → X.IsClock he u Z.A b₀ η T w → (∀ z ∈ T, χ z = 1) →
      let S := clockOperator Z.green (X.stripTerm Z) (Z.clock w)
      S.IsInvertible → ∃ ε > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V]
        [NormedSpace ℝ V] (P : DataPath Y V) (a : V),
        WideCurve.HasStripSign (D := P.datum a) he u v Z f ξ χ ε r 0
          (fun _ : Fin 1 => (clockField he b₀ η : ℝ → Y → SpinorPair)) (A r) (φ r) Q
            (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) X := by
  refine ((holdsForStrips_sign_clock.{0, 0} g B hf).and (exists_isBesideCopies 0 B hf)).mono ?_
  intro Z ξ χ C _ _ ⟨h1, h2⟩ Y _ _ _ _ _ _ _ _ e he u θ G b₀ η A φ z X Q v T w hC hX hQ hc hT S hS
  borelize Y
  obtain ⟨ε₁, hε₁, h1⟩ := h1 hC hX hc hT hS
  obtain ⟨ε₂, hε₂, h2⟩ := h2 hC hX hQ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [h1, h2] with r h1 h2
  intro V _ _ P a τ β k x x' s t b W N N' Xs Xt h R H' _ _ _ ι' R' s' B' J C' hJ 𝓛 β₁ β₂ σ₁ σ₂ τ₀ l
    l' c hτ e1 e2 e3 e4 hl
  have h3 := h.isCoupledLine h2 (min_le_right _ _) hJ (a := nofun) nofun fun y => by
    simpa using mul_nonneg hε₂.le (norm_nonneg y)
  exact h1 (fun _ _ => h.inner_eq) h.isMovedLine (h.clock_eq 0) h.isPairOperator
    (h.isNearCoupling.mono (min_le_left _ _)) h3 hτ e1 e2 e3 e4 (hl _ h3)

end SeibergWitten.VortexSurface
