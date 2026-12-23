/-
The sign of a solution near a holomorphic curve, if there are no clocks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.BesideCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.SharedSigns

/-!
# The signs of lines without clocks

The linearised equations at a solution near a holomorphic curve are coupled with functions on the
strip of the curve. If there are no clocks and no further columns, and the operator on the strip is
invertible, then the line has the sign of this operator.

## Main result

* `SeibergWitten.VortexSurface.exists_hasStripSign`: **lines without clocks** have the signs of
  their strips.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- **Lines without clocks have the sign of their strip**, if the operator on the strip is
invertible. -/
theorem exists_hasStripSign (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z ξ χ C => ∀ {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
      [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
      {G : Fin 0 → ℝ → ℝ → Y → SpinorPair} {W : Fin 0 → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G (fun _ => W) A φ z →
      X.HasPartner he u v Z f θ G A φ Q → (greenOperator Z.green (X.stripTerm Z)).IsInvertible →
      ∃ ε > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (P : DataPath Y V) (a : V), WideCurve.HasStripSign (D := P.datum a) he u v Z f ξ χ ε r 0 W
          (A r) (φ r) Q (withoutBorder (greenOperator Z.green (X.stripTerm Z))) X := by
  refine (exists_isBesideCopies 0 B hf).mono ?_
  intro Z ξ χ C _ _ h Y _ _ _ _ _ _ _ _ e he u v θ G W A φ z X Q hC hX hQ hi
  borelize Y
  obtain ⟨ε, hε, h⟩ := h hC hX hQ
  refine ⟨ε, hε, h.mono fun r h V _ _ P a => ?_⟩
  intro τ β k x x' s t b w N N' Xs Xt hop R H' _ _ _ ι' R' s' B' J C' hcopy 𝓛 β₁ β₂ σ₁ σ₂ τ₀ l l' c
    hsum hl hl' hb hb' hc
  have h1 := hop.isCoupledLine (a := nofun) h le_rfl hcopy nofun fun y => by
    simpa using mul_nonneg hε.le (norm_nonneg y)
  have h2 := h1.eq_of_moved (div_pos Z.M_pos Z.r_pos) hop.isMovedLine (hc _ h1) hi
  have h3 := hsum.eq_mul (s := l) (t := l') (m := 0) (n := 0) Even.zero
    (by simpa [hb] using hop.isMovedLine.tendsto_atBot 0)
    (by simpa [hb'] using hop.isMovedLine.tendsto_atTop 0) (areAdjoint_clockPath R (w 0) (b 0))
    (S₁ := withoutBorder (greenOperator Z.green (X.stripTerm Z)))
    (subset_hull _ ⟨X.stripTerm Z, hl ▸ h1.tendsto_fst_atBot, hl' ▸ h1.tendsto_fst_atTop, rfl⟩)
    (isInvertible_withoutBorder hi) (hop.isMovedLine.isInvertible 0)
  exact h3.symm.trans h2

end SeibergWitten.VortexSurface
