/-
Solutions with two clocks near a holomorphic curve have the sign of its strip.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ClockModes
import Canon.Lemmas.SeibergWitten.VortexEnd.RowSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.SharedLines

/-!
# Two clocks and the sign of the strip

Near a holomorphic curve there is a solution with two clocks. Modes which belong together for the
complex structure may take the place of the clocks. Then the solution has the sign of the equation
on the strip of the curve, where no clocks are left.

## Main results

* `SeibergWitten.VortexEnd.AreClockModes.areLinear`
* `SeibergWitten.VortexEnd.exists_hasStripSign_page`
-/

open Filter Manifold FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexEnd

/-- **Modes in the place of two clocks become complex linear** beside the copies of a partner.
Nothing is exchanged where the first clock is, and fields are turned there. -/
theorem AreClockModes.areLinear {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {g n : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {w : Fin 2 → ℝ → ℝ}
    {η : Fin 2 → Y → Fin 3 → ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {G : Fin 2 → ℝ → ℝ → Y → SpinorPair}
    (hG : AreClockModes he u v w η A φ G) {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
    {W : ℝ → Fin n → ℝ → Y → SpinorPair} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
    (hX : X.HasLine he u Z f θ G W A φ z) {Q : Partner Y g}
    (hQ : X.HasPartner he u v Z f θ G A φ Q)
    (hη : ∀ y ∈ tsupport (η 0), Q.first.cosine y = 0 ∧ Q.first.sine y = -1) :
    Q.AreLinear he u v Z f G := fun ε hε => by
  obtain ⟨_, _, h⟩ := hG.haveSameSigns
  have h1 := hQ.eventually_areLinearColumns hX (h.mono fun _ h => h.1) hG.tendsto_pathMean
    (hG.tendsto_smul 0) hη hε
  simp only [← lpPairs_column, ContinuousLinearEquiv.symm_apply_apply] at h1
  exact h1

/-- **A line with two clocks has the sign of the strip without clocks**, if modes may take the place
of the clocks. Nothing is exchanged where the first clock is, and fields are turned there. -/
theorem exists_hasStripSign_page {g : ℕ} (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z ξ χ C => ∀ {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
      [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
      {w : Fin 2 → ℝ → ℝ} {η : Fin 2 → Y → Fin 3 → ℝ} {G : Fin 2 → ℝ → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C →
      X.HasLine he u Z f θ G (fun _ i => clockField he (w i) (η i)) A φ z →
      X.HasPartner he u v Z f θ G A φ Q → AreClockModes he u v w η A φ G →
      (∀ y ∈ tsupport (η 0), Q.first.cosine y = 0 ∧ Q.first.sine y = -1) →
      (greenOperator Z.green (X.stripTerm Z)).IsInvertible →
      ∃ ε > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (P : DataPath Y V) (a : V), WideCurve.HasStripSign (D := P.datum a) he u v Z f ξ χ ε r 2
          (fun i => clockField (Y := Y) he (w i) (η i)) (A r) (φ r) Q
            (withoutBorder (greenOperator Z.green (X.stripTerm Z))) X := by
  refine (exists_isBesideCopies 2 B hf).mono ?_
  intro Z ξ χ C _ _ h Y _ _ _ _ _ _ _ _ e he u v θ w η G A φ z X Q hC hX hQ hG hη hi
  borelize Y
  obtain ⟨ε, hε, h1⟩ := h hC hX hQ
  obtain ⟨ε', hε', h2⟩ := hG.haveSameSigns
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h1, h2, hG.areLinear hX hQ hη ε hε] with r h1 h2 h3
  intro V _ _ P a τ β k x x' s t b W N N' Xs Xt h R H' _ _ _ ι' R' s' B J C' hJ 𝓛 β₁ β₂ σ₁ σ₂ τ₀ l
    l' c hτ e₁ e₂ e₃ e₄ hc
  have h4 := h.isCoupledLine h1 le_rfl hJ (fun i => by rw [sub_self, norm_zero]; exact hε.le)
    (h3 (fun V V' => h.inner_eq) hJ)
  obtain ⟨T, hs, ht⟩ := h.eventually_isLineEnd.exists
  have i₁ := hs.isInvertible 1
  have i₂ := ht.isInvertible 1
  rw [Path.target] at i₁ i₂
  exact HaveSameSigns.mul_eq h2.2 (fun V V' => h.inner_eq) h.isMovedLine h.clock_eq
    h.isPairOperator (fun i => by rw [sub_self, norm_zero]; exact hε'.le) h4
    (div_pos Z.M_pos Z.r_pos) hi hτ e₁ e₂ e₃ e₄ i₁ i₂ (hc _ h4)

end SeibergWitten.VortexEnd
