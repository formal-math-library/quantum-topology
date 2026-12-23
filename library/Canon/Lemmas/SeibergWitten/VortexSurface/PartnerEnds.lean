/-
The static end of a partner in the exchange of two copies.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings

/-!
# Static ends of partners

A holomorphic curve is exchanged with a static curve of a second copy, which is its partner. We show
that the linearised equations near the partner can be coupled to a wide strip, over each datum whose
frame is opposite to that of the partner.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasPartner.eventually_exists_isStaticEnd`: **the static end
  of a partner** at each large scale.
-/

open Filter FloerAnalysis Manifold MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {Z : StripSize g} {f : ℂ → ℝ}
  {θ : ℝ → Y → ℝ} {m : ℕ} {G : Fin m → ℝ → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
  {Q : Partner Y g} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ}

/-- **The static end of the partner** `Q` at each large scale, in any gauge. -/
theorem WideCurve.HasPartner.eventually_exists_isStaticEnd
    (h : X.HasPartner he u w Z f θ G A φ Q)
    (hS : ∀ t, Q.curve.stripTerm Z t = Q.curve.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∀ᶠ ρ in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (a : V),
      let D := P.datum a
      ∀ {β : D.ZeroTerm} {γ : Y → ℂ}, (D.line (.const ℝ β)).IsInvertible →
        AreOpposite Q.frame D.frame Q.field D.field 0 0 → γ ∈ gaugeGroup Y →
        ∃ s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)),
          Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0)
            (fun V => D.oppositePath γ (turnBack Q.turn Q.v 1 V)) (oppositeOperator (D.green β))
            s := by
  have h0 := h.isExchangeable'
  have h1 (ψ : ℝ → Y → ℍ[ℝ]) (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      ψ p.1 p.2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ 0) :=
    hψ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨ρ₀, h2⟩ := h.exists_hasLine.isWide.exists_isStaticEnd_oppositeOperator h.isStatic
    h.eq_empty hS hf hη
  obtain ⟨c, hc, h3⟩ := h0.exists_le_dotProduct
  have h4 : Q.turn = fun _ => Q.turn 0 := funext h.turn_eq
  have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (Q.turn 0) :=
    h0.isSteady_turn.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  filter_upwards [h.exists_hasLine.eventually_isNear one_pos, eventually_ge_atTop ρ₀]
    with ρ h6 hρ V _ _ P a D β γ hβ hD hγ
  obtain ⟨s, hs⟩ := h2 P a (β := β) (γ := γ) hρ hβ hD hγ h5 h0.contMDiff_unitField hc (h3 0)
    (h1 _ h6.contMDiff_form) (h1 _ h6.contMDiff_spinor)
  exact ⟨s, by rw [h4]; exact hs⟩

end SeibergWitten.VortexSurface
