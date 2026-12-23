/-
Monopoles along legs of exact fields that rest near a static end.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GaugedMonopoles
import Canon.Lemmas.MonopoleFloer.Levels.PathLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg

/-!
# Monopoles along resting legs

A path of fields in a plug begins at a static end and does not move near the curve of this end. So
the monopoles of this end move in a path and stay near the explicit pairs at the beginning. We show
that the limits of operators at these monopoles move continuously.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsRestingLeg.exists_isMonopolePath`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.StripLabel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {l : N.StripLabel Ω s n₀ m}

/-- **The monopoles along a resting leg**, at any speed, and the limits at them. They begin at the
monopole of the static end, and over `B₁` they stay near the explicit pairs of its still line. -/
theorem IsRestingLeg.exists_isMonopolePath {ε₁ : ℝ} {K : ℝ → ExactField (-o)} {B₀ B₁ : Set Y}
    (hK : l.IsRestingLeg ε₁ K B₀ B₁) (hε₁ : F.IsFine ε₁) {k : ℕ}
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) {Z : StripSize (E.genus + 1 - 1)}
    {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y}
    (hΛ : l.IsLine Λ) :
    let he := l.1.1.1.isFrame
    let u (y : Y) : TangentSpace (𝓡 3) y := l.1.1.1.vector (m y) y
    ∃ c C D τ₀ : ℝ, 0 < c ∧ 0 < τ₀ ∧ τ₀ ≤ 1 / 64 ∧ ∀ᶠ r in atTop, ∃ v n : Y → Fin 3 → ℝ,
      IsMovingStart he u (fun _ => r • l.1.1.1.field) (fun _ => v) (fun _ => n) D τ₀ √r
        (fun _ _ => 1) ![] (fun _ => Λ.start.A √r 0) (fun _ => Λ.start.φ √r 0) ∧
      (∃ V₀, IsNearbyOver he u v n (1 / 128) √r (Λ.start.A √r 0) (Λ.start.φ √r 0) univ V₀
        (l.curve.monopole r)) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (X : DataPath Y W) (τ : ℝ → W),
      X.direction = m → ContDiff ℝ ∞ τ → (∀ t, X.frame (τ t) = fun i y => -(K t).frame i y) →
      (∀ t ∈ Icc (0 : ℝ) 1, X.form (τ t) = r • (K t).field) →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : DataPath Y V) (γ : ℝ → V)
        (ψ : ℝ → ℝ) (v₀ : unitInterval), Q.direction = m → ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ψ →
      (∀ v, ψ v ∈ Icc 0 1) → ψ v₀ = 0 → (∀ v, Q.frame (γ v) = fun i y => -(K (ψ v)).frame i y) →
      ∃ (z : ℝ → MonopoleFloer.Field Y) (U : ℝ → Y → SpinorPair)
        (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit),
        X.IsMonopolePath (fun v => τ (ψ v)) (F.labelSet m ε₁ r l.1.1.2.1.1 l.1.1.2.2) z ∧
        z v₀ = reverseField (fun _ => l.curve.monopole r) 0 ∧
        (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (r • (K (ψ v)).field) (z v) (x v)) ∧
        Q.IsMovingLimit (fun v : unitInterval => γ v) x ∧
        ContinuousOn (fun q : ℝ × Y => U q.1 q.2) (Icc 0 1 ×ˢ univ) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          IsNearbyOver he u v n (1 / 128) √r (Λ.start.A √r 0) (Λ.start.φ √r 0) B₁ (U t)
            (oppositeField (z t)) ∧ ∀ y ∉ interior B₀, ‖(z t).2 y‖ ≤ C * √r ∧
          c * √r ^ 2 + ∑ i, ‖VortexSurface.spinorDeriv (X.isLocalFrameOn (τ (ψ t)))
            (X.datum (τ (ψ t))).field (fun _ y => imQ ((z t).1 y)) (fun _ => (z t).2) 0 y
              (VortexSurface.unit i)‖ ≤ ‖(z t).2 y‖ ^ 2 ∧
          ‖betaPart ((√((K (ψ t)).field y ⬝ᵥ (K (ψ t)).field y))⁻¹ • (K (ψ t)).field y) (m y)
            ((z t).2 y)‖ ≤ C := by
  intro he u
  obtain ⟨c, C, hc, h⟩ := hl.exists_nearPaths hK.frame_eq.symm hK.field_eq.symm hε₁ hK.hasNearPaths
  obtain ⟨D, τ₀, hτ₀, hτ₁, h⟩ := h hΛ.isNearExplicit
  refine ⟨c, C, D, τ₀, hc, hτ₀, hτ₁.trans (by norm_num), ?_⟩
  filter_upwards [h] with r hr
  obtain ⟨v, n, h1, h2, h⟩ := hr
  refine ⟨v, n, h1, h2, ?_⟩
  intro W _ _ X τ hX hτ hXf hXr V _ _ Q γ ψ v₀ hQ hγ hψ hψI hψ₀ hQf
  obtain ⟨z, U, h3, hz, hU, hzU⟩ := h X τ hX hτ hXf hXr
  have h4 := hz.comp hψ.continuous.continuousOn fun v _ => hψI v
  obtain ⟨x, hx, hx'⟩ := h4.exists_isMovingLimit (hτ.comp hψ) (Q := Q) hγ
    (fun v => (hXf _).trans (hQf v).symm) (hX.trans hQ.symm)
  refine ⟨fun v => z (ψ v), fun v => U (ψ v), x, h4, (congrArg z hψ₀).trans h3, fun v => ?_, hx',
    hU.comp ((hψ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q _ => ⟨hψI _, mem_univ _⟩, fun t _ => hzU _ (hψI t)⟩
  rw [← hXr _ (hψI v)]
  exact hx v

end SeibergWitten.HeegaardPlug.AlignedField.StripLabel
