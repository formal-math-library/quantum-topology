/-
Paths of monopoles that begin at the monopoles of a static end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearPaths

/-!
# Monopoles along a leg that begins at a static end

A static end of the plug has a reference curve with monopoles near explicit pairs. A path of fields
begins at this end, and it does not move near the curve. Then the monopoles move in a path that
stays near the explicit pairs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.exists_nearPaths`: these paths of monopoles.
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Properties of exact fields with the same frame. -/
private theorem ExactField.iff_of_frame_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {G G' : ExactField o} (h : G.frame = G'.frame)
    (m : M → Fin 3 → ℝ) (q : ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : M) → TangentSpace (𝓡 3) y) → Prop) :
    q G.isFrame (fun y => G.vector (m y) y) ↔ q G'.isFrame fun y => G'.vector (m y) y := by
  have h1 {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (h : e = e') :
      q he (fun y => ∑ k, m y k • e k y) ↔ q he' fun y => ∑ k, m y k • e' k y := by
    subst h
    rfl
  exact h1 _ _ h

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {k₀ : ℕ} {e : StopEnd E} {X : EndCurve Y (E.genus + 1 - 1)}

/-- **Monopoles along a leg that begins at a static end** `e`. They begin at the monopoles of the
curve `X` of this end, and they stay near given explicit pairs. -/
theorem AlignedField.IsEndCurve.exists_nearPaths (hX : N.IsEndCurve Ω s k₀ m e X)
    {D : ℝ → ExactField (-o)} (hf : (D 0).frame = e.1.frame) (hF : (D 0).field = e.1.field)
    {ε₁ : ℝ} (hε₁ : F.IsFine ε₁) {B₀ B : Set Y}
    (h : F.HasNearPaths m ε₁ e.2.1.1 e.2.2 D B₀ B) :
    let he := e.1.isFrame
    let u (y : Y) : TangentSpace (𝓡 3) y := e.1.vector (m y) y
    ∃ c C : ℝ, 0 < c ∧ ∀ {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearExplicit he u X.form A φ (fun ρ => X.monopole (ρ ^ 2)) →
    ∃ K τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 / 2048 ∧ ∀ᶠ r in atTop, ∃ v n : Y → Fin 3 → ℝ,
      IsMovingStart he u (fun _ => r • e.1.field) (fun _ => v) (fun _ => n) K τ₀ √r (fun _ _ => 1)
        ![] (fun _ => A √r) (fun _ => φ √r) ∧
      (∃ V, IsNearbyOver he u v n (1 / 128) √r (A √r) (φ √r) univ V (X.monopole r)) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : DataPath Y W) (p : ℝ → W),
        Q.direction = m → ContDiff ℝ ∞ p → (∀ t, Q.frame (p t) = fun i y => -(D t).frame i y) →
        (∀ t ∈ Icc (0 : ℝ) 1, Q.form (p t) = r • (D t).field) →
      ∃ (z : ℝ → MonopoleFloer.Field Y) (U : ℝ → Y → SpinorPair),
        z 0 = oppositeField (X.monopole r) ∧
        Q.IsMonopolePath p (F.labelSet m ε₁ r e.2.1.1 e.2.2) z ∧
        ContinuousOn (fun q : ℝ × Y => U q.1 q.2) (Icc 0 1 ×ˢ univ) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          IsNearbyOver he u v n (1 / 128) √r (A √r) (φ √r) B (U t) (oppositeField (z t)) ∧
          ∀ y ∉ interior B₀, ‖(z t).2 y‖ ≤ C * √r ∧
            c * √r ^ 2 + ∑ i, ‖VortexSurface.spinorDeriv (Q.isLocalFrameOn (p t))
              (Q.datum (p t)).field (fun _ y => imQ ((z t).1 y)) (fun _ => (z t).2) 0 y
                (VortexSurface.unit i)‖ ≤ ‖(z t).2 y‖ ^ 2 ∧
            ‖betaPart ((√((D t).field y ⬝ᵥ (D t).field y))⁻¹ • (D t).field y) (m y)
              ((z t).2 y)‖ ≤ C := by
  intro he u
  obtain ⟨c, C, hc, h⟩ := h
  refine ⟨c, C, hc, fun {A φ} hn => ?_⟩
  obtain ⟨K, τ₀, τ, hτ₀, hτ, hτ1, hn⟩ := hn
  refine ⟨K, τ₀, hτ₀, hτ.trans hτ1, ?_⟩
  filter_upwards [h K τ₀ τ (1 / 128) hτ₀ hτ (by linarith) (by norm_num), hX.isStationary,
    hX.hasLabel hε₁, Real.tendsto_sqrt_atTop.eventually hn, eventually_ge_atTop 1] with r h hs hl hn
    hr1
  have hr : 0 ≤ r := zero_le_one.trans hr1
  obtain ⟨v, n, V, h1, h2, h3⟩ := hn
  rw [Real.sq_sqrt hr, hX.form_eq] at h1
  rw [Real.sq_sqrt hr, ← hf] at h3
  rw [← hF] at hs h1 ⊢
  refine ⟨v, n, h1, ⟨V, h3.contMDiff, h2.mono (by linarith) (Real.one_le_sqrt.2 hr1),
    fun y _ => h3.form_eq y, fun y _ => h3.spinor_eq y⟩, fun Q p hQ hp hQf hQr => ?_⟩
  obtain ⟨z, U, h4, h5, h6, h7⟩ := h (X.monopole r) ((ExactField.iff_of_frame_eq hf m fun he u =>
    IsStationary he u (fun _ => (r • (D 0).field, 0)) (X.monopole r)).2 hs) hl v n _ _ V
      ((ExactField.iff_of_frame_eq hf m fun he u => IsMovingStart he u (fun _ => r • (D 0).field)
        (fun _ => v) (fun _ => n) K τ₀ √r (fun _ _ => 1) ![] (fun _ => A √r) fun _ => φ √r).2 h1)
      ((ExactField.iff_of_frame_eq hf m fun he u => IsSlowlySmall he u (fun _ => v) (fun _ => n) τ
        √r (fun _ _ => 1) fun _ => V).2 h2) h3 Q p hQ hp hQf hQr
  exact ⟨z, U, h4, h5, h6, fun t ht => ⟨(ExactField.iff_of_frame_eq hf m fun he u =>
    IsNearbyOver he u v n (1 / 128) √r (A √r) (φ √r) B (U t) (oppositeField (z t))).1 (h7 t ht).1,
    (h7 t ht).2⟩⟩

end SeibergWitten.HeegaardPlug
