/-
Lines at rest in a plug give the curves of their ends.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers

/-!
# Curves of static ends from lines at rest

A line at rest has a curve that does not move, and monopoles near it. This is a curve for the end of
the line, as the bounds of the strip may be larger, and as the label of the monopoles does not
depend on the size of the discs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill.isEndCurve`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d}

/-- **A line at rest gives a curve of its end**, if its monopoles have the label of the end and a
bounded curvature. -/
theorem AlignedField.PlugLine.IsStill.isEndCurve (hD : IsPlugDiagram E.upper E.lower c T)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {G G' : ExactField (-o)} {l μ' : ℝ} (hG : F.IsVariant A G' l μ') (hG' : G'.field = G.field)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hGe : G.frame = e)
    (hGe' : G'.frame = e) {x : E.Generator} {j k : ℕ}
    {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z)
    (hk : Z.K ≤ k ∧ Z.κ ≤ k ∧ Z.A ≤ k ∧ Z.inner ≤ k ∧ Z.ends ≤ k ∧ Z.exchange ≤ k)
    {Λ : N.PlugLine s Z vortexProfile he fun y => G.vector (m y) y} (hΛ : Λ.IsStill)
    (hΛG : (Λ.surface.field 0).field = G.field)
    (hnear : IsNearExplicit he (fun y => G.vector (m y) y) G.field (Λ.start.A · 0) (Λ.start.φ · 0)
      fun ρ => Λ.monopole (ρ ^ 2) 0)
    -- the monopoles
    {ε₀ D : ℝ} (hε₀ : F.IsFine ε₀)
    (hy : ∀ᶠ r in atTop, IsStationary he (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0))
        (Λ.monopole r 0) ∧
      F.HasLabel m ε₀ x.1 j ((Λ.monopole r 0).1, (√r)⁻¹ • (Λ.monopole r 0).2) ∧
      ∫ q, ‖starCurvature he (fun y => G.vector (m y) y) (Λ.monopole r 0).1 q‖ ∂frameVolume e ≤ D)
    (hy' : ∀ᶠ r in atTop, MonopoleFloer.IsNondegenerate G.isFrame (fun y => G.vector (m y) y)
      (fun _ => (r • G.field, 0)) (blowUp G.frame (Λ.monopole r 0)))
    -- the curve
    (hS : ∀ q ∈ HeegaardFloer.strip, Λ.curve.S q = Ω.restPotential (ε * δ) ε μ x q.1)
    (hX : ∃ ξ h, N.IsStillCurve s G x.1 (Ω.restFrame (ε * δ) x) ξ h Λ.curve) :
    N.IsEndCurve Ω s k m (G, x, j) ⟨Λ.curve, fun r => Λ.monopole r 0, G.field⟩ := by
  have : CompactSpace E.Surface := FloerAnalysis.INV.compactSpace_surface E.isDiagram
  subst hGe
  exact {
    form_eq := rfl
    isStationary := hy.mono fun _ h => h.1
    isNondegenerate := hy'
    hasLabel := fun hε => hG.eventually_hasLabel_of_integral_le hD hG' rfl hGe' hm hm1 hε₀ hε
      ⟨x.2.2, x.2.1⟩ hy
    exists_integral_le := ⟨D, hy.mono fun _ h => h.2.2⟩
    isStatic := hZ.c_eq ▸ hΛ.isStatic
    potential_eq := hS
    exists_line := fun {Z'} hZ' hk' => by
      obtain ⟨b, rfl⟩ := hZ.exists_eq hZ'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hk'
      exact ⟨Λ.withBounds b (h1.trans k1) (h2.trans k2) (h3.trans k3)
        (hZ'.ℓ_eq.trans hZ.ℓ_eq.symm) (h4.trans k4) (h5.trans k5) (h6.trans k6),
        hΛ.withBounds _ _ _ _ _ _ _, hΛG, rfl, hΛ.monopole_eq, hnear⟩
    exists_isStillCurve := hX }

end SeibergWitten.HeegaardPlug
