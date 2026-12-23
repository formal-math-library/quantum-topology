/-
Smooth families of plumbed curves with their motions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Path

/-!
# Smooth families of plumbed curves

Along a smooth path of adapted curves, for every small radius there are plumbed curves over a box
of times and parameters which follow smooth changes of both smoothly.  A motion of the curves
below outside the discs of half the radius, with a holomorphic function on the annulus which is
the speed of the coordinates on the two collars, gives a motion of the plumbed curves with the
same series at the points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_plumbedPath`: the family and its motions.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Smooth families of plumbed curves with their motions.** -/
theorem exists_plumbedPath (G : S.Glueing p q g S') {c : ℝ → PointedCurve S m}
    (hc : IsSmoothPath c) (ha : ∀ s, (c s).IsAdapted g)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ (ε t₀ : ℝ) (c' : ℝ → ℝ → PointedCurve S' m),
      0 < ε ∧ 0 < t₀ ∧
      (∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ t ∈ Ioo 0 t₀, IsPlumbed G (c s) t (c' s t) ∧
        ∃ w, ConformalBlocks.IsBandCurve G (c s) t δ w (c' s t)) ∧
      ∀ σ τ : ℝ → ℝ, ContDiff ℝ ∞ σ → ContDiff ℝ ∞ τ →
        (∀ r, σ r ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ τ r ∈ Ioo 0 t₀) →
        IsSmoothPath (fun r => c' (σ r) (τ r)) ∧
        ∀ (r : ℝ) (V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x)
          (ℓ : PointIndex S m → LaurentSeries ℂ) (f : ℂ → ℂ),
          (∀ x ∉ range (c (σ r)).point ∪
              ((c (σ r)).coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
                (c (σ r)).coordPreimage (Sum.inl q) (closedBall 0 (δ / 2))),
            ∃ z, IsCoordinateFamilyAt (fun u => c (σ u)) z r x ∧
              ∃ W ∈ 𝓝 x, (c (σ r)).complexStructure.IsHolomorphicOn (flowSpeed z r V) W) →
          (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → (ℓ i).IsExpansionAtZero
            fun z => flowSpeed (fun u => (c (σ u)).coord i) r V ((c (σ r)).coordInv i z)) →
          DifferentiableOn ℂ f {w | τ r / δ < ‖w‖ ∧ ‖w‖ < δ} →
          (∀ w ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
            f w = flowSpeed (fun u => (c (σ u)).coord (Sum.inl p)) r V
              ((c (σ r)).coordInv (Sum.inl p) w)) →
          (∀ w ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
            f (τ r / w) = (deriv τ r : ℝ) / w - τ r / w ^ 2 *
              flowSpeed (fun u => (c (σ u)).coord (Sum.inl q)) r V
                ((c (σ r)).coordInv (Sum.inl q) w)) →
          ∃ V', IsMotion (fun u => c' (σ u) (τ u)) r V' fun i => ℓ (glueingPointIndex G i) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_bandCurves G hc ha hp s₀
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨D, ε, t₀, C, rfl, hε, ht₀, hC⟩ := h δ hδ
  refine ⟨ε, t₀, C, hε, ht₀, fun s hs t ht => ?_, fun σ τ hσ hτ hbox => ?_⟩
  · have h1 := hC s hs t ht
    have hb := h1.isBandCurve
    have hpl := h1.isPlumbed
    rw [Real.exp_log ht.1] at hb hpl
    exact ⟨hpl, _, hb⟩
  · have hC' : ∀ u, D.IsBandCurve (σ u, Real.log (τ u)) (C (σ u) (τ u)) := fun u =>
      hC _ (hbox u).1 _ (hbox u).2
    exact ⟨D.isSmoothPath_bandCurves hσ hτ (fun u => (hbox u).2.1) hC' hc,
      fun r V ℓ f => D.exists_isMotion_bandCurves hσ hτ (fun u => (hbox u).2.1) hC' hc r V ℓ f⟩

end FarTopology.ConformalBlocks.PointedCurve

end
