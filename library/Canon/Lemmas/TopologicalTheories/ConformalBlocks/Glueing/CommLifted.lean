/-
Plumbed curves with lifted coordinates and one radius for all small parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommDiscs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence

/-!
# Lifted band curves

A curve with disjoint coordinate domains has, for all small parameters, plumbed curves with a
coordinate on the band over discs of one radius whose coordinates are lifted with their whole
domains.  These have the disc radii of the curve and further points in every component.

## Main results

* `FarTopology.ConformalBlocks.exists_liftedBandCurves`: these curves.
-/

noncomputable section

open BordismB CFT Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S₁ : MarkedSurface} {m : ℕ} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- An extension by no point with the same complex structure has the same band coordinates. -/
theorem IsBandCurve.of_isExtension {G : S.Glueing p q c S₁} {k : PointedCurve S m} {s δ : ℝ}
    {w : S₁.surface.carrier → ℂ} {k₁ k₁' : PointedCurve S₁ m} (h : IsBandCurve G k s δ w k₁)
    (he : IsExtension (Function.Embedding.refl _) k₁ k₁')
    (hC : k₁'.complexStructure = k₁.complexStructure) : IsBandCurve G k s δ w k₁' := by
  have hi : ∀ i, k₁'.point i = k₁.point i ∧ k₁'.coord i =ᶠ[𝓝 (k₁.point i)] k₁.coord i := by
    rintro (y | j)
    · exact he.2 (Sum.inl y)
    · exact he.2 (Sum.inr j)
  exact ⟨h.parameter_pos, h.radius, by rw [hC]; exact h.collapse_holomorphic, h.band_bijOn,
    by rw [hC]; exact h.band_holomorphic, h.collar_left, h.collar_right,
    fun i => by rw [(hi i).1]; exact h.point i,
    fun i => by rw [(hi i).1]; exact (hi i).2.trans (h.coord i)⟩

/-- The further points of a curve plumbed from a curve with further points in every component
meet every component. -/
theorem IsBandCurve.hasFurtherPoints {G : S.Glueing p q c S₁} {k : PointedCurve S m} {s δ : ℝ}
    {w : S₁.surface.carrier → ℂ} {k₁ : PointedCurve S₁ m} (h : IsBandCurve G k s δ w k₁)
    (hp : HasFurtherPoints k) : HasFurtherPoints k₁ := fun x => by
  obtain ⟨j, hj⟩ := hp (G.collapse x)
  obtain ⟨hoff, he⟩ := h.point (Sum.inr j)
  exact ⟨j, mem_connectedComponent_of_collapse G hoff (he.symm ▸ hj)⟩

/-- **Lifted band curves.**  A curve with disjoint coordinate domains and disc radius `r` has,
for all small parameters, plumbed curves with a coordinate on the band over discs of one radius
at most `r`, with lifted coordinates, disc radius `r` and further points in every component. -/
theorem exists_liftedBandCurves (G : S.Glueing p q c S₁) (k : PointedCurve S m)
    (hk : k.IsAdapted c) (hp : HasFurtherPoints k)
    (hdisj : Pairwise (fun i j => Disjoint (k.coordDomain i) (k.coordDomain j))) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) :
    ∃ (δ s₁ : ℝ) (k₁ : ℝ → PointedCurve S₁ m), δ ∈ Ioc 0 r ∧ 0 < s₁ ∧ ∀ s ∈ Ioo 0 s₁,
      PointedCurve.IsPlumbed G k s (k₁ s) ∧ IsDiscRadius (k₁ s).insertion r ∧
      HasFurtherPoints (k₁ s) ∧ (∃ w, IsBandCurve G k s δ w (k₁ s)) ∧
      (∀ i, (k₁ s).coordDomain i =
          (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (glueingPointIndex G i) ∧
        EqOn ((k₁ s).coord i) (k.coord (glueingPointIndex G i) ∘ G.collapse)
          ((k₁ s).coordDomain i) ∧
        ((k₁ s).insertion.coord i).target =
          (k.insertion.coord (glueingPointIndex G i)).target) ∧
      ∀ (y : S₁.points) (x : S.points), G.collapse y = x →
        PointedCurve.IsLiftAt G k (k₁ s) y x := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    exists_bandCurves G k.isSmoothPath_const (fun _ => hk) (fun _ => hp) 0
  obtain ⟨D, ε, t₀, C, hD, hε, ht₀, hC⟩ := h (min δ₀ r) ⟨lt_min hδ₀ hr.pos, min_le_left _ _⟩
  have hex : ∀ s, ∃ k' : PointedCurve S₁ m, s ∈ Ioo 0 t₀ →
      PointedCurve.IsPlumbed G k s k' ∧ IsBandCurve G k s (min δ₀ r) (D.bandCoord (0, Real.log s))
        k' ∧
      (∀ i, k'.coordDomain i =
          (range G.seam)ᶜ ∩ G.collapse ⁻¹' k.coordDomain (glueingPointIndex G i) ∧
        EqOn (k'.coord i) (k.coord (glueingPointIndex G i) ∘ G.collapse) (k'.coordDomain i) ∧
        (k'.insertion.coord i).target =
          (k.insertion.coord (glueingPointIndex G i)).target) ∧
      ∀ (y : S₁.points) (x : S.points), G.collapse y = x →
        PointedCurve.IsLiftAt G k k' y x := fun s => by
    by_cases hs : s ∈ Ioo 0 t₀
    · have hb := hC 0 ⟨by linarith, by linarith⟩ s hs
      obtain ⟨k', he, hstr, hpl, hl, hat⟩ := hb.isPlumbed.exists_lift fun i h₁ h₂ =>
        ⟨hdisj h₁, hdisj h₂⟩
      have hband := hb.isBandCurve.of_isExtension he hstr
      rw [Real.exp_log hs.1] at hpl hband
      rw [hD] at hband
      exact ⟨k', fun _ => ⟨hpl, hband, hl, hat⟩⟩
    · exact ⟨C 0 s, fun hs' => absurd hs' hs⟩
  choose k₁ hk₁ using hex
  refine ⟨min δ₀ r, t₀, k₁, ⟨lt_min hδ₀ hr.pos, min_le_right _ _⟩, ht₀, fun s hs => ?_⟩
  obtain ⟨hpl, hb, hl, hat⟩ := hk₁ s hs
  exact ⟨hpl, PointedCurve.isDiscRadius_lift hl hr, hb.hasFurtherPoints hp, ⟨_, hb⟩, hl, hat⟩

end FarTopology.ConformalBlocks

end
