/-
Curves on the glued surface with a coordinate on the band over two discs of a given radius.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed

/-!
# Plumbed curves with their radius

Analysis on a plumbed curve uses the radius of plumbing and the coordinate on the band, and not
how this coordinate turns round the seam.  We record these clauses for a given radius and
coordinate.

## Main definitions

* `FarTopology.ConformalBlocks.IsBandCurve`: the clauses.
-/

noncomputable section

open BordismB Metric Set
open scoped Manifold Topology

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The curve `c'` on the glued surface is given from `c` at the parameter `t` by the coordinate `w`
on the band over the discs of radius `δ`: outside the discs of half the radius the collapse is
holomorphic, on the collars `w` is `ξ` and `t / η`, and points and coordinates are those of `c`. -/
structure IsBandCurve (G : S.Glueing p q g S') (c : PointedCurve S m) (t δ : ℝ)
    (w : S'.surface.carrier → ℂ) (c' : PointedCurve S' m) : Prop where
  /-- The parameter is positive. -/
  parameter_pos : 0 < t
  /-- The radius is a radius of plumbing. -/
  radius : c.IsPlumbingRadius p q δ
  /-- The collapse is holomorphic outside the discs of half the radius. -/
  collapse_holomorphic : ∀ y, G.collapse y ∉
      c.coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 (δ / 2)) →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
      (M' := c.complexStructure.Curve) G.collapse y
  /-- The band is an annulus. -/
  band_bijOn : BijOn w (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ))) {z | t / δ < ‖z‖ ∧ ‖z‖ < δ}
  /-- Its coordinate is holomorphic. -/
  band_holomorphic : c'.complexStructure.IsHolomorphicOn w
    (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ)))
  /-- The outer collar at the first branch. -/
  collar_left : ∀ y,
    G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 (δ / 2)) →
      w y = c.coord (Sum.inl p) (G.collapse y)
  /-- The outer collar at the second branch. -/
  collar_right : ∀ y,
    G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 (δ / 2)) →
      w y = t / c.coord (Sum.inl q) (G.collapse y)
  /-- The points of the glued surface lie over those of the normalised curve. -/
  point : ∀ i, c'.point i ∉ range G.seam ∧
    G.collapse (c'.point i) = c.point (glueingPointIndex G i)
  /-- So do the coordinates. -/
  coord : ∀ i, c'.coord i =ᶠ[𝓝 (c'.point i)] c.coord (glueingPointIndex G i) ∘ G.collapse

end FarTopology.ConformalBlocks

end
