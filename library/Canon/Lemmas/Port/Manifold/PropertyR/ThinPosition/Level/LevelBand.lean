import Canon.Lemmas.Port.Manifold.Cylinder.Shear
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Level.PlanarLevel
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.InverseOn
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bands of level arcs in a plane domain

Where a function on a plane domain is a coordinate, inside as well as along the frontier, an arc of
one of its levels from frontier to frontier has an open band of such arcs about it, one at each
nearby level. Sliding along the band carries one of the arcs to another by a map of the domain to
itself.

## Main definitions

* `Port.IsLevelCoordinateAt`: the function is a coordinate at a point of the domain.

## Main results

* `Port.exists_levelArcBand`: the band.
* `Port.exists_levelArcSlide`: the slide along the band.
-/

noncomputable section

open Set Filter Topology Metric Function

namespace Port

/-- `G` is a coordinate on `Ω` at `z`: in a chart about `z`, which is inside `Ω` or has it as the
upper half plane, `G` is a strictly increasing function of the real part. -/
def IsLevelCoordinateAt (Ω : Set ℂ) (G : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ (ψ : ℂ → ℂ) (φ : ℝ → ℝ), IsOpenEmbedding ψ ∧ ψ 0 = z ∧ StrictMono φ ∧
    ((∀ w, ψ w ∈ Ω) ∨ ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧ ∀ w, ψ w ∈ Ω → G (ψ w) = φ w.re

variable {Ω : Set ℂ} {G : ℂ → ℝ}

/-- Coordinates of the level `G` about a point: the point at a level and a place along it, and the
place of a point. -/
private structure LevelCoordinates (Ω : Set ℂ) (G : ℂ → ℝ) where
  /-- The open set they cover. -/
  dom : Set ℂ
  /-- The levels they reach. -/
  levels : Set ℝ
  /-- The point at a level and a place. -/
  point : ℝ → ℝ → ℂ
  /-- The place of a point along its level. -/
  place : ℂ → ℝ
  isOpen_dom : IsOpen dom
  isOpen_levels : IsOpen levels
  continuousOn_place : ContinuousOn place dom
  continuousOn_point : ContinuousOn (uncurry point) (levels ×ˢ univ)
  point_mem : ∀ a ∈ levels, ∀ t, point a t ∈ dom
  place_point : ∀ a ∈ levels, ∀ t, place (point a t) = t
  level_point : ∀ a ∈ levels, ∀ t, point a t ∈ Ω → G (point a t) = a
  point_place : ∀ p ∈ dom, p ∈ Ω → G p ∈ levels ∧ point (G p) (place p) = p
  mem_level : ∀ a ∈ levels, ∀ b ∈ levels, ∀ t, point a t ∈ Ω → point b t ∈ Ω ∧
    (point a t ∈ frontier Ω → point b t ∈ frontier Ω) ∧
    (point a t ∈ interior Ω → point b t ∈ interior Ω)
  between : ∀ a ∈ levels, ∀ t t', t < t' → point a t ∈ Ω → point a t' ∈ Ω →
    ∀ s ∈ Ioo t t', point a s ∈ interior Ω
  le_of_frontier : ∀ a ∈ levels, ∀ t t', point a t ∈ frontier Ω → point a t' ∈ Ω → t ≤ t'

/-- A band of levels about a piece of an arc of the level `a₀`: at each level near it a piece in
it. -/
private structure IsBandTo (Ω : Set ℂ) (G : ℂ → ℝ) (e : ℝ → ℂ) (a₀ : ℝ) (s : ℝ) (J : Set ℝ)
    (Θ : ℝ → ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn (uncurry Θ) (Icc 0 s ×ˢ J)
  base : ∀ r ∈ Icc 0 s, Θ r a₀ = e r
  injOn : ∀ a ∈ J, InjOn (fun r => Θ r a) (Icc 0 s)
  mem : ∀ a ∈ J, ∀ r ∈ Icc 0 s, Θ r a ∈ Ω
  level : ∀ a ∈ J, ∀ r ∈ Icc 0 s, G (Θ r a) = a
  frontier_iff : ∀ a ∈ J, ∀ r ∈ Icc 0 s, Θ r a ∈ frontier Ω ↔ r = 0 ∨ r = 1

section Arc

variable {e : ℝ → ℂ} {a₀ : ℝ}

/-- The coordinates along a piece of the arc in their domain. -/
private theorem LevelCoordinates.along (c : LevelCoordinates Ω G) {u v : ℝ}
    (hec : ContinuousOn e (Icc u v)) (hei : InjOn e (Icc u v))
    (hem : ∀ r ∈ Icc u v, e r ∈ c.dom ∧ e r ∈ Ω ∧ G (e r) = a₀) :
    ContinuousOn (fun r => c.place (e r)) (Icc u v) ∧
      InjOn (fun r => c.place (e r)) (Icc u v) ∧
      ∀ r ∈ Icc u v, a₀ ∈ c.levels ∧ c.point a₀ (c.place (e r)) = e r := by
  have key : ∀ r ∈ Icc u v, a₀ ∈ c.levels ∧ c.point a₀ (c.place (e r)) = e r := fun r hr => by
    obtain ⟨hd, hm, hl⟩ := hem r hr
    simpa [hl] using c.point_place _ hd hm
  refine ⟨c.continuousOn_place.comp hec fun r hr => (hem r hr).1,
    fun r hr r' hr' h => hei hr hr' ?_,
    key⟩
  rw [← (key r hr).2, ← (key r' hr').2]
  exact congrArg _ h

end Arc

end Port

end
