/-
The manifold glued from a trisection diagram, recognised inside a manifold.
-/
import Canon.Manifold3.SmoothHandlebody
import Canon.Trisection.Manifold

/-!
# The manifold glued from a trisection diagram

The 4-manifold of a trisection diagram is glued from the surface thickened by a disc, three
handlebodies thickened by an interval and three 4-dimensional 1-handlebodies.  The disc is the
triangle circumscribed about the unit circle of the plane whose sides are perpendicular to the
three colours.

## Main definitions

* `HandleCalculus.triangle`, `HandleCalculus.vertex`, `HandleCalculus.stripPoint`: the disc, its
  vertices and the strips along its sides.
* `HandleCalculus.IsGluedFrom`: the manifold is glued from the pieces.
* `HandleCalculus.IsSpread`: the pieces of a diagram with thickened faces.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector halfDisc model)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The triangle about the unit circle with the sides perpendicular to the three colours. -/
def triangle : Set E2 :=
  {w | ∀ c : Fin 3, inner ℝ w (polar 1 (2 * π * (c : ℝ) / 3)) ≤ 1}

/-- The vertex of the triangle between the sides `c` and `c + 1`. -/
def vertex (c : Fin 3) : E2 :=
  polar 2 (2 * π * (c : ℝ) / 3 + π / 3)

/-- The point at the height `s` over the point `t` of the side `c`, which runs counterclockwise
for `-1 ≤ t ≤ 1`. -/
def stripPoint (c : Fin 3) (s t : ℝ) : E2 :=
  polar (1 + s) (2 * π * (c : ℝ) / 3) + polar (√3 * t) (2 * π * (c : ℝ) / 3 + π / 2)

/-- The oriented 4-manifold `X` is **glued from the diagram** `T`: the thickened surface `Φ` on the
triangle, the thickened handlebodies `h c`, attached to it along their collars `κ c`, the belt
circles going to the curves, and the 1-handlebodies `f c`, with corners `e c` at the vertices. -/
structure IsGluedFrom (T : Trisection.Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4))
    (Φ : T.surface.carrier × E2 → X.carrier) (h : Fin 3 → E3 × ℝ → X.carrier)
    (f : Fin 3 → E4 → X.carrier) (κ : Fin 3 → T.surface.carrier × ℝ → E3)
    (e : Fin 3 → T.surface.carrier × E2 → E4) : Prop where
  /-- The surface is thickened by the plane. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- The thickening is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- It preserves orientation. -/
  preserves :
    (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ
  /-- The handlebodies are thickened by the interval. -/
  isLocalDiffeomorphOn_handle : ∀ c, IsLocalDiffeomorphOn ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (h c)
    (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
  /-- They are embedded. -/
  injOn_handle : ∀ c, InjOn (h c) (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
  /-- The surface has a collar in the handlebody. -/
  isLocalDiffeomorph_collar : ∀ c, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (κ c)
  /-- The collar is embedded. -/
  injective_collar : ∀ c, Injective (κ c)
  /-- It points into the handlebody. -/
  collar_mem_iff : ∀ c x s, κ c (x, s) ∈ Manifold3.smoothHandlebody T.genus ↔ 0 ≤ s
  /-- It begins at the boundary. -/
  range_collar : ∀ c, range (fun x => κ c (x, 0)) = frontier (Manifold3.smoothHandlebody T.genus)
  /-- The curves are the belt circles: the parts `0 < y` of the planes through the centres of the
  holes. -/
  belt : ∀ c, ∃ σ : Equiv.Perm (Fin T.genus), ∀ i, range (fun u => κ c (T.curve c i u, 0)) =
    {q ∈ frontier (Manifold3.smoothHandlebody T.genus) |
      q 0 = -1 + (2 * (σ i : ℝ) + 1) / T.genus ∧ 0 < q 1}
  /-- The thickened handlebodies are attached to the sides of the triangle. -/
  attach : ∀ c x s t, 0 ≤ s → s < 1 → |t| ≤ 1 → h c (κ c (x, s), t) = Φ (x, stripPoint c s t)
  /-- The 1-handlebodies. -/
  continuousOn_model : ∀ c, ContinuousOn (f c) (model (T.k c))
  /-- They are embedded. -/
  injOn_model : ∀ c, InjOn (f c) (model (T.k c))
  /-- They are smooth outside a surface in the boundary. -/
  isLocalDiffeomorphOn_model : ∀ c,
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f c) (model (T.k c) \ e c '' (univ ×ˢ {0}))
  /-- The surface has a half tube in the model. -/
  isLocalDiffeomorphOn_corner : ∀ c,
    IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (e c) (univ ×ˢ halfDisc)
  /-- The half tube is embedded. -/
  injOn_corner : ∀ c, InjOn (e c) (univ ×ˢ halfDisc)
  /-- Its axis is in the boundary. -/
  corner_mem : ∀ c x w, w ∈ halfDisc → e c (x, w) ∈ model (T.k c) ∧
    (e c (x, w) ∈ frontier (model (T.k c)) ↔ w 1 = 0)
  /-- Near the surface the straight angle is closed to the sector at the vertex. -/
  apply_corner : ∃ ρ > 0, ∀ c x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π →
    f c (e c (x, polar r θ)) =
      Φ (x, vertex c + polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))
  /-- The boundary of the model is two copies of the handlebody. -/
  image_frontier : ∀ c, f c '' frontier (model (T.k c)) =
    h c '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
      h (c + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1})
  /-- The thickened handlebodies meet the thickened surface only where they are attached. -/
  inter_surface : ∀ c, h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∩
      Φ '' (univ ×ˢ triangle) =
    h c '' (frontier (Manifold3.smoothHandlebody T.genus) ×ˢ Icc (-1) 1)
  /-- They meet each other only there. -/
  inter_handle : ∀ c d, c ≠ d → h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∩
    h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ⊆ Φ '' (univ ×ˢ triangle)
  /-- The 1-handlebodies meet the rest in their boundaries only. -/
  inter_rest : ∀ c, f c '' model (T.k c) ∩ (Φ '' (univ ×ˢ triangle) ∪
      ⋃ d, h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)) =
    f c '' frontier (model (T.k c))
  /-- They are disjoint. -/
  disjoint_model : ∀ c d, c ≠ d → Disjoint (f c '' model (T.k c)) (f d '' model (T.k d))
  /-- The pieces cover. -/
  iUnion_eq : Φ '' (univ ×ˢ triangle) ∪
      ⋃ c, (h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∪ f c '' model (T.k c)) =
    univ

/-- The half strip along the side `c` of the triangle. -/
def halfStrip (c : Fin 3) : Set E2 :=
  {w | 1 ≤ inner ℝ w (polar 1 (2 * π * (c : ℝ) / 3)) ∧
    |inner ℝ w (polar 1 (2 * π * (c : ℝ) / 3 + π / 2))| ≤ √3}

/-- The points of the triangle and those at a distance less than `ρ` from its vertices. -/
def nearTriangle (ρ : ℝ) : Set E2 :=
  triangle ∪ ⋃ d, ball (vertex d) ρ

/-- The pieces of a diagram with **thickened faces**: in the tube `Φ`, over the triangle and the
discs of radius `ρ` about its vertices, the pieces are the sectors, and the face between the pieces
`c + 2` and `c` outside the triangle is thickened by `h c`, which in the tube is the strip along the
side `c`. -/
structure IsSpread (T : Trisection.Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4))
    (Φ : T.surface.carrier × E2 → X.carrier) (h : Fin 3 → E3 × ℝ → X.carrier)
    (κ : Fin 3 → T.surface.carrier × ℝ → E3) (piece : Fin 3 → Set X.carrier) (ρ : ℝ) : Prop where
  /-- The discs have a positive radius. -/
  rho_pos : 0 < ρ
  /-- They are small. -/
  rho_le : ρ ≤ 1 / 2
  /-- The surface is thickened by the plane. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- The thickening is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- The faces are thickened by the interval. -/
  isLocalDiffeomorphOn_handle : ∀ c, IsLocalDiffeomorphOn ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (h c)
    (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
  /-- They are embedded. -/
  injOn_handle : ∀ c, InjOn (h c) (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1)
  /-- The surface has a collar in the handlebody. -/
  isLocalDiffeomorph_collar : ∀ c, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (κ c)
  /-- The collar is embedded. -/
  injective_collar : ∀ c, Injective (κ c)
  /-- It points into the handlebody. -/
  collar_mem_iff : ∀ c x s, κ c (x, s) ∈ Manifold3.smoothHandlebody T.genus ↔ 0 ≤ s
  /-- It begins at the boundary. -/
  range_collar : ∀ c, range (fun x => κ c (x, 0)) = frontier (Manifold3.smoothHandlebody T.genus)
  /-- In the tube the thickened faces are the strips. -/
  attach : ∀ c x s t, 0 ≤ s → s < 1 → |t| ≤ 1 → h c (κ c (x, s), t) = Φ (x, stripPoint c s t)
  /-- The pieces are closed. -/
  isClosed_piece : ∀ c, IsClosed (piece c)
  /-- They cover. -/
  iUnion_piece : ⋃ c, piece c = univ
  /-- In the tube they are the sectors. -/
  mem_piece_iff : ∀ c x w, w ∈ nearTriangle ρ → (Φ (x, w) ∈ piece c ↔ w ∈ sector c)
  /-- A thickened face lies on both sides of the face. -/
  handle_mem_piece : ∀ c, ∀ y ∈ Manifold3.smoothHandlebody T.genus, ∀ t ∈ Icc (-1 : ℝ) 1,
    (h c (y, t) ∈ piece c ↔ 0 ≤ t) ∧ (h c (y, t) ∈ piece (c + 2) ↔ t ≤ 0) ∧
      h c (y, t) ∉ piece (c + 1)
  /-- Near the triangle the thickened faces are the strips. -/
  mem_handle_iff : ∀ c x w, w ∈ nearTriangle ρ →
    (Φ (x, w) ∈ h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ↔ w ∈ halfStrip c)
  /-- The thickened faces meet over the triangle only. -/
  inter_handle : ∀ c d, c ≠ d → h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∩
    h d '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ⊆ Φ '' (univ ×ˢ triangle)
  /-- The pieces meet in the faces. -/
  inter_piece : ∀ c, piece (c + 2) ∩ piece c ⊆
    h c '' (Manifold3.smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∪ Φ '' (univ ×ˢ triangle)

end HandleCalculus

end
