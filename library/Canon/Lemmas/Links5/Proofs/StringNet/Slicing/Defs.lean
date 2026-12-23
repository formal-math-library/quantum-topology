/-
Plates of the plane and pictures of a part of a graph.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph
import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces
import Canon.Lemmas.Jordan.Arc
import Canon.Other.Proofs.Lemmas.Topology.Plane.KnotMap

/-!
# Pictures of a part of a graph in a piece of a disc

A piecewise-linear coloured graph with a value in a convex piece of a disc is compared with sliced
pictures. The piece is the image of the square under an orientation-preserving homeomorphism, after
which the part of the graph is a sliced picture.

## Main definitions

* `Links5.StringNet.IsPlateMap`: orientation-preserving homeomorphisms of parts of the plane.
* `Links5.StringNet.IsPictured`: the part of a graph in a piece is a sliced picture.
* `Links5.StringNet.IsDrawn`: a graph is a sliced picture up to moves of the horizontal lines.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg legsObj GraphData)
open Canon.StringNet (SlicedNet unitSquare openUnitSquare IsEmbeddedSquare)
open Canon.StringNet.SlicedNet (bottomPoint endSegment Segment PictureVertex)

universe s v u

/-! ### Plates -/

/-- A homeomorphism of a closed part `A` of the plane onto a part `B` that preserves the
orientation inside. -/
structure IsPlateMap (F : ℂ → ℂ) (A B : Set ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn F A
  /-- It is injective. -/
  injOn : InjOn F A
  /-- It is onto `B`. -/
  image_eq : F '' A = B
  /-- It preserves the orientation inside. -/
  positive : ∀ z ∈ interior A, Canon.IsPlaneOrientationPreservingAt F z

namespace IsPlateMap

variable {F G : ℂ → ℂ} {A B E : Set ℂ}

/-- It is enough that the orientation is preserved at one point inside. -/
theorem of_isPreconnected (hc : ContinuousOn F A) (hi : InjOn F A) (hB : F '' A = B)
    (hA : IsPreconnected (interior A)) {z : ℂ} (hz : z ∈ interior A)
    (h : Canon.IsPlaneOrientationPreservingAt F z) : IsPlateMap F A B :=
  ⟨hc, hi, hB, fun _ hw => h.of_isPreconnected isOpen_interior hA (hc.mono interior_subset)
    (hi.mono interior_subset) hz hw⟩

protected theorem id (A : Set ℂ) : IsPlateMap id A A :=
  ⟨continuousOn_id, injOn_id A, image_id A, fun _ _ => Canon.isPlaneOrientationPreservingAt_id _⟩

theorem congr (h : IsPlateMap F A B) (e : EqOn G F A) : IsPlateMap G A B :=
  ⟨h.continuousOn.congr e, h.injOn.congr e.symm, e.image_eq.trans h.image_eq, fun z hz =>
    (h.positive z hz).congr (e.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hz))⟩

/-- A smaller plate. -/
theorem mono (h : IsPlateMap F A B) (hE : E ⊆ A) : IsPlateMap F E (F '' E) :=
  ⟨h.continuousOn.mono hE, h.injOn.mono hE, rfl, fun z hz => h.positive z (interior_mono hE hz)⟩

theorem mapsTo (h : IsPlateMap F A B) : MapsTo F A B :=
  fun _ hz => h.image_eq ▸ mem_image_of_mem F hz

/-- The inside goes to the inside. -/
theorem mapsTo_interior (h : IsPlateMap F A B) : MapsTo F (interior A) (interior B) :=
  fun _ hz => mem_interior.2 ⟨F '' interior A,
    (image_mono interior_subset).trans h.image_eq.subset,
    Canon.isOpen_image_of_continuousOn_injOn isOpen_interior (h.continuousOn.mono interior_subset)
      (h.injOn.mono interior_subset), mem_image_of_mem F hz⟩

theorem continuousAt (h : IsPlateMap F A B) {z : ℂ} (hz : z ∈ interior A) : ContinuousAt F z :=
  h.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hz)

/-- Maps of plates are composed. -/
theorem comp (hG : IsPlateMap G B E) (hF : IsPlateMap F A B) : IsPlateMap (G ∘ F) A E := by
  refine ⟨hG.continuousOn.comp hF.continuousOn hF.mapsTo, hG.injOn.comp hF.injOn hF.mapsTo,
    by rw [image_comp, hF.image_eq, hG.image_eq], fun z hz => ?_⟩
  have hw := hF.mapsTo_interior hz
  exact (Canon.SurfaceOrientation.IsPositiveAt.comp (Canon.SurfaceOrientation.isPositiveAt_plane
    (hG.continuousAt hw) (hG.positive _ hw)) (hF.positive z hz) (hF.continuousAt hz)
    (mem_interior_iff_mem_nhds.1 hw) hG.continuousOn hG.injOn).preserves

/-- On a compact plate only the inside goes to the inside. -/
theorem mem_interior_iff (h : IsPlateMap F A B) (hA : IsCompact A) {z : ℂ} (hz : z ∈ A) :
    F z ∈ interior B ↔ z ∈ interior A := by
  refine ⟨fun hw => mem_interior.2 ⟨invFunOn F A '' interior B, ?_, ?_, F z, hw,
    h.injOn.leftInvOn_invFunOn hz⟩, fun hz' => h.mapsTo_interior hz'⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact invFunOn_mem (h.image_eq.symm.subset (interior_subset hw))
  · have hc : ContinuousOn (invFunOn F A) B :=
      h.image_eq ▸ Jordan.continuousOn_invFunOn hA h.continuousOn h.injOn
    have hi : InjOn (invFunOn F A) B := h.image_eq ▸ invFunOn_injOn_image F A
    exact Canon.isOpen_image_of_continuousOn_injOn isOpen_interior (hc.mono interior_subset)
      (hi.mono interior_subset)

/-- On a compact plate the frontier goes to the frontier, and nothing else does. -/
theorem mem_frontier_iff (h : IsPlateMap F A B) (hA : IsCompact A) {z : ℂ} (hz : z ∈ A) :
    F z ∈ frontier B ↔ z ∈ frontier A := by
  have hB : IsClosed B := h.image_eq ▸ (hA.image_of_continuousOn h.continuousOn).isClosed
  rw [hB.frontier_eq, hA.isClosed.frontier_eq]
  exact ⟨fun hw => ⟨hz, fun hz' => hw.2 (h.mapsTo_interior hz')⟩, fun hz' =>
    ⟨h.mapsTo hz, fun hw => hz'.2 ((h.mem_interior_iff hA hz).1 hw)⟩⟩

/-- An embedded square after a map of the square onto a part of it. -/
theorem isEmbeddedSquare {S : Type*} [TopologicalSpace S] {o : Canon.SurfaceOrientation S}
    {U : Set S} {h : ℂ → S} (hh : IsEmbeddedSquare o U h) {Q : Set ℂ}
    (hF : IsPlateMap F unitSquare Q) (hQ : Q ⊆ unitSquare) : IsEmbeddedSquare o U (h ∘ F) := by
  have hm : MapsTo F unitSquare unitSquare := fun _ hz => hQ (hF.mapsTo hz)
  have hi : interior unitSquare = openUnitSquare :=
    BordismPresentation.StringNets.interior_unitSquare
  refine ⟨hh.isEmbedding_comp hF.continuousOn hF.injOn hm, hh.mapsTo.comp hm, fun z hz => ?_⟩
  rw [← hi] at hz
  have hw := interior_mono hQ (hF.mapsTo_interior hz)
  exact (hh.positive _ (hi ▸ hw)).comp (hF.positive z hz) (hF.continuousAt hz)
    (mem_interior_iff_mem_nhds.1 hw) hh.continuousOn hh.injOn

end IsPlateMap

/-! ### Pictures -/

section Pictures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S]

section Value

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

/-- The part of the graph `D` in the piece `Q` of the disc `h` is a picture with the value `c`,
drawn with the legs `L` on the bottom side of the square. -/
def IsPictured (D : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (L : List (Leg C))
    (c : 𝟙_ C ⟶ legsObj L) : Prop :=
  ∃ (F : ℂ → ℂ) (N : SlicedNet C (L.map Leg.colour)), IsPlateMap F unitSquare Q ∧
    (∀ (i : ℕ) x, L[i]? = some x → F (bottomPoint L.length i) = x.point) ∧
      (topData D).Presents (h ∘ F) N ∧ N.value = c ≫ toEnds _

end Value

/-- The piecewise linear change of `[0, 1]` that carries `n` evenly spaced points to the points
`b 0, …, b (n - 1)`. -/
def bottomChange (n : ℕ) (b : ℕ → ℝ) : ℝ → ℝ :=
  Canon.nodeInterp (fun j => j / (n + 1)) (n + 1)
    fun j => if j = 0 then 0 else if j = n + 1 then 1 else b (j - 1)

/-- The first `n` positions `b` are in the open interval, from left to right. -/
def IsRow (n : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ i < n, b i ∈ Ioo (0 : ℝ) 1) ∧ ∀ i j, i < j → j < n → b i < b j

/-- The graph in the square `g` is the picture `N` up to a move of the points of each horizontal
line, after which the legs are at the points `b` of the bottom side. -/
def IsDrawn (G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)) (g : ℂ → S)
    {L : List (C × Bool)} (N : SlicedNet C L) (b : ℕ → ℝ) : Prop :=
  ∃ K : ℂ → ℂ, ContinuousOn K unitSquare ∧ (∀ z ∈ unitSquare, (K z).im = z.im) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x : ℝ => (K ⟨x, y⟩).re) (Icc 0 1) ∧
      (K ⟨0, y⟩).re = 0 ∧ (K ⟨1, y⟩).re = 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, K ⟨x, 0⟩ = ⟨bottomChange L.length b x, 0⟩) ∧ G.Presents (g ∘ K) N

/-- In the lower half of the square `g` the graph consists of the given straight segments and
vertices. -/
structure IsSlab (G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)) (g : ℂ → S)
    (segs : List (Segment C)) (verts : List (PictureVertex C)) : Prop where
  /-- Each segment is a piece of an edge. -/
  segment : ∀ s ∈ segs, ∃ e φ, G.RunsAlong g s e φ
  /-- The edges meet the lower half in the segments alone. -/
  edge_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ g '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2)) →
    ∃ s ∈ segs, ∃ u ∈ Icc (0 : ℝ) 1, G.edge e t = g (s.path u)
  /-- Each of the vertices is one of the graph. -/
  vertex : ∀ w ∈ verts, ∃ v, G.IsPictureVertex g v w
  /-- The graph has no other vertices in the lower half. -/
  vertex_mem : ∀ v, G.vertex v ∈ g '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (1 / 2)) →
    ∃ w ∈ verts, G.vertex v = g w.point

/-- The strands beside the event of a slab, from the points `b₀` of the middle line to the points
`b` of the bottom side, when `p` ends enter the event from above and `q` ends leave it. -/
def besides (l r : List (C × Bool)) (p q : ℕ) (b₀ b : ℕ → ℝ) : List (Segment C) :=
  (l.mapIdx fun i a => endSegment ⟨b₀ i, 1 / 2⟩ ⟨b i, 0⟩ a) ++
    r.mapIdx fun i a => endSegment ⟨b₀ (l.length + p + i), 1 / 2⟩ ⟨b (l.length + q + i), 0⟩ a

/-- The ends `m` that leave an event at the height `1/4`, with `l` strands on its left. -/
def leaving (l : ℕ) (x : ℝ) (b : ℕ → ℝ) (m : List (C × Bool)) (i : Fin m.length) : Segment C :=
  endSegment ⟨x, 1 / 4⟩ ⟨b (l + i), 0⟩ (m.get i)

/-- The ends `m` that enter an event at the height `1/4`, with `l` strands on its left. -/
def entering (l : ℕ) (x : ℝ) (b₀ : ℕ → ℝ) (m : List (C × Bool)) (i : Fin m.length) : Segment C :=
  endSegment ⟨b₀ (l + i), 1 / 2⟩ ⟨x, 1 / 4⟩ (m.get i)

/-- At the height `1/4` the point `x` is between the `l` strands on the left and the `r` strands on
the right. -/
def IsBetween (l r p q : ℕ) (b₀ b : ℕ → ℝ) (x : ℝ) : Prop :=
  x ∈ Ioo (0 : ℝ) 1 ∧ (∀ i < l, (b₀ i + b i) / 2 < x) ∧
    ∀ i < r, x < (b₀ (l + p + i) + b (l + q + i)) / 2

end Pictures

end Links5.StringNet

end
