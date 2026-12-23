/-
Neighbourhoods of the pieces of a graph.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueBox
import Canon.Lemmas.Links5.Proofs.StringNet.LimitClass

/-!
# Neighbourhoods of the pieces of a graph

Every edge of a graph is cut into `N` equal windows. The places where windows of one edge meet, and
the vertices, are the centres. A frame consists of sets around the vertices, around the first and
the last quarter of every window and around its middle half, which meet only where the pieces do.

## Main definitions

* `Links5.StringNet.centre`: the place at which a window starts.
* `Links5.StringNet.IsFrame`: sets around the pieces of a graph.
* `Links5.StringNet.frameWindow`: the set around a window.
* `Links5.StringNet.FitsFrame`: positions in the sets of a frame.
* `Links5.StringNet.IsFrameDisc`: a small disc around a centre.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData unitSquare)
open BordismPresentation.StringNets (squareCentre centredBox)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The place at which the window number `i` of an edge starts: a vertex or a place on the edge. -/
def centre (D : GraphData C S) (N : ℕ) (e : Fin D.numEdges) (i : ℕ) :
    Fin D.numVertices ⊕ Fin D.numEdges × ℕ :=
  if i = 0 then .inl (D.source e) else if i = N then .inl (D.target e) else .inr (e, i)

variable [TopologicalSpace S]

/-- Sets `V` around the vertices, `A` around the first (`false`) and the last (`true`) quarters of
the windows and `B` around their middle halves meet only where the pieces of the graph do. -/
structure IsFrame (D : GraphData C S) (N : ℕ) (V : Fin D.numVertices → Set S)
    (A : Fin D.numEdges → ℕ → Bool → Set S) (B : Fin D.numEdges → ℕ → Set S) : Prop where
  /-- The sets around the vertices are open. -/
  isOpen : ∀ v, IsOpen (V v)
  /-- Those of different vertices are disjoint. -/
  eq_of_vertex : ∀ v w, (V v ∩ V w).Nonempty → v = w
  /-- A vertex is near the ends of windows there alone. -/
  vertex_end : ∀ v e, ∀ i < N, ∀ s : Bool, (V v ∩ A e i s).Nonempty →
    centre D N e (i + s.toNat) = .inl v
  /-- It is not near the middle of a window. -/
  vertex_middle : ∀ v e, ∀ i < N, Disjoint (V v) (B e i)
  /-- Ends of windows are near one another at one centre alone. -/
  end_end : ∀ e e', ∀ i < N, ∀ i' < N, ∀ s s' : Bool, (A e i s ∩ A e' i' s').Nonempty →
    centre D N e (i + s.toNat) = centre D N e' (i' + s'.toNat)
  /-- The middle of a window is near no other window. -/
  middle_end : ∀ e e', ∀ i < N, ∀ i' < N, ∀ s, (B e i ∩ A e' i' s).Nonempty → e = e' ∧ i = i'
  /-- The middles of different windows are not near one another. -/
  middle_middle : ∀ e e', ∀ i < N, ∀ i' < N, (B e i ∩ B e' i').Nonempty → e = e' ∧ i = i'

/-- The set around a window. -/
def frameWindow {n : ℕ} (A : Fin n → ℕ → Bool → Set S) (B : Fin n → ℕ → Set S) (e : Fin n) (i : ℕ) :
    Set S :=
  B e i ∪ ⋃ s, A e i s

/-- The positions stay in the sets of a frame. -/
structure FitsFrame {n m : ℕ} (N : ℕ) (V : Fin n → Set S) (A : Fin m → ℕ → Bool → Set S)
    (B : Fin m → ℕ → Set S) (p : (Fin n → S) × (Fin m → ℝ → S)) : Prop where
  /-- The vertices. -/
  vertex : ∀ v, p.1 v ∈ V v
  /-- The first quarters of the windows. -/
  start : ∀ e, ∀ i < N, MapsTo (p.2 e) (Icc (i / N) ((i + 1 / 4) / N)) (A e i false)
  /-- The middle halves. -/
  middle : ∀ e, ∀ i < N, MapsTo (p.2 e) (Icc ((i + 1 / 4) / N) ((i + 3 / 4) / N)) (B e i)
  /-- The last quarters. -/
  finish : ∀ e, ∀ i < N, MapsTo (p.2 e) (Icc ((i + 3 / 4) / N) ((i + 1) / N)) (A e i true)

omit [TopologicalSpace S] in
/-- The windows of positions that fit a frame stay in the sets around them. -/
theorem FitsFrame.mapsTo_window {n m N : ℕ} {V : Fin n → Set S} {A : Fin m → ℕ → Bool → Set S}
    {B : Fin m → ℕ → Set S} {p : (Fin n → S) × (Fin m → ℝ → S)} (h : FitsFrame N V A B p)
    {e : Fin m} {i : ℕ} (hi : i < N) :
    MapsTo (p.2 e) (Icc (i / N) ((i + 1) / N)) (frameWindow A B e i) := fun t ht => by
  rcases le_total t ((i + 1 / 4) / N) with h1 | h1
  · exact .inr (mem_iUnion.2 ⟨false, h.start e i hi ⟨ht.1, h1⟩⟩)
  rcases le_total t ((i + 3 / 4) / N) with h2 | h2
  · exact .inl (h.middle e i hi ⟨h1, h2⟩)
  · exact .inr (mem_iUnion.2 ⟨true, h.finish e i hi ⟨h2, ht.2⟩⟩)

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- A piecewise-linear disc in `U` has the windows at the centre `c` near its middle, and contains
no other vertex and no whole edge. -/
structure IsFrameDisc (σ : SurfaceOrientation S) (U : Set S) (D : GraphData C S) (N : ℕ)
    (V : Fin D.numVertices → Set S) (A : Fin D.numEdges → ℕ → Bool → Set S)
    (B : Fin D.numEdges → ℕ → Set S) (c : Fin D.numVertices ⊕ Fin D.numEdges × ℕ) (g : ℂ → S) :
    Prop where
  /-- It is a disc. -/
  isEmbeddedDisc : IsEmbeddedDisc σ U g
  /-- The vertex, if the centre is one, is near the middle. -/
  vertex : ∀ v, c = .inl v → V v ⊆ g '' interior (centredBox squareCentre (1 / 8))
  /-- The windows at the centre are near the middle. -/
  window : ∀ e, ∀ i < N, ∀ s : Bool, centre D N e (i + s.toNat) = c →
    frameWindow A B e i ⊆ g '' interior (centredBox squareCentre (1 / 8))
  /-- There is at most one vertex in the disc. -/
  eq_of_vertex : ∀ v w, (V v ∩ g '' unitSquare).Nonempty → (V w ∩ g '' unitSquare).Nonempty → v = w
  /-- Every edge has a window outside the disc. -/
  exists_disjoint : ∀ e, ∃ i < N, Disjoint (frameWindow A B e i) (g '' unitSquare)

end Links5.StringNet
