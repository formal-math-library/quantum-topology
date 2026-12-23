/-
The links attached to trivalent graphs embedded in the 3-sphere: one component for each edge,
Borromean rings at each vertex, every framing `+1`; after Ohtsuki and Garoufalidis–Ohtsuki.
-/
import Canon.Clasper.Graph
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# Links attached to embedded trivalent graphs

A Chinese manifold character is a trivalent graph `Γ` with a cyclic order of the three half edges
at every vertex.  An embedding of `Γ` in the 3-sphere, with its standard orientation
`Manifold.sphereOrientation 3`, is given by a regular neighbourhood in a surface through it: a
graph clasper without leaves and without disk-leaves, whose nodes are oriented discs around the
vertices and whose edges are bands along the edges of `Γ`, attached preserving the orientations
of the discs, except that a marked edge carries a half twist.  The link `L_Γ` attached to `Γ` has
one component for each edge: a knot that runs along the band as two parallel strands and turns
back at each of the two ends, and the three turns at a vertex form a Borromean-rings tangle in
the thickened disc of the vertex.  Each component is framed by `+1`.

In the standard model of a node the three turns are the parts in the disc of the three Borromean
rings `Clasper.stdTube`; each of them leaves the disc at the two points `(0, 2 ± i√3)` of its
slot, and the strands go on from there along the band, one on each side of its middle plane
`Im ζ = 0`.  Every vertex carries the tangle of the one hand of the figure, seen in a chart that
preserves the orientation of the 3-sphere.

## Main definitions

* `Clasper.stdTurn`: the turn at slot `0`.
* `Clasper.IsStrandPair S`: `S` is a pair of strands along the half of the standard band next to
  the disc.
* `Clasper.GraphClasper.IsTrivalentGraphLink G ends marked T`: the link framed by the tube
  `T` is the link attached to the vertex-oriented trivalent graph `ends` embedded by the ribbon
  neighbourhood `G`, with marked edges `marked`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Clasper

/-- The turn of a strand pair at slot `0` of the standard disc: the part `π/3 ≤ t ≤ 5π/3` of the
standard Borromean ring `t ↦ stdTube (t, 0)`, which is the part in `Re ζ ≤ 2`.  The rotations of
the turn to the three slots form a Borromean-rings tangle: the turn at a slot passes over the one
at the next slot counterclockwise and under the one at the slot before. -/
def stdTurn : Set (ℝ × ℂ) :=
  (fun t : ℝ => stdTube (t, 0)) '' Icc (Real.pi / 3) (5 * Real.pi / 3)

/-- The set `S` is a pair of strands along the half `2 ≤ Re ζ ≤ 13/5` of the standard band next
to the disc: the graphs over `Re ζ` of continuous curves in the thickened band, one starting at
`(0, 2 + i√3)` and staying in `Im ζ > 0`, the other starting at `(0, 2 - i√3)` and staying in
`Im ζ < 0`.  The middle plane `Im ζ = 0` separates the two strands, so they are not braided and
are isotopic to two parallel segments. -/
def IsStrandPair (S : Set (ℝ × ℂ)) : Prop :=
  ∃ f g : Bool → ℝ → ℝ,
    (∀ b, ContinuousOn (f b) (Icc 2 (13 / 5)) ∧ ContinuousOn (g b) (Icc 2 (13 / 5))) ∧
    (∀ b, f b 2 = 0 ∧ g b 2 = if b then Real.sqrt 3 else -Real.sqrt 3) ∧
    (∀ b, ∀ s ∈ Icc (2 : ℝ) (13 / 5), |f b s| < 1) ∧
    (∀ s ∈ Icc (2 : ℝ) (13 / 5), g true s ∈ Ioo 0 (11 / 5) ∧ g false s ∈ Ioo (-(11 / 5)) 0) ∧
    S = ⋃ b, (fun s => (f b s, (⟨s, g b s⟩ : ℂ))) '' Icc 2 (13 / 5)

/-- `G.IsTrivalentGraphLink ends marked T` says that the framed link given by the link `L` and the
tube `T` is a **link `L_Γ` attached to a trivalent graph** `Γ` in the 3-sphere with its standard
orientation, with ribbon neighbourhood `G`; `ends` matches the three slots of each vertex,
counted counterclockwise on its oriented disc, with the ends of the edges.  It says that

* `G` has no leaf and no disk-leaf, so a disc for each vertex and a band for each edge; loops,
  multiple edges and the empty graph are allowed;
* some star charts of `G`, positive in the 3-sphere, have the incidences `ends` and attach the
  band of every unmarked edge preserving the orientations of its end discs, that of a marked edge
  with a half twist;
* the components of `L` correspond to the edges by a bijection `σ`;
* in these charts a component runs along its edge: at each end the turn in the disc, rotated to
  the slot, and two separated strands along half the band, so around each vertex the three
  strands form the Borromean-rings tangle of the figure;
* `T` agrees with the orientation and frames each component with `+1`.

Without marked edges it is the link of the vertex-oriented graph `ends` of the source.

See more: garoufalidis-ohtsuki-finite-type-3 p.5
See more: garoufalidis-ohtsuki-finite-type-3 p.6
Convention: `marked` is the source's marking (half twists, p.6); the figure's hand: in positive charts each turn is over the next counterclockwise; `+1`: positive parallel homologous to meridian. -/
def GraphClasper.IsTrivalentGraphLink
    (G : GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool)
    (marked : Fin G.numEdges → Bool) {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    Prop :=
  G.numLeaves = 0 ∧ G.numDiskLeaves = 0 ∧
  T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ i, T.HasFraming i 1) ∧
  ∃ (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ →
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (σ : Fin m ≃ Fin G.numEdges) (S : Fin G.numNodes × Fin 3 → Set (ℝ × ℂ)),
    IsAtlas (Manifold.sphereOrientation 3) ∅ G.leaf G.diskLeaf G.node G.edge ends marked χ ∧
    (∀ a, IsStrandPair (S a)) ∧
    ∀ i, range (L i) = ⋃ a ∈ {a | (ends (Sum.inr (Sum.inr a))).1 = σ i},
      χ (Sum.inr (Sum.inr a.1)) '' (slotRot a.2 '' (stdTurn ∪ S a))

end Clasper
