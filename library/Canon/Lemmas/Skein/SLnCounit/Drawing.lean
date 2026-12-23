/-
Drawings of webs in the cube.
-/
import Canon.RibbonGraph.Boundary
import Canon.Skein.SLn.Web
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Drawings of webs in the cube

The combinatorics of a web in the thickened half-plane is a net: loops and edges, every end of an
edge being attached to one of the ordered end points on the wall or to one of the `n`-valent
sinks and sources.  A reading of a net gives the loops and edges as continuously differentiable
framed curves of the cube whose wall is the level `1/2`, with their velocities; a drawing gives
them as smooth framed curves.  A drawing is shaped when it is straight with constant framing near
the ends of the edges, and the drawings that are close to a reading of a web, with velocities and
framings, form a convex set of drawings of webs.

## Main definitions

* `Skein.SLnCounit.Net`: the combinatorics.
* `Skein.SLnCounit.Reading`, `Skein.SLnCounit.Reading.IsWeb`: readings of webs.
* `Skein.SLnCounit.Drawing`, `Skein.SLnCounit.Drawing.IsShaped`: shaped drawings.
* `Skein.SLnCounit.Reading.Near`: a drawing is close to a reading.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

/-- The combinatorics of a web with ordered end points: every end of an edge is attached to an
end point or to a vertex, every end point has one edge, and every vertex has `n` ends, all tails
or all heads. -/
structure Net (n : ℕ) where
  /-- The number of loops. -/
  loops : ℕ
  /-- The number of edges. -/
  edges : ℕ
  /-- The number of vertices. -/
  vertices : ℕ
  /-- The number of end points. -/
  ends : ℕ
  /-- What an end of an edge is attached to. -/
  attach : Fin edges × Bool → Fin ends ⊕ Fin vertices
  /-- The end of an edge at an end point. -/
  freeEnd : Fin ends → Fin edges × Bool
  attach_eq_inl : ∀ x i, attach x = .inl i ↔ freeEnd i = x
  /-- Whether a vertex has heads, `true`, or tails, `false`. -/
  kind : Fin vertices → Bool
  side_eq : ∀ x v, attach x = .inr v → x.2 = kind v
  card_legs : ∀ v, {x | attach x = .inr v}.ncard = n

/-- The legs of a vertex. -/
def Net.legs {n : ℕ} (N : Net n) (v : Fin N.vertices) : Set (Fin N.edges × Bool) :=
  {x | N.attach x = .inr v}

/-- Loops and edges of a net as framed curves of space, with their velocities. -/
structure Reading {n : ℕ} (N : Net n) where
  /-- The loops. -/
  loop : Fin N.loops → ℝ → ℝ × ℝ × ℝ
  /-- The velocities of the loops. -/
  loopVel : Fin N.loops → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the loops. -/
  loopFraming : Fin N.loops → ℝ → ℝ × ℝ × ℝ
  /-- The edges, from the tail at `0` to the head at `1`. -/
  edge : Fin N.edges → ℝ → ℝ × ℝ × ℝ
  /-- The velocities of the edges. -/
  edgeVel : Fin N.edges → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the edges. -/
  edgeFraming : Fin N.edges → ℝ → ℝ × ℝ × ℝ

namespace Reading

variable {n : ℕ} {N : Net n} (γ : Reading N)

/-- The point of an end of an edge. -/
def pos (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  γ.edge x.1 (endTime x.2)

/-- The velocity at an end of an edge. -/
def vel (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  γ.edgeVel x.1 (endTime x.2)

/-- The framing at an end of an edge. -/
def frame (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  γ.edgeFraming x.1 (endTime x.2)

/-- The conditions on the points, velocities and framings of a reading that are stable under
small changes in the presence of the conditions of shape: the curves lie in the cube, are
embedded and disjoint except at the vertices, and are transversal to their framings; the
velocities at a vertex are in general position seen along the framing; the end points have
increasing first coordinates. -/
structure IsEmbedded : Prop where
  loop_mem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ.loop i s ∈ openCube
  edge_mem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, γ.edge j s ∈ openCube
  loop_independent : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![γ.loopVel i s, γ.loopFraming i s]
  edge_independent : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![γ.edgeVel j s, γ.edgeFraming j s]
  loop_injective : ∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    γ.loop i s = γ.loop i' s' → i = i' ∧ (s = s' ∨ |s - s'| = 1)
  loop_edge : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ.loop i s ≠ γ.edge j s'
  edge_injective : ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    γ.edge j s = γ.edge j' s' → (j = j' ∧ s = s') ∨
      ∃ e e' v, s = endTime e ∧ s' = endTime e' ∧ N.attach (j, e) = .inr v ∧
        N.attach (j', e') = .inr v
  generic : ∀ x y v, N.attach x = .inr v → N.attach y = .inr v → x ≠ y →
    ∀ a r : ℝ, 0 < a → γ.vel y ≠ a • γ.vel x + r • γ.frame x
  end_order : StrictMono fun i => (γ.pos (N.freeEnd i)).1

/-- The conditions on a reading that are kept by convex combinations: ends at one vertex coincide
with their framings, the end points lie on the level `1/2` with framings along the first
coordinate, and the rest lies below. -/
structure IsPlaced : Prop where
  loop_periodic : ∀ i s, γ.loop i (s + 1) = γ.loop i s
  loopVel_periodic : ∀ i s, γ.loopVel i (s + 1) = γ.loopVel i s
  loopFraming_periodic : ∀ i s, γ.loopFraming i (s + 1) = γ.loopFraming i s
  joined : ∀ x y v, N.attach x = .inr v → N.attach y = .inr v →
    γ.pos x = γ.pos y ∧ γ.frame x = γ.frame y
  end_level : ∀ i, (γ.pos (N.freeEnd i)).2.2 = 1 / 2
  end_framing : ∀ i, ∃ r : ℝ, 0 < r ∧ γ.frame (N.freeEnd i) = (r, 0, 0)
  loop_below : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (γ.loop i s).2.2 < 1 / 2
  edge_below : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ e i, s = endTime e → N.attach (j, e) ≠ .inl i) → (γ.edge j s).2.2 < 1 / 2

/-- **A reading of a web**: continuously differentiable curves with continuous framings which are
placed and embedded. -/
structure IsWeb : Prop extends IsEmbedded γ, IsPlaced γ where
  loop_continuous : ∀ i, Continuous (γ.loopVel i)
  loopFraming_continuous : ∀ i, Continuous (γ.loopFraming i)
  loop_hasDeriv : ∀ i s, HasDerivAt (γ.loop i) (γ.loopVel i s) s
  edge_continuous : ∀ j, ContinuousOn (γ.edgeVel j) (Icc 0 1)
  edgeFraming_continuous : ∀ j, ContinuousOn (γ.edgeFraming j) (Icc 0 1)
  edge_hasDeriv : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (γ.edge j) (γ.edgeVel j s) (Icc 0 1) s

end Reading

/-- Loops and edges of a net as framed curves of space, defined on the whole line. -/
structure Drawing {n : ℕ} (N : Net n) where
  /-- The loops. -/
  loop : Fin N.loops → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the loops. -/
  loopFraming : Fin N.loops → ℝ → ℝ × ℝ × ℝ
  /-- The edges, from the tail at `0` to the head at `1`. -/
  edge : Fin N.edges → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the edges. -/
  edgeFraming : Fin N.edges → ℝ → ℝ × ℝ × ℝ

namespace Drawing

variable {n : ℕ} {N : Net n} (D : Drawing N)

/-- The reading of a drawing, with the derivatives as velocities. -/
def reading : Reading N where
  loop := D.loop
  loopVel i := deriv (D.loop i)
  loopFraming := D.loopFraming
  edge := D.edge
  edgeVel j := deriv (D.edge j)
  edgeFraming := D.edgeFraming

/-- The drawing is smooth. -/
structure IsSmooth : Prop where
  loop_contDiff : ∀ i, ContDiff ℝ ∞ (D.loop i)
  loopFraming_contDiff : ∀ i, ContDiff ℝ ∞ (D.loopFraming i)
  edge_contDiff : ∀ j, ContDiff ℝ ∞ (D.edge j)
  edgeFraming_contDiff : ∀ j, ContDiff ℝ ∞ (D.edgeFraming j)

/-- **A shaped drawing**: smooth, placed, straight with constant framing near the ends of the
edges, and leaving the level `1/2` transversally at the end points. -/
structure IsShaped : Prop extends IsSmooth D where
  placed : D.reading.IsPlaced
  straight : ∃ δ > (0 : ℝ), ∀ x : Fin N.edges × Bool, ∀ s, |s - endTime x.2| ≤ δ →
    D.edge x.1 s = D.reading.pos x + (s - endTime x.2) • D.reading.vel x ∧
      D.edgeFraming x.1 s = D.reading.frame x
  end_outward : ∀ i, 0 < outward (N.freeEnd i).2 * (D.reading.vel (N.freeEnd i)).2.2

/-- **A drawing of a web**: a shaped drawing whose curves are embedded. -/
structure IsGood : Prop extends IsShaped D where
  embedded : D.reading.IsEmbedded

end Drawing

/-- The drawing `D` is `m`-close to the reading `γ` with its velocities and framings. -/
def Reading.Near {n : ℕ} {N : Net n} (γ : Reading N) (m : ℝ) (D : Drawing N) : Prop :=
  (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, dist (D.loop i s) (γ.loop i s) < m ∧
    dist (deriv (D.loop i) s) (γ.loopVel i s) < m ∧
    dist (D.loopFraming i s) (γ.loopFraming i s) < m) ∧
  ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, dist (D.edge j s) (γ.edge j s) < m ∧
    dist (deriv (D.edge j) s) (γ.edgeVel j s) < m ∧
    dist (D.edgeFraming j s) (γ.edgeFraming j s) < m

end Skein.SLnCounit

end
