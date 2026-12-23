/-
Pointed Heegaard diagrams with several basepoints, their regions, nice and admissible diagrams.
-/
import Canon.Manifold3.Heegaard
import Canon.HeegaardFloer.Hat

/-!
# Pointed Heegaard diagrams, nice diagrams and admissible diagrams

Let `(H₁, H₂)` be a Heegaard splitting of genus `g` of a space `M`, with Heegaard surface
`H₁ ∩ H₂`.  A pointed Heegaard diagram with `k ≥ 1` basepoints consists of `g + k - 1` lower
circles, `g + k - 1` upper circles and `k` basepoints on the surface.  The lower circles bound
discs in the lower handlebody `H₁`, the upper circles in the upper handlebody `H₂`; a lower and
an upper circle cross transversally wherever they meet; and every piece of the surface cut along
the lower circles, and every piece of the surface cut along the upper circles, holds exactly one
basepoint.

The two families of circles together cut the surface into regions.  A diagram is nice when
every region without a basepoint is a bigon or a square, and admissible when no non-zero
combination of regions with non-negative coefficients, avoiding the basepoints, has a boundary
made of whole circles.

## Main definitions

* `Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w`: a pointed Heegaard diagram.
* `Manifold3.IsPolygonRegion S A B n R`: the region `R` is an open disc with `n` corners.
* `Manifold3.IsNiceDiagram S α β b`: every region that avoids `b` is a bigon or a square.
* `Manifold3.IsAdmissibleDiagram S α β b`: the diagram is admissible for the basepoints `b`.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The set of the points of a family of circles: the union of their images. -/
def circleSet {ι : Type*} (γ : ι → Circle → M) : Set M :=
  ⋃ i, range (γ i)

/-- The chart `c` of the surface `S` is a *crossing chart* at the point `p` for the sets `A` and
`B`: it maps an open subset of the surface onto the open unit disc of the complex plane, the
point `p` to the centre, the points of `A` exactly to the real axis and the points of `B`
exactly to the imaginary axis.  So `A` and `B` are, near `p`, two arcs that cross at `p`. -/
def IsCrossingChart (S A B : Set M) (p : M) (c : OpenPartialHomeomorph S ℂ) : Prop :=
  c.target = Metric.ball 0 1 ∧ ((c.symm 0 : S) : M) = p ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (((c.symm z : S) : M) ∈ A ↔ z.im = 0) ∧ (((c.symm z : S) : M) ∈ B ↔ z.re = 0)

/-- The closed curves `α 0, …, α (g + k - 2)` (the lower circles), `β 0, …, β (g + k - 2)` (the
upper circles) and the points `w 0, …, w (k - 1)` (the basepoints) form a *pointed Heegaard
diagram*, of genus `g` with `k` basepoints, on the Heegaard splitting `(H₁, H₂)` of `M`.

This means: `(H₁, H₂)` is a Heegaard splitting of genus `g`; every circle is a simple closed
curve on the Heegaard surface `H₁ ∩ H₂`; the lower circles are pairwise disjoint and so are the
upper circles; every lower circle is the boundary of a disc embedded in `H₁` that meets the
Heegaard surface only along its boundary, and every upper circle bounds such a disc in `H₂`;
every point common to a lower and an upper circle has a crossing chart, in which the lower
circles are the real axis and the upper circles the imaginary axis (the circles cross
transversally wherever they meet, and they need not meet); there is at least one basepoint; the
basepoints are distinct points of the surface off all circles; every connected component of the
surface without the lower circles contains exactly one basepoint, and so does every connected
component of the surface without the upper circles.

The two handlebodies are part of the data: the lower circles are attaching circles of `H₁` and
the upper circles of `H₂`, so the diagram is a diagram of the space `M`.

See more: sarkar-wang-algorithm-heegaard-floer p.2 ; sarkar-wang-algorithm-heegaard-floer p.3
See more: manolescu-ozsvath-sarkar-combinatorial p.6
Convention: the diagram is given with attaching circles on a Heegaard splitting of the space (circles bounding discs in the two handlebodies), not by a Morse function; circles are parametrised, only their images are used; transversality is topological, by a chart at each crossing; k = 0 is excluded. -/
structure IsPointedHeegaardDiagram [T2Space M] (g k : ℕ) (H₁ H₂ : Set M)
    (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M) : Prop where
  /-- The two pieces form a Heegaard splitting of genus `g`. -/
  isHeegaardSplitting : IsHeegaardSplitting g H₁ H₂
  /-- Every lower circle is a simple closed curve. -/
  lower_isEmbedding : ∀ i, IsEmbedding (α i)
  /-- Every upper circle is a simple closed curve. -/
  upper_isEmbedding : ∀ j, IsEmbedding (β j)
  /-- The lower circles lie on the Heegaard surface. -/
  lower_subset : ∀ i, range (α i) ⊆ H₁ ∩ H₂
  /-- The upper circles lie on the Heegaard surface. -/
  upper_subset : ∀ j, range (β j) ⊆ H₁ ∩ H₂
  /-- Distinct lower circles are disjoint. -/
  lower_disjoint : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))
  /-- Distinct upper circles are disjoint. -/
  upper_disjoint : Pairwise fun j j' => Disjoint (range (β j)) (range (β j'))
  /-- Every lower circle bounds a disc embedded in the lower handlebody, which meets the
  Heegaard surface exactly along its boundary circle. -/
  lower_bounds : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u
  /-- Every upper circle bounds a disc embedded in the upper handlebody, which meets the
  Heegaard surface exactly along its boundary circle. -/
  upper_bounds : ∀ j, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β j u
  /-- A lower and an upper circle cross transversally at every common point. -/
  transverse : ∀ p ∈ circleSet α ∩ circleSet β,
    ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c
  /-- There is at least one basepoint. -/
  basepoint_pos : 0 < k
  /-- The basepoints are distinct. -/
  basepoint_injective : Function.Injective w
  /-- The basepoints lie on the Heegaard surface, off all circles. -/
  basepoint_mem : ∀ i, w i ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)
  /-- Every component of the surface without the lower circles holds exactly one basepoint. -/
  lower_component : ∀ x ∈ (H₁ ∩ H₂) \ circleSet α,
    ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) x
  /-- Every component of the surface without the upper circles holds exactly one basepoint. -/
  upper_component : ∀ x ∈ (H₁ ∩ H₂) \ circleSet β,
    ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) x

/-- The subset `R` of the surface `S` is a *polygon with `n` corners* of the pair of sets `A`,
`B` (the points of the lower circles and of the upper circles): it is a region, that is, a
connected component of the surface without `A` and `B`; it is homeomorphic to the open unit
disc; and it has exactly `n` corners.  A corner of `R` is one of the four open quarter discs at
a point common to `A` and `B`, cut out by a crossing chart at that point, which lies in `R`; a
point all four quarters of which lie in `R` gives four corners.

A *bigon* is a polygon with two corners and a *square* is a polygon with four corners.

See more: sarkar-wang-algorithm-heegaard-floer p.4 ; sarkar-wang-algorithm-heegaard-floer p.9
Convention: n is the number of corners, so the source's 2n-gon region has 2n corners here; a corner is counted once for every quarter disc at a crossing that lies in the region; the quarter discs come from crossing charts, and the count does not depend on the charts; infinitely many corners give no polygon. -/
def IsPolygonRegion (S A B : Set M) (n : ℕ) (R : Set M) : Prop :=
  (∃ y ∈ S \ (A ∪ B), R = connectedComponentIn (S \ (A ∪ B)) y) ∧
    Nonempty (R ≃ₜ Metric.ball (0 : ℂ) 1) ∧
    ∃ c : (A ∩ B : Set M) → OpenPartialHomeomorph S ℂ,
      (∀ p : (A ∩ B : Set M), IsCrossingChart S A B p (c p)) ∧
      {d : (A ∩ B : Set M) × ZMod 4 | HeegaardFloer.cornerSet (c d.1) d.2 ⊆ R}.encard = n

/-- The lower circles `α` and the upper circles `β` on the surface `S` form a *nice* diagram
with respect to the set `b` of basepoints: every region (connected component of the surface
without the circles) that contains no point of `b` is a bigon or a square.  Nothing is asked of
the regions that contain a basepoint.

For a pointed Heegaard diagram `S` is the Heegaard surface and `b` is the set of its
basepoints; for a diagram of a knot `b` consists of the basepoints of both kinds.

See more: sarkar-wang-algorithm-heegaard-floer p.5
Convention: the predicate is stated for a surface, two families of circles and a set of basepoints, and does not ask that they form a pointed Heegaard diagram. -/
def IsNiceDiagram (S : Set M) {n : ℕ} (α β : Fin n → Circle → M) (b : Set M) : Prop :=
  ∀ y ∈ S \ (circleSet α ∪ circleSet β),
    Disjoint (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) b →
      IsPolygonRegion S (circleSet α) (circleSet β) 2
          (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y) ∨
        IsPolygonRegion S (circleSet α) (circleSet β) 4
          (connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y)

/-- The function `φ` is a *periodic domain* of the surface `S` with the points `A` of the lower
circles and `B` of the upper circles, avoiding the points of `b`: it is constant on every
region, so that it gives an integer multiplicity to every region; it vanishes at the points of
`b`; and its boundary along the lower circles has no end points, which at every point common to
`A` and `B` reads: in a crossing chart, the alternating sum of the multiplicities of the four
quarters, taken in their order around the point, is zero; that is, the two pairs of opposite
quarters have the same sum. -/
def IsPeriodicDomain (S A B b : Set M) (φ : M → ℤ) : Prop :=
  (∀ x ∈ S \ (A ∪ B), ∀ y ∈ connectedComponentIn (S \ (A ∪ B)) x, φ y = φ x) ∧
    (∀ y ∈ b, φ y = 0) ∧
    ∀ p ∈ A ∩ B, ∀ c, IsCrossingChart S A B p c →
      ∀ q : ZMod 4 → M, (∀ j, q j ∈ HeegaardFloer.cornerSet c j) →
        ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0

/-- The lower circles `α` and the upper circles `β` on the surface `S` form an *admissible*
diagram with respect to the set `b` of basepoints: every periodic domain that avoids the
basepoints and has no negative multiplicity is zero.  A periodic domain that avoids the
basepoints is a domain from a generator to itself with multiplicity zero at the basepoints: an
integer on every region, zero on the regions of the basepoints, whose boundary along the lower
circles has no end points; sums of pieces of the surface cut along the lower circles and of
pieces of the surface cut along the upper circles have such a boundary.  Equivalently, every
non-zero periodic domain that avoids the basepoints has a positive and a negative multiplicity.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: periodic domains are Sarkar and Wang's domains from a generator to itself, the same for all generators, used also when there is none, as in the usual form of admissibility; they include the sums a_i A_i + b_i B_i of Manolescu–Ozsváth–Sarkar; a domain is given by its multiplicities off the circles. -/
def IsAdmissibleDiagram (S : Set M) {n : ℕ} (α β : Fin n → Circle → M) (b : Set M) : Prop :=
  ∀ φ : M → ℤ, IsPeriodicDomain S (circleSet α) (circleSet β) b φ →
    (∀ y ∈ S \ (circleSet α ∪ circleSet β), 0 ≤ φ y) →
      ∀ y ∈ S \ (circleSet α ∪ circleSet β), φ y = 0

end Manifold3
