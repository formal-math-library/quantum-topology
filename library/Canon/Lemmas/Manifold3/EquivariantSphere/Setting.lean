/-
Spheres, traces and fills in the polyhedron of a locally finite set of tetrahedra.
-/
import Canon.Manifold3.Irreducible
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Card

/-!
# The setting of the equivariant sphere theorem

A set `T` of four-element sets of vertices spans a polyhedron in barycentric coordinates.  The
trace of a sphere on the triangles is a finite system of arcs and circles; on the rim of each
tetrahedron it consists of circles.  Each circle gets the region which misses a marker of its
tetrahedron and a depth, deeper for larger regions; the fill of the trace is made of the walls over
the circles and the caps over their regions, both radial from the barycentres.

## Main definitions

* `EquivariantSphere.cell`, `EquivariantSphere.rim`, `EquivariantSphere.polyhedron`,
  `EquivariantSphere.radial`: the polyhedron and its radial coordinates.
* `EquivariantSphere.IsManifoldComplex`, `EquivariantSphere.IsColourable`: the hypotheses on `T`.
* `EquivariantSphere.IsTrace`, `EquivariantSphere.IsFillData`, `EquivariantSphere.fill`: traces
  and fills.
* `EquivariantSphere.IsBadSphere`, `EquivariantSphere.IsRadialNear`,
  `EquivariantSphere.HasBadFill`: bicollared spheres which bound no ball.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type*}

/-- The closed simplex on a set of vertices, in barycentric coordinates. -/
def cell (s : Finset V) : Set (V → ℝ) :=
  {p | (∀ v ∉ s, p v = 0) ∧ (∀ v, 0 ≤ p v) ∧ ∑ v ∈ s, p v = 1}

/-- The boundary of a simplex. -/
def rim (s : Finset V) : Set (V → ℝ) :=
  {p ∈ cell s | ∃ v ∈ s, p v = 0}

/-- The polyhedron of a set of tetrahedra. -/
def polyhedron (T : Set (Finset V)) : Set (V → ℝ) :=
  ⋃ s ∈ T, cell s

/-- The simplices with at most `k` vertices. -/
def skeleton (T : Set (Finset V)) (k : ℕ) : Set (V → ℝ) :=
  {p | ∃ F : Finset V, F.card ≤ k ∧ (∃ s ∈ T, F ⊆ s) ∧ p ∈ cell F}

/-- The barycentre of a simplex. -/
def centre (s : Finset V) : V → ℝ :=
  (s : Set V).indicator fun _ => (s.card : ℝ)⁻¹

/-- The point at the share `t` of the way from the barycentre of `s` to `p`. -/
def radial (s : Finset V) (t : ℝ) (p : V → ℝ) : V → ℝ :=
  t • p + (1 - t) • centre s

/-- The points on no triangle which is in a single tetrahedron. -/
def interiorPart (T : Set (Finset V)) : Set (V → ℝ) :=
  {p ∈ polyhedron T | ∀ F : Finset V, F.card = 3 → {s ∈ T | F ⊆ s}.ncard = 1 → p ∉ cell F}

/-- A locally finite set of tetrahedra which triangulates a three-manifold with boundary. -/
structure IsManifoldComplex (T : Set (Finset V)) : Prop where
  card_eq : ∀ s ∈ T, s.card = 4
  finite_star : ∀ v, {s ∈ T | v ∈ s}.Finite
  ncard_le_two : ∀ F : Finset V, F.card = 3 → {s ∈ T | F ⊆ s}.ncard ≤ 2
  exists_chart : ∀ p : polyhedron T, (p : V → ℝ) ∈ interiorPart T →
    ∃ e : E3 → polyhedron T, IsOpenEmbedding e ∧ p ∈ range e

/-- Every function mod 2 on the edges which is even on every triangle is a coboundary. -/
def IsColourable [DecidableEq V] (T : Set (Finset V)) : Prop :=
  ∀ n : Finset V → ZMod 2,
    (∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → (∃ s ∈ T, {a, b, c} ⊆ s) →
      n {a, b} + n {b, c} + n {a, c} = 0) →
    ∃ χ : V → ZMod 2, ∀ a b : V, a ≠ b → (∃ s ∈ T, {a, b} ⊆ s) → n {a, b} = χ a + χ b

/-- An arc of a trace in a triangle, with its two ends and nothing else on the rim. -/
def IsArcPiece (F : Finset V) (A : Set (V → ℝ)) : Prop :=
  ∃ γ : ℝ → V → ℝ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = A ∧
    A ⊆ cell F ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ rim F ↔ t = 0 ∨ t = 1

/-- A circle of a trace inside a triangle. -/
def IsCirclePiece (F : Finset V) (A : Set (V → ℝ)) : Prop :=
  ∃ f : Circle → V → ℝ, IsEmbedding f ∧ range f = A ∧ A ⊆ cell F \ rim F

/-- A finite system of arcs and circles on the interior triangles, arcs meeting only the edges and
there continued in every triangle. -/
structure IsTrace (T : Set (Finset V)) (τ : Set (V → ℝ)) : Prop where
  isCompact : IsCompact τ
  subset_skeleton : τ ⊆ skeleton T 3
  subset_interior : τ ⊆ interiorPart T
  avoids_vertices : ∀ p ∈ τ, ∀ v, p v ≠ 1
  finite_edge_points : (τ ∩ skeleton T 2).Finite
  exists_pieces : ∀ F : Finset V, F.card = 3 → (∃ s ∈ T, F ⊆ s) →
    ∃ S : Set (Set (V → ℝ)), S.Finite ∧ (∀ A ∈ S, IsArcPiece F A ∨ IsCirclePiece F A) ∧
      S.PairwiseDisjoint id ∧ ⋃₀ S = τ ∩ cell F

/-- The curve of a trace through a point of the rim of a tetrahedron. -/
def curveAt (τ : Set (V → ℝ)) (s : Finset V) (x : V → ℝ) : Set (V → ℝ) :=
  connectedComponentIn (τ ∩ rim s) x

/-- The part of the rim of a tetrahedron cut off by a curve from the marker `q`, with the curve. -/
def region (s : Finset V) (c : Set (V → ℝ)) (q : V → ℝ) : Set (V → ℝ) :=
  rim s \ connectedComponentIn (rim s \ c) q

/-- Markers off a trace and depths which are deeper for larger regions. -/
structure IsFillData (T : Set (Finset V)) (τ : Set (V → ℝ)) (q : Finset V → V → ℝ)
    (r : Finset V → Set (V → ℝ) → ℝ) : Prop where
  marker_mem : ∀ s ∈ T, q s ∈ rim s \ τ
  depth_mem : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, r s (curveAt τ s x) ∈ Ioo 0 1
  depth_lt : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, ∀ y ∈ τ ∩ rim s,
    region s (curveAt τ s x) (q s) ⊂ region s (curveAt τ s y) (q s) →
      r s (curveAt τ s y) < r s (curveAt τ s x)

/-- The walls over the curves and the caps over their regions. -/
def fill (T : Set (Finset V)) (τ : Set (V → ℝ)) (q : Finset V → V → ℝ)
    (r : Finset V → Set (V → ℝ) → ℝ) : Set (V → ℝ) :=
  ⋃ s ∈ T, ⋃ x ∈ τ ∩ rim s,
    image2 (radial s) (Icc (r s (curveAt τ s x)) 1) (curveAt τ s x) ∪
      radial s (r s (curveAt τ s x)) '' region s (curveAt τ s x) (q s)

/-- A bicollared sphere of the polyhedron which bounds no ball. -/
def IsBadSphere (T : Set (Finset V)) (S : Set (V → ℝ)) : Prop :=
  ∃ c : Metric.sphere (0 : E3) 1 × ℝ → polyhedron T, IsOpenEmbedding c ∧
    (Subtype.val '' range fun x => c (x, 0)) = S ∧
    ¬ Manifold3.BoundsBall (range fun x => c (x, 0))

/-- Near the rim of each tetrahedron the set is radial over its trace `τ`. -/
def IsRadialNear (T : Set (Finset V)) (S τ : Set (V → ℝ)) : Prop :=
  S ∩ skeleton T 3 = τ ∧ ∀ s ∈ T, ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioc ρ 1, ∀ x ∈ rim s,
    radial s t x ∈ S ↔ x ∈ τ

/-- Some fill of the trace is a bad sphere. -/
def HasBadFill (T : Set (Finset V)) (τ : Set (V → ℝ)) : Prop :=
  ∃ q r, IsFillData T τ q r ∧ IsBadSphere T (fill T τ q r)

end EquivariantSphere
