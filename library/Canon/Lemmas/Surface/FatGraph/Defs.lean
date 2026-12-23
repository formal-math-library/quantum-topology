/-
Fat graphs with marked vertices and the maps between them which embed into one another's surfaces.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Chain
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation

/-!
# Fat graphs and fat maps

A fat graph is a finite graph with a cyclic order of the darts at every vertex and some marked
vertices, which stand for punctures lying on the graph.  A fat map sends darts to edge paths and
orders, over every dart of the target, the strands which pass through it, so that at every vertex
of the target the strands are joined without crossings: it is the combinatorial form of an
embedding of the surface of the source into the surface of the target, in the manner of Bestvina
and Handel.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph`: darts, rotation, reversal and marked vertices.
* `Surface.FatGraph.IsWalk`: edge paths.
* `Surface.FatGraph.WalkMap`: a map of graphs sending darts to edge paths, possibly empty.
* `Surface.FatGraph.FatMap`: a map with non-empty paths and noncrossing ordered strands.
* `Surface.FatGraph.blowUp`: the graph in which every marked vertex becomes a circle around it.
* `Surface.FatGraph.FatMap.blowUp`: the induced map of blown up graphs.
-/

noncomputable section

open Classical

namespace Surface

/-- A fat graph with marked vertices: finitely many darts (directed edges, each based at its
tail), the rotation `σ` of the darts at their tails, the reversal `τ`, and a set of darts which
is a union of vertices, the marked ones.

The rotation is clockwise when every dart has the strip to be attached on its left. -/
structure FatGraph where
  /-- The darts. -/
  Dart : Type
  /-- There are finitely many darts. -/
  [finite_dart : Finite Dart]
  /-- The next dart at the same vertex. -/
  σ : Equiv.Perm Dart
  /-- The reversed dart. -/
  τ : Dart → Dart
  /-- Reversal is an involution. -/
  τ_τ : ∀ d, τ (τ d) = d
  /-- No dart is its own reverse. -/
  τ_ne : ∀ d, τ d ≠ d
  /-- The darts at the marked vertices. -/
  marked : Set Dart
  /-- Being marked is a property of vertices. -/
  σ_mem_marked : ∀ d, σ d ∈ marked ↔ d ∈ marked

namespace FatGraph

variable {G H : FatGraph}

/-- There are finitely many darts. -/
instance instFiniteDart (G : FatGraph) : Finite G.Dart :=
  G.finite_dart

/-- The darts form a finite type. -/
instance instFintypeDart (G : FatGraph) : Fintype G.Dart :=
  Fintype.ofFinite _

/-- Two darts leave the same vertex. -/
def SameVertex (G : FatGraph) (a b : G.Dart) : Prop :=
  G.σ.SameCycle a b

/-- The dart after a dart along the boundary cycle on its left. -/
def next (G : FatGraph) (d : G.Dart) : G.Dart :=
  G.σ (G.τ d)

/-- The number of steps `1, 2, …` of the rotation from a dart to another one at the same vertex;
from a dart to itself it is the whole turn. -/
def steps (G : FatGraph) (a b : G.Dart) : ℕ :=
  if h : ∃ i, 0 < i ∧ (G.σ ^ i) a = b then Nat.find h else 0

/-- Three darts of one vertex follow each other in this cyclic order. -/
def Btw (G : FatGraph) (a b c : G.Dart) : Prop :=
  G.SameVertex a b ∧ G.SameVertex a c ∧ a ≠ b ∧ a ≠ c ∧ G.steps a b < G.steps a c

/-- An edge path from the vertex of `u` to the vertex of `v`, given by its darts. -/
def IsWalk (G : FatGraph) : G.Dart → List G.Dart → G.Dart → Prop
  | u, [], v => G.SameVertex u v
  | u, a :: l, v => G.SameVertex u a ∧ G.IsWalk (G.τ a) l v

/-- The reversed edge path. -/
def revWalk (G : FatGraph) (l : List G.Dart) : List G.Dart :=
  l.reverse.map G.τ

/-- One backtrack is removed from an edge path. -/
inductive Cancels (G : FatGraph) : List G.Dart → List G.Dart → Prop
  | intro (l l' : List G.Dart) (a : G.Dart) : Cancels G (l ++ a :: G.τ a :: l') (l ++ l')

/-- Edge paths which differ by inserting and removing backtracks. -/
def PathEquiv (G : FatGraph) : List G.Dart → List G.Dart → Prop :=
  Relation.EqvGen G.Cancels

/-- An edge path without backtracks. -/
def IsReduced (G : FatGraph) (l : List G.Dart) : Prop :=
  l.IsChain fun a b => b ≠ G.τ a

/-- The blown up graph: every marked vertex is replaced by a circle around the puncture, with one
vertex for each of its darts.  The dart `inr (d, true)` runs along the circle from the vertex of
`d` to the vertex of `σ d`, and `inr (d, false)` is its reverse. -/
def blowUp (G : FatGraph) : FatGraph where
  Dart := G.Dart ⊕ ({d // d ∈ G.marked} × Bool)
  σ :=
    { toFun := fun
        | .inl d => if h : d ∈ G.marked then .inr (⟨d, h⟩, true) else .inl (G.σ d)
        | .inr (d, true) => .inr (⟨G.σ⁻¹ d.1, by
            rw [← G.σ_mem_marked (G.σ⁻¹ d.1)]; simp [d.2]⟩, false)
        | .inr (d, false) => .inl (G.σ d.1)
      invFun := fun
        | .inl d => if h : d ∈ G.marked then
            .inr (⟨G.σ⁻¹ d, by rw [← G.σ_mem_marked (G.σ⁻¹ d)]; simp [h]⟩, false)
          else .inl (G.σ⁻¹ d)
        | .inr (d, true) => .inl d.1
        | .inr (d, false) => .inr (⟨G.σ d.1, (G.σ_mem_marked _).2 d.2⟩, true)
      left_inv := by
        rintro (d | ⟨d, b⟩)
        · by_cases h : d ∈ G.marked <;> simp [h, G.σ_mem_marked]
        · cases b <;> simp [d.2, G.σ_mem_marked]
      right_inv := by
        rintro (d | ⟨d, b⟩)
        · by_cases h : d ∈ G.marked
          · simp [h]
          · have h' : G.σ⁻¹ d ∉ G.marked := fun h' => h (by
              have := (G.σ_mem_marked _).2 h'; simpa using this)
            simp only [dif_neg h]
            rw [dif_neg h']
            simp
        · cases b <;> simp [d.2] }
  τ := Sum.map G.τ fun p => (p.1, !p.2)
  τ_τ := by rintro (d | ⟨d, b⟩) <;> simp [G.τ_τ]
  τ_ne := by rintro (d | ⟨d, b⟩) <;> simp [G.τ_ne]
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

/-- A map of graphs: darts go to edge paths, which may be empty, and vertices to vertices. -/
structure WalkMap (G H : FatGraph) where
  /-- A dart at the image of the tail. -/
  base : G.Dart → H.Dart
  /-- The image of a dart. -/
  word : G.Dart → List H.Dart
  /-- Darts of one vertex have images based at one vertex. -/
  base_σ : ∀ d, H.SameVertex (base d) (base (G.σ d))
  /-- The image of the reversed dart is the reversed image. -/
  word_τ : ∀ d, word (G.τ d) = H.revWalk (word d)
  /-- The image is an edge path between the images of the ends. -/
  isWalk : ∀ d, H.IsWalk (base d) (word d) (base (G.τ d))

namespace WalkMap

variable (g : WalkMap G H)

/-- The image of an edge path. -/
def wordImage (l : List G.Dart) : List H.Dart :=
  l.flatMap g.word

/-- Two maps of graphs are homotopic: edge paths join the images of the vertices and carry the
image of every edge into that of the other map, up to backtracks. -/
def Homotopic (g g' : WalkMap G H) : Prop :=
  ∃ c : G.Dart → List H.Dart,
    (∀ d, H.IsWalk (g.base d) (c d) (g'.base d)) ∧
    (∀ d, c (G.σ d) = c d) ∧
    ∀ d, H.PathEquiv (g'.word d) (H.revWalk (c d) ++ g.word d ++ c (G.τ d))

end WalkMap

/-- The strands of a map of graphs: the single darts of the images. -/
abbrev Strand {G H : FatGraph} (word : G.Dart → List H.Dart) : Type :=
  (d : G.Dart) × Fin (word d).length

variable {word : G.Dart → List H.Dart}

/-- The dart of the target over which a strand runs. -/
def Strand.over (s : Strand word) : H.Dart :=
  (word s.1)[s.2]

/-- The strand `t` is the reverse of the strand `s`. -/
def Strand.IsRev (s t : Strand word) : Prop :=
  t.1 = G.τ s.1 ∧ (s.2 : ℕ) + t.2 + 1 = (word s.1).length

/-- Two strands start at one vertex of the subdivided source: at a vertex of the source, or at
one interior point of an edge, in the two directions. -/
def Strand.SameVertex (s t : Strand word) : Prop :=
  ((s.2 : ℕ) = 0 ∧ (t.2 : ℕ) = 0 ∧ G.SameVertex s.1 t.1) ∨
    ((s.2 : ℕ) ≠ 0 ∧ (s = t ∨ (t.1 = G.τ s.1 ∧ (s.2 : ℕ) + t.2 = (word s.1).length)))

/-- A strand starts at a marked vertex of the source. -/
def Strand.IsMarked (s : Strand word) : Prop :=
  (s.2 : ℕ) = 0 ∧ s.1 ∈ G.marked

/-- The cyclic order of the strands over one vertex of the target: by the rotation of the darts
under them, and by the given order `lt` over one dart. -/
def CycBtw (lt : Strand word → Strand word → Prop) (x y z : Strand word) : Prop :=
  H.Btw x.over y.over z.over ∨
    (x.over = y.over ∧ x.over ≠ z.over ∧ H.SameVertex x.over z.over ∧ lt x y) ∨
    (y.over = z.over ∧ x.over ≠ y.over ∧ H.SameVertex x.over y.over ∧ lt y z) ∨
    (z.over = x.over ∧ x.over ≠ y.over ∧ H.SameVertex x.over y.over ∧ lt z x) ∨
    (x.over = y.over ∧ y.over = z.over ∧
      (lt x y ∧ lt y z ∨ lt y z ∧ lt z x ∨ lt z x ∧ lt x y))

/-- A fat map: every edge goes to a non-empty edge path, the strands over each dart of the
target are linearly ordered, and at each vertex of the target they are joined into the vertices
of the subdivided source in the cyclic order of these and without crossings.  The marked
vertices go bijectively to the marked vertices. -/
structure FatMap (G H : FatGraph) extends WalkMap G H where
  /-- No image is empty. -/
  word_ne_nil : ∀ d, word d ≠ []
  /-- The image of the tail is given by the first dart of the image. -/
  base_eq : ∀ d, base d = (word d).head (word_ne_nil d)
  /-- The order of the strands over each dart. -/
  lt : Strand word → Strand word → Prop
  /-- Only strands over one dart are compared. -/
  lt_over : ∀ s t, lt s t → s.over = t.over
  /-- The order is irreflexive. -/
  lt_irrefl : ∀ s, ¬ lt s s
  /-- The order is transitive. -/
  lt_trans : ∀ s t u, lt s t → lt t u → lt s u
  /-- Strands over one dart are comparable. -/
  lt_total : ∀ s t, s.over = t.over → s ≠ t → lt s t ∨ lt t s
  /-- Reversal reverses the order. -/
  lt_rev : ∀ s t s' t', s.IsRev s' → t.IsRev t' → lt s t → lt t' s'
  /-- The strands at a vertex of the source keep their cyclic order. -/
  ordered : ∀ a b c : Strand word, (a.2 : ℕ) = 0 → (b.2 : ℕ) = 0 → (c.2 : ℕ) = 0 →
    G.Btw a.1 b.1 c.1 → CycBtw lt a b c
  /-- Different vertices do not cross. -/
  noncrossing : ∀ a b c d : Strand word, a.SameVertex c → b.SameVertex d → ¬ a.SameVertex b →
    CycBtw lt a b c → ¬ CycBtw lt c d a
  /-- Marked vertices go to marked vertices. -/
  base_mem_marked : ∀ d ∈ G.marked, base d ∈ H.marked
  /-- Every marked vertex is an image of a marked vertex. -/
  exists_marked_over : ∀ h ∈ H.marked, ∃ d ∈ G.marked, H.SameVertex (base d) h
  /-- Different marked vertices have different images. -/
  marked_injective : ∀ d ∈ G.marked, ∀ d' ∈ G.marked,
    H.SameVertex (base d) (base d') → G.SameVertex d d'

namespace FatMap

variable (g : FatMap G H)

/-- The strands of a fat map. -/
abbrev Strands : Type := Strand g.word

/-- The first strand of a dart. -/
def first (d : G.Dart) : g.Strands :=
  ⟨d, ⟨0, List.length_pos_of_ne_nil (g.word_ne_nil d)⟩⟩

/-- The rotation of the subdivided source at the tails of the strands, as a relation. -/
def IsNextStrand (s t : g.Strands) : Prop :=
  ((s.2 : ℕ) = 0 ∧ (t.2 : ℕ) = 0 ∧ t.1 = G.σ s.1) ∨
    ((s.2 : ℕ) ≠ 0 ∧ t.1 = G.τ s.1 ∧ (s.2 : ℕ) + t.2 = (g.word s.1).length)

/-- Over one dart and at one vertex of the subdivided source, with no marked strand between
them: such a pair of strands is folded together by the map. -/
def Pinched (s t : g.Strands) : Prop :=
  s.SameVertex t ∧ g.lt s t ∧ ∀ u : g.Strands, u.IsMarked → g.lt s u → ¬ g.lt u t

/-- No unmarked vertex of the subdivided source has all its strands in one such bundle. -/
def IsTight : Prop :=
  ∀ s : g.Strands, ¬ s.IsMarked → ∃ t, s.SameVertex t ∧
    (t.over ≠ s.over ∨
      ∃ u, u.IsMarked ∧ (g.lt s u ∧ g.lt u t ∨ g.lt t u ∧ g.lt u s))

/-- No edge is folded onto itself at one of its interior points. -/
def IsImmersed : Prop :=
  ∀ s t : g.Strands, (s.2 : ℕ) ≠ 0 → ¬ g.Pinched s t

/-- The number of times the image of a dart runs over a dart. -/
def matrix : Matrix G.Dart H.Dart ℝ :=
  fun d e => ((g.word d).count e : ℝ)

/-- The lengths of the images for given lengths of the darts of the target. -/
def stretch (w : H.Dart → ℝ) (d : G.Dart) : ℝ :=
  ((g.word d).map w).sum

/-- Strands over one vertex: between `x` and `y`, counted in the cyclic order, there is no
marked strand. -/
def IsFree (x y : g.Strands) : Prop :=
  ∀ u : g.Strands, u.IsMarked → ¬ CycBtw g.lt x u y

/-- The darts of the circle around a puncture from the end of the strand `x` forward to the
end of the strand `y`. -/
def forwardArc (x y : g.Strands) : List H.blowUp.Dart :=
  if h : x.over ∈ H.marked then
    (List.range (if x.over = y.over ∧ g.lt x y then 0 else H.steps x.over y.over)).map fun i =>
      .inr (⟨(H.σ ^ i) x.over, by
        induction i with
        | zero => simpa using h
        | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (H.σ_mem_marked _).2 ih⟩, true)
  else []

/-- The path in the blown up target by which the surface joins two strands that start at one
unmarked vertex of the subdivided source: it passes the puncture on the side where no marked
strand lies. -/
def junction (x y : g.Strands) : List H.blowUp.Dart :=
  if x = y then []
  else if g.IsFree x y then g.forwardArc x y
  else H.blowUp.revWalk (g.forwardArc y x)

/-- A chosen dart at the vertex of a dart; marked vertices are blown up, so there it is the dart
itself. -/
def rep (G : FatGraph) (d : G.Dart) : G.Dart :=
  if d ∈ G.marked then d else (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) d).out

/-- The image of a dart in the blown up target, with its junctions at both ends. -/
def edgeWord (d : G.Dart) : List H.blowUp.Dart :=
  g.junction (g.first (rep G d)) (g.first d) ++
    ((List.finRange (g.word d).length).flatMap fun i : Fin (g.word d).length =>
      (if h : 0 < (i : ℕ) then
        g.junction ⟨G.τ d, ⟨(g.word d).length - i.1, by
          rw [g.word_τ, FatGraph.revWalk, List.length_map, List.length_reverse]
          have := i.2
          omega⟩⟩ ⟨d, i⟩
      else []) ++ ([Sum.inl ((g.word d)[i])] : List H.blowUp.Dart)) ++
    g.junction (g.first (G.τ d)) (g.first (rep G (G.τ d)))

/-- The image of the blown up graph: circles go round circles, in the positive sense. -/
def blowUpWord : G.blowUp.Dart → List H.blowUp.Dart
  | .inl d => g.edgeWord d
  | .inr (d, true) => g.forwardArc (g.first d.1) (g.first (G.σ d.1))
  | .inr (d, false) => H.blowUp.revWalk (g.forwardArc (g.first d.1) (g.first (G.σ d.1)))

/-- The image of a vertex of the blown up graph. -/
def blowUpBase : G.blowUp.Dart → H.blowUp.Dart
  | .inl d => .inl (g.base (rep G d))
  | .inr (d, true) => .inl (g.base d.1)
  | .inr (d, false) => .inl (g.base (G.σ d.1))

end FatMap

end FatGraph

end Surface

end
