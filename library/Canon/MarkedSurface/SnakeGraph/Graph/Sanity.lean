/-
Tests of snake graphs: the pentagon cut by two arcs and crossed through both.
-/
import Canon.MarkedSurface.SnakeGraph.Graph
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.TestPaths
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FieldSimp

/-!
# The snake graph of two crossings in the pentagon

The path from the first triangle of the pentagon through the second to the third has two tiles
glued along a boundary segment: seven edges, six vertices and three perfect matchings. On the
path winding twice around the inner side of a self-folded triangle a label repeats. Five
crossings through a self-folded triangle in a bigon give a triple tile between two further tiles.
In every snake graph with `d` tiles there are `2 d + 2` vertices. It is a simple graph, and its
perfect matchings are those of Mathlib. Its tiles are glued along the third sides of the triangles,
in a triple tile along the radius, and it is drawn in the plane as a row of unit squares. An arc
round an annulus crosses an arc twice and has five tiles. The first worked example of Musiker,
Schiffler and Williams, an arc with seven crossings in a disk with three punctures, has their
nineteen terms.
-/

noncomputable section

namespace MarkedSurface.SnakeGraphTest

open TestTriangles Cluster.Snake

/-- The vertex of a snake graph at the corner `p.2` of its tile `p.1`. -/
def vertexAt {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)
    (p : Fin d × Fin 4) : c.SnakeVertex :=
  Quot.mk _ p

/-- The path through the three triangles of the pentagon. -/
abbrev path : CrossingPath pentagonSides 2 := forwardPath

/-- The edge of the tile `j` numbered `i`. -/
def edge (j : Fin 2) (i : Fin 4)
    (h : ∀ k : Fin 2, (k : ℕ) + 1 = j → i ≠ path.sharedIn k j := by decide) : path.SnakeEdge :=
  ⟨(j, i), h⟩

/-- The corner that stands for a vertex. -/
def rep : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun p =>
  if p = (1, 0) then (0, 3) else if p = (1, 1) then (0, 0) else p

theorem rep_of_glued : ∀ p q : Fin 2 × Fin 4, path.CornerGlued p q → rep p = rep q := by
  unfold CrossingPath.CornerGlued
  decide

theorem glued_rep : ∀ p : Fin 2 × Fin 4, rep p = p ∨ path.CornerGlued (rep p) p := by
  unfold CrossingPath.CornerGlued
  decide

theorem mk_eq_iff (p q : Fin 2 × Fin 4) :
    (Quot.mk path.CornerGlued p : path.SnakeVertex) = Quot.mk _ q ↔ rep p = rep q := by
  refine ⟨fun h => congrArg (Quot.lift rep rep_of_glued) h, fun h => ?_⟩
  have key : ∀ p, Quot.mk path.CornerGlued (rep p) = Quot.mk _ p := fun p => by
    rcases glued_rep p with e | e
    · rw [e]
    · exact Quot.sound e
  exact (key p).symm.trans ((congrArg (Quot.mk _) h).trans (key q))

theorem mem_ends_iff (p : Fin 2 × Fin 4) (e : path.SnakeEdge) :
    Quot.mk path.CornerGlued p ∈ path.edgeEnds e ↔
      rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1) := by
  exact Sym2.mem_iff.trans (or_congr (mk_eq_iff _ _) (mk_eq_iff _ _))

instance : DecidableEq path.SnakeEdge := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

theorem isPerfectMatching_iff (P : Finset path.SnakeEdge) : path.IsPerfectMatching P ↔
    ∀ p : Fin 2 × Fin 4,
      (P.filter fun e => rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1)).card = 1 := by
  constructor
  · intro h p
    obtain ⟨e, he, huniq⟩ := h (Quot.mk _ p)
    refine Finset.card_eq_one.2 ⟨e, Finset.ext fun e' => ?_⟩
    rw [Finset.mem_filter, ← mem_ends_iff, Finset.mem_singleton]
    exact ⟨fun h' => huniq e' h', fun h' => h' ▸ he⟩
  · intro h v
    induction v using Quot.ind with
    | _ p =>
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 (h p)
      have he' : ∀ e', e' ∈ P ∧ Quot.mk path.CornerGlued p ∈ path.edgeEnds e' ↔ e' = e :=
        fun e' => by
          have h' := Finset.ext_iff.1 he e'
          simp only [Finset.mem_filter, Finset.mem_singleton] at h'
          rw [mem_ends_iff]
          exact h'
      exact ⟨e, (he' e).2 rfl, fun e' h' => (he' e').1 h'⟩

/-- The minimal matching. -/
def lowest : Finset path.SnakeEdge := {edge 0 1, edge 1 1, edge 1 3}

/-- The matching of height one. -/
def middleMatching : Finset path.SnakeEdge := {edge 0 1, edge 0 3, edge 1 2}

/-- The matching of height two. -/
def highest : Finset path.SnakeEdge := {edge 0 0, edge 0 2, edge 1 2}

/-- The path has a snake graph with seven edges and six vertices. -/
theorem snakeGraph_size :
    Fintype.card path.SnakeEdge = 7 ∧ (Finset.univ.image rep).card = 6 ∧
      ∀ p q, (Quot.mk path.CornerGlued p : path.SnakeVertex) = Quot.mk _ q ↔ rep p = rep q :=
  ⟨by decide, by decide, mk_eq_iff⟩

/-- The shared edge is the boundary segment between the two crossed arcs; the other inner edges
are the two arcs themselves. -/
theorem edgeLabel_values :
    path.edgeLabel (edge 0 3) = Sum.inr (2 : Fin 5) ∧ path.edgeLabel (edge 0 2) = Sum.inl 0 ∧
      path.edgeLabel (edge 1 1) = Sum.inl 1 ∧ path.edgeLabel (edge 0 1) = Sum.inr (0 : Fin 5) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- There are exactly three perfect matchings. -/
theorem perfectMatchings_eq :
    ∀ P, P ∈ path.perfectMatchings ↔ P = lowest ∨ P = middleMatching ∨ P = highest := by
  intro P
  have key : ∀ P : Finset path.SnakeEdge,
      (∀ p : Fin 2 × Fin 4,
        (P.filter fun e => rep p = rep e.1 ∨ rep p = rep (e.1.1, e.1.2 + 1)).card = 1) ↔
        P = lowest ∨ P = middleMatching ∨ P = highest := by decide +kernel
  rw [← key P, ← isPerfectMatching_iff]
  simp [CrossingPath.perfectMatchings]

/-- The minimal matching is the one of boundary edges with the side after the first exit. -/
theorem isMinimalMatching_iff : ∀ P, path.IsMinimalMatching P ↔ P = lowest := by
  intro P
  have key : ∀ P : Finset path.SnakeEdge,
      ((P = lowest ∨ P = middleMatching ∨ P = highest) ∧
        (∀ e ∈ P, ∀ j : Fin 2, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ path.sharedOut e.1.1 j) ∧
        ∃ e ∈ P, (e.1.1 : ℕ) = 0 ∧ e.1.2 = 1) ↔ P = lowest := by decide +kernel
  rw [← key P, ← perfectMatchings_eq]
  simp [CrossingPath.IsMinimalMatching, CrossingPath.perfectMatchings]

/-- The number of tiles of `J` with the edge `e` as a side. -/
def sideCount (J : Finset (Fin 2)) (e : path.SnakeEdge) : ℕ :=
  (J.filter fun j => ∃ i, e.1 = (j, i) ∨
    ((e.1.1 : ℕ) + 1 = j ∧ i = path.sharedIn e.1.1 j ∧ e.1.2 = path.sharedOut e.1.1 j)).card

theorem isHeightSet_iff (Pmin P : Finset path.SnakeEdge) (J : Finset (Fin 2))
    (hmin : path.IsMinimalMatching Pmin) (hP : path.IsPerfectMatching P) :
    path.IsHeightSet Pmin P J ↔
      ∀ e, ¬ (e ∈ P ↔ e ∈ Pmin) ↔ Odd (sideCount J e) := by
  simp only [CrossingPath.IsHeightSet, hmin, hP, true_and]
  refine forall_congr' fun e => iff_congr Iff.rfl ?_
  unfold sideCount CrossingPath.IsTileEdge
  convert Iff.rfl

/-- The three matchings are perfect. -/
theorem isPerfectMatching_values : path.IsPerfectMatching lowest ∧
    path.IsPerfectMatching middleMatching ∧ path.IsPerfectMatching highest := by
  simp only [isPerfectMatching_iff]
  decide +kernel

/-- The heights: none, the second tile, both tiles; and each is unique. -/
theorem isHeightSet_values : ∀ J,
    (path.IsHeightSet lowest lowest J ↔ J = ∅) ∧
      (path.IsHeightSet lowest middleMatching J ↔ J = {1}) ∧
        (path.IsHeightSet lowest highest J ↔ J = {0, 1}) := by
  have hl := (isMinimalMatching_iff _).2 rfl
  obtain ⟨h0, h1, h2⟩ := isPerfectMatching_values
  simp only [isHeightSet_iff _ _ _ hl h0, isHeightSet_iff _ _ _ hl h1,
    isHeightSet_iff _ _ _ hl h2, Nat.odd_iff]
  decide +kernel

/-- Heights are measured from the minimal matching, and only perfect matchings have them. -/
theorem not_isHeightSet : ∀ J,
    ¬ path.IsHeightSet middleMatching middleMatching J ∧
      ¬ path.IsHeightSet lowest {edge 0 0, edge 0 2, edge 0 3, edge 1 1, edge 1 3} J := by
  refine fun J => ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd ((isMinimalMatching_iff _).1 h.1) (by decide)
  · exact absurd ((isPerfectMatching_iff _).1 h.2.1) (by decide +kernel)

/-- The weights of the three matchings: the second arc, nothing, the first arc. -/
theorem matchingWeight_values : ∀ w : Fin 2 → ℚ,
    path.matchingWeight w lowest = w 1 ∧ path.matchingWeight w middleMatching = 1 ∧
      path.matchingWeight w highest = w 0 := by
  intro w
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [CrossingPath.matchingWeight, lowest, middleMatching, highest] <;>
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  · show (1 : ℚ) * (w 1 * 1) = w 1
    simp
  · show (1 : ℚ) * (1 * 1) = 1
    simp
  · show (1 : ℚ) * (w 0 * 1) = w 0
    simp

/-- An arc labelling two edges of a matching enters its weight twice. -/
theorem matchingWeight_repeated : ∀ (w : Fin 1 → ℚ) (P : Finset windingPath.SnakeEdge),
    (∀ e : windingPath.SnakeEdge, e ∈ P ↔ e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3)) →
      windingPath.matchingWeight w P = w 0 * w 0 := by
  classical
  intro w P hP
  let a : windingPath.SnakeEdge := ⟨(0, 1), by decide⟩
  let b : windingPath.SnakeEdge := ⟨(0, 3), by decide⟩
  let c : windingPath.SnakeEdge := ⟨(1, 3), by decide⟩
  have h : P = {a, b, c} := Finset.ext fun e => by
    rw [hP e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    have hv : ∀ x : windingPath.SnakeEdge, e.1 = x.1 ↔ e = x :=
      fun x => ⟨Subtype.ext, congrArg Subtype.val⟩
    exact or_congr (hv a) (or_congr (hv b) (hv c))
  have hbc : b ∉ ({c} : Finset windingPath.SnakeEdge) := fun hm =>
    absurd (congrArg Subtype.val (Finset.mem_singleton.1 hm)) (by decide)
  have habc : a ∉ ({b, c} : Finset windingPath.SnakeEdge) := fun hm => by
    rcases Finset.mem_insert.1 hm with hm | hm
    · exact absurd (congrArg Subtype.val hm) (by decide)
    · exact absurd (congrArg Subtype.val (Finset.mem_singleton.1 hm)) (by decide)
  rw [h, CrossingPath.matchingWeight, Finset.prod_insert habc, Finset.prod_insert hbc,
    Finset.prod_singleton]
  show (1 : ℚ) * (w 0 * w 0) = w 0 * w 0
  simp

/-- An arc on an edge shared by two tiles enters once. -/
theorem matchingWeight_shared : ∀ (w : Fin 4 → ℚ) (e : tripleTilePath.SnakeEdge), e.1 = (1, 3) →
    tripleTilePath.matchingWeight w {e} = w 0 := by
  intro w e he
  rw [CrossingPath.matchingWeight, Finset.prod_singleton, CrossingPath.edgeLabel, he]
  rfl

/-- A set of edges that leaves a vertex free is no perfect matching. -/
theorem not_isPerfectMatching_empty : ¬ path.IsPerfectMatching ∅ := fun h => by
  obtain ⟨e, ⟨he, -⟩, -⟩ := h (Quot.mk _ (0, 0))
  simp at he

/-- The edges of the snake graph: all sides of the tiles, the second copy of the shared one
left out. -/
theorem edges_forward :
    ∀ p : Fin 2 × Fin 4, (∃ e : forwardPath.SnakeEdge, e.1 = p) ↔ p ≠ (1, 0) := by
  decide +kernel

/-- The seven edges carry seven labels: only a second copy of the shared edge would repeat
one. -/
theorem labels_injective_forward : Function.Injective forwardPath.edgeLabel := by
  intro a b h
  revert a b
  decide +kernel

/-- In the other direction, too, the shared edge is counted once. -/
theorem edges_backward : Fintype.card backwardPath.SnakeEdge = 7 := by decide +kernel

/-- The labels of the sides of the two tiles. -/
theorem labels_forward : ∀ e : forwardPath.SnakeEdge, forwardPath.edgeLabel e =
    ![![Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inr 2],
      ![Sum.inr 2, Sum.inl 1, Sum.inr 3, Sum.inr 4]] e.1.1 e.1.2 := by
  decide +kernel

/-- The ends of the shared edge are glued in both tiles. -/
theorem glued_forward : vertexAt forwardPath (0, 3) = vertexAt forwardPath (1, 0) ∧
    vertexAt forwardPath (0, 0) = vertexAt forwardPath (1, 1) := by
  refine ⟨(mk_eq_iff _ _).2 ?_, (mk_eq_iff _ _).2 ?_⟩ <;> decide

/-- No other corners are glued. -/
theorem distinct_forward : vertexAt forwardPath (0, 2) ≠ vertexAt forwardPath (1, 0) ∧
    vertexAt forwardPath (0, 3) ≠ vertexAt forwardPath (1, 1) ∧
    vertexAt forwardPath (0, 2) ≠ vertexAt forwardPath (0, 1) := by
  refine ⟨(mk_eq_iff _ _).not.2 ?_, (mk_eq_iff _ _).not.2 ?_, (mk_eq_iff _ _).not.2 ?_⟩ <;> decide

/-- The three boundary edges with the side after the first exit form a perfect matching. -/
theorem lowest_forward : ∀ P : Finset forwardPath.SnakeEdge,
    (∀ e : forwardPath.SnakeEdge, e ∈ P ↔ e.1 = (0, 1) ∨ e.1 = (1, 1) ∨ e.1 = (1, 3)) →
      forwardPath.IsPerfectMatching P := by
  intro P hP
  have h : P = lowest := Finset.ext fun e => by
    rw [hP e]
    revert e
    decide +kernel
  subst h
  exact (isPerfectMatching_iff _).2 (by decide +kernel)

/-- Height one: an edge lies in one of the two matchings exactly when it is a side of the second
tile. -/
theorem height_forward : ∀ P Q : Finset forwardPath.SnakeEdge,
    (∀ e : forwardPath.SnakeEdge, e ∈ P ↔ e.1 = (0, 1) ∨ e.1 = (1, 1) ∨ e.1 = (1, 3)) →
    (∀ e : forwardPath.SnakeEdge, e ∈ Q ↔ e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 2)) →
      forwardPath.IsHeightSet P Q {1} := by
  intro P Q hP hQ
  have h : P = lowest := Finset.ext fun e => by
    rw [hP e]
    revert e
    decide +kernel
  have h' : Q = middleMatching := Finset.ext fun e => by
    rw [hQ e]
    revert e
    decide +kernel
  subst h h'
  exact ((isHeightSet_values {1}).2.1).2 rfl

/-- The corner that stands for a vertex of the backward path. -/
def repBack : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun p =>
  if p = (1, 1) then (0, 2) else if p = (1, 2) then (0, 3) else p

/-- In the other direction the minimal matching is made of two edges of the first tile and one of
the second. -/
theorem minimal_backward : ∃ P : Finset backwardPath.SnakeEdge,
    backwardPath.IsMinimalMatching P ∧
      ∀ e : backwardPath.SnakeEdge, e ∈ P ↔ e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3) := by
  classical
  refine ⟨Finset.univ.filter fun e => e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3),
    ⟨fun v => ?_, fun e he => ?_, ?_⟩, fun e => by simp⟩
  · have hglue : ∀ p q : Fin 2 × Fin 4,
        backwardPath.CornerGlued p q → repBack p = repBack q := by
      unfold CrossingPath.CornerGlued
      decide +kernel
    have hrep : ∀ p : Fin 2 × Fin 4, repBack p = p ∨ backwardPath.CornerGlued (repBack p) p := by
      unfold CrossingPath.CornerGlued
      decide +kernel
    have key : ∀ p q, (Quot.mk backwardPath.CornerGlued p : backwardPath.SnakeVertex) =
        Quot.mk _ q ↔ repBack p = repBack q := fun p q => by
      refine ⟨fun h => congrArg (Quot.lift repBack hglue) h, fun h => ?_⟩
      have e : ∀ p, Quot.mk backwardPath.CornerGlued (repBack p) = Quot.mk _ p := fun p => by
        rcases hrep p with e | e
        · rw [e]
        · exact Quot.sound e
      exact (e p).symm.trans ((congrArg (Quot.mk _) h).trans (e q))
    induction v using Quot.ind with
    | _ p =>
      have hu : ∃ e : backwardPath.SnakeEdge,
          ((e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3)) ∧
            (repBack p = repBack e.1 ∨ repBack p = repBack (e.1.1, e.1.2 + 1))) ∧
          ∀ e' : backwardPath.SnakeEdge,
            ((e'.1 = (0, 1) ∨ e'.1 = (0, 3) ∨ e'.1 = (1, 3)) ∧
              (repBack p = repBack e'.1 ∨ repBack p = repBack (e'.1.1, e'.1.2 + 1))) →
              e'.1 = e.1 := by
        revert p
        decide +kernel
      obtain ⟨e, he, huniq⟩ := hu
      have hm : ∀ e' : backwardPath.SnakeEdge,
          Quot.mk backwardPath.CornerGlued p ∈ backwardPath.edgeEnds e' ↔
            (repBack p = repBack e'.1 ∨ repBack p = repBack (e'.1.1, e'.1.2 + 1)) := fun e' =>
        Sym2.mem_iff.trans (or_congr (key _ _) (key _ _))
      refine ⟨e, ⟨by simpa using he.1, (hm e).2 he.2⟩, fun e' he' => Subtype.ext ?_⟩
      exact huniq e' ⟨by simpa using he'.1, (hm e').1 he'.2⟩
  · have h : ∀ e : backwardPath.SnakeEdge, (e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3)) →
        ∀ j : Fin 2, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ backwardPath.sharedOut e.1.1 j := by
      decide +kernel
    exact h e (by simpa using he)
  · have h : ∃ e : backwardPath.SnakeEdge, (e.1 = (0, 1) ∨ e.1 = (0, 3) ∨ e.1 = (1, 3)) ∧
        (e.1.1 : ℕ) = 0 ∧ e.1.2 = 1 := by
      decide +kernel
    obtain ⟨e, h1, h2⟩ := h
    exact ⟨e, by simpa using h1, h2⟩

/-- In every snake graph with a tile one matching is lowest, and over it each perfect matching
has one height set. -/
theorem minimal_and_height_unique {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (hd : 0 < d) :
    (∃! P, c.IsMinimalMatching P) ∧ ∀ Pmin, c.IsMinimalMatching Pmin → ∀ P,
      c.IsPerfectMatching P → ∃! J, c.IsHeightSet Pmin P J :=
  ⟨c.existsUnique_isMinimalMatching hd, fun _ h _ hP => c.existsUnique_isHeightSet h hP⟩

section General

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The first corners of the first `d + 1` tiles: four, and two more for each later tile. -/
theorem card_image_canon (b : ℕ → Bool) (d : ℕ) :
    ((Finset.range (d + 1) ×ˢ (Finset.univ : Finset (Fin 4))).image
      fun p => canon b p.1 p.2).card = 2 * d + 4 := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    set old := (Finset.range (d + 1) ×ˢ (Finset.univ : Finset (Fin 4))).image
      fun p => canon b p.1 p.2 with hold
    have hmem : ∀ k, canon b d k ∈ old := fun k => Finset.mem_image.2 ⟨(d, k), by simp, rfl⟩
    have hnot : ∀ k, (d + 1, k) ∉ old := fun k h => by
      obtain ⟨⟨j, k'⟩, hj, e⟩ := Finset.mem_image.1 h
      have h1 := (canon_fst b j k').1
      simp only [Finset.mem_product, Finset.mem_range] at hj
      simp only [e] at h1
      omega
    have hnew : (Finset.range (d + 2) ×ˢ (Finset.univ : Finset (Fin 4))).image
        (fun p => canon b p.1 p.2) =
          insert (d + 1, if b d then 0 else 2) (insert (d + 1, 3) old) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
        Finset.mem_insert, Prod.exists]
      constructor
      · rintro ⟨j, k, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact Or.inr (Or.inr (Finset.mem_image.2 ⟨(j, k), by simpa using h, rfl⟩))
        · have h3 : (d, (3 : Fin 4)) ∈ old := canon_three b d ▸ hmem 3
          fin_cases k <;> cases t : b d <;>
            simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, t, hmem, h3]
      · rintro (rfl | rfl | h)
        · cases t : b d
          · exact ⟨d + 1, 2, by omega, by simp [canon_succ_two, t]⟩
          · exact ⟨d + 1, 0, by omega, by simp [canon_succ_zero, t]⟩
        · exact ⟨d + 1, 3, by omega, canon_three b _⟩
        · obtain ⟨⟨j, k⟩, hj, rfl⟩ := Finset.mem_image.1 h
          simp only [Finset.mem_product, Finset.mem_range] at hj
          exact ⟨j, k, by omega, rfl⟩
    rw [hnew, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hnot _), ih]
    · omega
    · cases t : b d <;> simp [hnot]

/-- A snake graph with `d + 1` tiles has `2 d + 4` vertices: each tile adds two to the four
corners of the first, whatever the turns. -/
theorem natCard_snakeVertex (c : CrossingPath side (d + 1)) :
    Nat.card c.SnakeVertex = 2 * d + 4 := by
  rw [← card_image_canon c.turn d, ← Set.ncard_coe_finset,
    ← Nat.card_range_of_injective c.firstCorner_injective, Nat.card_coe_set_eq]
  congr 1
  ext x
  simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨v, rfl⟩
    induction v using Quot.ind with | _ p => exact ⟨p.1, p.2, p.1.2, rfl⟩
  · rintro ⟨j, k, hj, rfl⟩
    exact ⟨Quot.mk _ (⟨j, hj⟩, k), rfl⟩

/-- The minimal matching is the perfect matching of boundary edges that avoids the two edges
counterclockwise from the diagonal of the first tile, the edges `0` and `2`. -/
theorem isMinimalMatching_iff_avoids (hd : 0 < d) (P : Finset c.SnakeEdge) :
    c.IsMinimalMatching P ↔ c.IsPerfectMatching P ∧
      (∀ e ∈ P, ∀ j : Fin d, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ c.sharedOut e.1.1 j) ∧
        ∀ e ∈ P, (e.1.1 : ℕ) = 0 → e.1.2 ≠ 0 ∧ e.1.2 ≠ 2 := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun e he h0 => ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · have := c.mem_iff_tileEdges.1 (h.eq_zero ▸ he)
    rw [c.tileEdges_heightMatching, h0] at this
    constructor <;> intro hk <;> rw [hk] at this <;>
      simp [ofHeight_first_zero, ofHeight_two] at this
  · have hE := (c.isPerfectMatching_iff P).1 h.1
    by_contra hne
    obtain ⟨e, he, e1, e2⟩ : c.tileEdges P 0 0 :=
      (hE.first hd).2 fun ⟨e, he, e1, e2⟩ => hne ⟨e, he, e1, e2⟩
    exact (h.2.2 e he e1).1 e2

/-- A snake graph with a tile has exactly two perfect matchings made of boundary edges. -/
theorem card_boundaryMatchings (hd : 0 < d) : (c.perfectMatchings.filter fun P =>
    ∀ e ∈ P, ∀ j : Fin d, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ c.sharedOut e.1.1 j).card = 2 := by
  classical
  have hne : c.heightMatching (fun _ => false) ≠ c.heightMatching fun _ => true := fun h => by
    have := congrArg (fun P => c.tileEdges P 0 1) h
    simp [c.tileEdges_heightMatching, ofHeight_first_one, hd] at this
  have hshared : ∀ P : Finset c.SnakeEdge,
      (∀ e ∈ P, ∀ j : Fin d, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ c.sharedOut e.1.1 j) ↔
        ∀ j, j + 1 < d → ¬ c.tileEdges P j (outSide c.turn j) := fun P => by
    constructor
    · rintro h j hj ⟨e, he, rfl, hk⟩
      exact h e he ⟨e.1.1 + 1, hj⟩ rfl (by rw [hk, (c.shared_eq rfl).1])
    · exact fun h e he j hj hk => h e.1.1 (by omega) ⟨e, he, rfl, by rw [hk, (c.shared_eq hj).1]⟩
  have hmem : ∀ h : ℕ → Bool, Allowed c.turn d h → ((∀ j, j + 1 < d →
      ¬ ofHeight c.turn d h j (outSide c.turn j)) ↔ ∀ j, j + 1 < d → h j = h (j + 1)) :=
    fun h hA => forall_congr' fun j => imp_congr_right fun hj => by
      have := hA j hj
      have hj' : j < d := by omega
      cases e : c.turn j <;> cases e₁ : h j <;> cases e₂ : h (j + 1) <;>
        simp_all [outSide, ofHeight_two, ofHeight_three, Joins]
  rw [← Finset.card_pair hne]
  congr 1
  ext P
  simp only [CrossingPath.perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, hshared]
  constructor
  · rintro ⟨hP, hs⟩
    have hE := (c.isPerfectMatching_iff P).1 hP
    rw [hE.eq_ofHeight, hmem _ hE.allowed] at hs
    rw [← c.heightMatching_heightOf hP]
    have key : ∀ j < d, heightOf c.turn (c.tileEdges P) j = heightOf c.turn (c.tileEdges P) 0 := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => exact fun hj => (hs j hj).symm.trans (ih (by omega))
    have hc : c.heightMatching (heightOf c.turn (c.tileEdges P)) =
        c.heightMatching fun _ => heightOf c.turn (c.tileEdges P) 0 := by
      rw [CrossingPath.heightMatching, CrossingPath.heightMatching, ofHeight_congr key]
    rw [hc]
    cases heightOf c.turn (c.tileEdges P) 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h : ∀ x : Bool, Allowed c.turn d fun _ => x := fun _ _ _ => Or.inl rfl
    rintro (rfl | rfl) <;> refine ⟨c.isPerfectMatching_heightMatching (h _), ?_⟩ <;>
      rw [c.tileEdges_heightMatching, hmem _ (h _)] <;> exact fun _ _ => rfl

/-- The four corners of a tile are four vertices. -/
theorem canon_injective (b : ℕ → Bool) (j : ℕ) : Function.Injective (canon b j) := by
  rcases j with _ | _ | j
  · exact Prod.mk_right_injective 0
  · intro k k'
    fin_cases k <;> fin_cases k' <;> cases h : b 0 <;>
      simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, canon_first, h]
  · intro k k'
    fin_cases k <;> fin_cases k' <;> cases h : b (j + 1) <;> cases h' : b j <;>
      simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, h, h'] <;> omega

/-- An edge has an end that is in no earlier tile. -/
theorem max_canon_fst {b : ℕ → Bool} {j : ℕ} {k : Fin 4} (h : Owned b j k) :
    max (canon b j k).1 (canon b j (k + 1)).1 = j := by
  rcases j with _ | j
  · rfl
  · have h1 := (canon_fst b (j + 1) k).1
    have h2 := (canon_fst b (j + 1) (k + 1)).1
    revert h h1 h2
    fin_cases k <;> cases e : b j <;>
      simp [Owned, inSide, canon_succ_zero, canon_succ_two, canon_three, e]

/-- An edge is not a loop. -/
theorem not_isDiag_edgeEnds (e : c.SnakeEdge) : ¬ (c.edgeEnds e).IsDiag := fun h =>
  (by decide : ∀ k : Fin 4, k ≠ k + 1) e.1.2 <|
    canon_injective c.turn e.1.1 (congrArg c.firstCorner (Sym2.mk_isDiag_iff.1 h))

/-- Two edges do not have the same ends. -/
theorem edgeEnds_injective : Function.Injective c.edgeEnds := fun e e' h => by
  have h1 := max_canon_fst ((c.owned_iff e.1).1 e.2)
  have h2 := max_canon_fst ((c.owned_iff e'.1).1 e'.2)
  have hj : (e.1.1 : ℕ) = e'.1.1 := by
    rw [← h1, ← h2]
    rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact congrArg₂ (fun v w => max (c.firstCorner v).1 (c.firstCorner w).1) a b
    · rw [max_comm]
      exact congrArg₂ (fun v w => max (c.firstCorner v).1 (c.firstCorner w).1) b a
  have key : ∀ v w, canon c.turn e.1.1 v = canon c.turn e'.1.1 w → v = w := fun v w h =>
    canon_injective c.turn e.1.1 (hj ▸ h)
  refine c.edge_ext hj ?_
  rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, b⟩
  · exact key _ _ (congrArg c.firstCorner a)
  · exact absurd (key _ _ (congrArg c.firstCorner b)) <|
      (by decide : ∀ k k' : Fin 4, k = k' + 1 → k + 1 ≠ k') _ _ (key _ _ (congrArg c.firstCorner a))

/-- The snake graph is a simple graph, and its perfect matchings are the perfect matchings of
Mathlib. -/
theorem isPerfectMatching_iff_subgraph (P : Finset c.SnakeEdge) : c.IsPerfectMatching P ↔
    (SimpleGraph.toSubgraph (G := .fromEdgeSet (Set.range c.edgeEnds))
      (.fromEdgeSet (c.edgeEnds '' P)) (SimpleGraph.fromEdgeSet_mono
        (Set.image_subset_range _ _))).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  refine forall_congr' fun v => ?_
  have hadj : ∀ w, s(v, w) ∈ c.edgeEnds '' P → v ≠ w := by
    rintro w ⟨e, -, he⟩ rfl
    exact not_isDiag_edgeEnds c e (he ▸ rfl)
  simp only [SimpleGraph.toSubgraph_adj, SimpleGraph.fromEdgeSet_adj, ne_eq]
  constructor
  · rintro ⟨e, ⟨he, w, hw⟩, huniq⟩
    refine ⟨w, ⟨⟨e, he, hw⟩, hadj w ⟨e, he, hw⟩⟩, ?_⟩
    rintro w' ⟨⟨e', he', hw'⟩, -⟩
    have := huniq e' ⟨he', w', hw'⟩
    exact (Sym2.congr_right.1 (hw.symm.trans (this ▸ hw'))).symm
  · rintro ⟨w, ⟨⟨e, he, hw⟩, -⟩, huniq⟩
    refine ⟨e, ⟨he, w, hw⟩, ?_⟩
    rintro e' ⟨he', w', hw'⟩
    have := huniq w' ⟨⟨e', he', hw'⟩, hadj w' ⟨e', he', hw'⟩⟩
    exact edgeEnds_injective c (hw'.trans (this ▸ hw.symm))

open scoped Classical in
/-- The tiles of the height set are those that the cycles enclose: the edges that lie in exactly one
of the two matchings are the boundary edges of the union of these tiles, the sides of exactly one of
them. -/
theorem mem_symmDiff_iff_existsUnique {Pmin P : Finset c.SnakeEdge} {J : Finset (Fin d)}
    (h : c.IsHeightSet Pmin P J) (e : c.SnakeEdge) :
    e ∈ symmDiff Pmin P ↔ ∃! j, j ∈ J ∧ ∃ i, c.IsTileEdge j i e := by
  set N := J.filter fun j => ∃ i, c.IsTileEdge j i e with hN
  have hle : N.card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (t := {(e.1.1 : ℕ), (e.1.1 : ℕ) + 1}) Fin.val
      (fun t ht => ?_) Fin.val_injective.injOn).trans Finset.card_le_two
    obtain ⟨i, hi | ⟨hi, -⟩⟩ := (Finset.mem_filter.1 ht).2
    · simp [hi]
    · simp [hi]
  have h1 : e ∈ symmDiff Pmin P ↔ Odd N.card := by
    rw [← h.2.2 e, Finset.mem_symmDiff]
    tauto
  have h2 : Odd N.card ↔ N.card = 1 := by
    interval_cases N.card <;> simp +decide
  rw [h1, h2, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, ExistsUnique, hN, Finset.mem_filter]

/-- The height monomial: the product over the tiles in the height set of the variables of their
diagonals is the product over the arcs `k` of the powers `h k ^ m k`, for the number `m k` of these
tiles whose diagonal is labelled `k`. -/
theorem heightMonomial_eq [Fintype ι] [DecidableEq ι] {A : Type*} [CommMonoid A] (h : ι → A)
    (J : Finset (Fin d)) : ∏ j ∈ J, h (c.label j) = ∏ k, h k ^ (J.filter fun j => c.label j = k).card := by
  rw [← Finset.prod_fiberwise J c.label]
  exact Finset.prod_congr rfl fun k _ => Finset.prod_eq_pow_card fun j hj => by
    rw [(Finset.mem_filter.1 hj).2]

end General

section Drawing

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The lower left corner of the tile `j`, drawn as a unit square to the right of the tile before
or above it. -/
def place (b : ℕ → Bool) : ℕ → ℤ × ℤ
  | 0 => 0
  | j + 1 => place b j + if b j = decide (Even j) then (1, 0) else (0, 1)

/-- The corners of a unit square in the order of the numbering: counterclockwise, or clockwise. -/
def corner (ccw : Prop) [Decidable ccw] : Fin 4 → ℤ × ℤ :=
  if ccw then ![(0, 1), (0, 0), (1, 0), (1, 1)] else ![(1, 0), (0, 0), (0, 1), (1, 1)]

/-- The sum of the coordinates of a corner. -/
theorem sum_corner (b : ℕ → Bool) (j : ℕ) (k : Fin 4) :
    (place b j + corner (Even j) k).1 + (place b j + corner (Even j) k).2 =
      j + ![1, 0, 1, 2] k := by
  have h : (place b j).1 + (place b j).2 = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [place]
      split <;> simp <;> linarith
  rw [corner]
  split <;> fin_cases k <;> simp <;> linarith

theorem corner_injective (p : Prop) [Decidable p] : Function.Injective (corner p) := by
  intro k l
  rw [corner]
  split <;> fin_cases k <;> fin_cases l <;> simp

/-- A corner on the shared edge is drawn at one place. -/
theorem place_succ (b : ℕ → Bool) (j : ℕ) :
    (b j = true → place b (j + 1) + corner (Even (j + 1)) 1 = place b j + corner (Even j) 2 ∧
      place b (j + 1) + corner (Even (j + 1)) 2 = place b j + corner (Even j) 3) ∧
    (b j = false → place b (j + 1) + corner (Even (j + 1)) 0 = place b j + corner (Even j) 3 ∧
      place b (j + 1) + corner (Even (j + 1)) 1 = place b j + corner (Even j) 0) := by
  by_cases h : Even j <;> refine ⟨fun t => ?_, fun t => ?_⟩ <;>
    simp [place, corner, h, t, Nat.even_add_one, add_assoc]

theorem place_canon (b : ℕ → Bool) : ∀ (j : ℕ) (k : Fin 4),
    place b (canon b j k).1 + corner (Even (canon b j k).1) (canon b j k).2 =
      place b j + corner (Even j) k := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro k
    have h := place_succ b j
    cases t : b j
    · have h := h.2 t
      by_cases h0 : k = 0
      · rw [h0, h.1, ← ih 3]
        simp [canon, t]
      by_cases h1 : k = 1
      · rw [h1, h.2, ← ih 0]
        simp [canon, t]
      · simp [canon, t, h0, h1]
    · have h := h.1 t
      by_cases h1 : k = 1
      · rw [h1, h.1, ← ih 2]
        simp [canon, t]
      by_cases h2 : k = 2
      · rw [h2, h.2, ← ih 3]
        simp [canon, t]
      · simp [canon, t, h1, h2]

theorem canon_eq_of_place_eq (b : ℕ → Bool) : ∀ (n j : ℕ) (k l : Fin 4), j ≤ n →
    place b j + corner (Even j) k = place b n + corner (Even n) l → canon b j k = canon b n l := by
  intro n
  induction n with
  | zero =>
    intro j k l hj h
    obtain rfl : j = 0 := by omega
    rw [corner_injective _ (add_left_cancel h)]
  | succ n ih =>
    intro j k l hj h
    rcases hj.eq_or_lt with rfl | hj
    · rw [corner_injective _ (add_left_cancel h)]
    have hs := sum_corner b j k
    rw [h, sum_corner] at hs
    have hp := place_succ b n
    have h3 : l ≠ 3 := by
      rintro rfl
      revert hs
      fin_cases k <;> simp <;> omega
    have hn : ∀ l' : Fin 4, place b (n + 1) + corner (Even (n + 1)) l' =
        place b n + corner (Even n) 3 → l' ≠ l → l ≠ 1 → False := by
      intro l' e hl h1
      have hk : k = 3 ∧ j = n := by
        revert hs h1 h3
        fin_cases k <;> fin_cases l <;> simp <;> omega
      obtain ⟨rfl, rfl⟩ := hk
      exact hl (corner_injective _ (add_left_cancel (e.trans h)))
    cases t : b n
    · have hp := hp.2 t
      by_cases h0 : l = 0
      · subst h0
        rw [ih j k 3 (by omega) (h.trans hp.1)]
        simp [canon, t]
      by_cases h1 : l = 1
      · subst h1
        rw [ih j k 0 (by omega) (h.trans hp.2)]
        simp [canon, t]
      · exact (hn 0 hp.1 (Ne.symm h0) h1).elim
    · have hp := hp.1 t
      by_cases h1 : l = 1
      · subst h1
        rw [ih j k 2 (by omega) (h.trans hp.1)]
        simp [canon, t]
      by_cases h2 : l = 2
      · subst h2
        rw [ih j k 3 (by omega) (h.trans hp.2)]
        simp [canon, t]
      · exact (hn 2 hp.2 (Ne.symm h2) h1).elim

/-- The snake graph is drawn in the plane with its tiles as unit squares, each to the right of the
one before or above it, and in turn in the orientation of the surface and against it. -/
theorem exists_drawing : ∃ (φ : c.SnakeVertex → ℤ × ℤ) (s : Fin d → ℤ × ℤ), Function.Injective φ ∧
    (∀ j k, φ (vertexAt c (j, k)) = s j + corner (Even (j : ℕ)) k) ∧
      ∀ j j' : Fin d, (j : ℕ) + 1 = j' → s j' = s j + (1, 0) ∨ s j' = s j + (0, 1) := by
  refine ⟨fun v => place c.turn (c.firstCorner v).1 +
    corner (Even (c.firstCorner v).1) (c.firstCorner v).2, fun j => place c.turn j, ?_,
    fun j k => place_canon c.turn j k, fun j j' h => ?_⟩
  · intro v w h
    induction v using Quot.ind with | _ p =>
    induction w using Quot.ind with | _ q =>
    have h : place c.turn p.1 + corner (Even (p.1 : ℕ)) p.2 =
        place c.turn q.1 + corner (Even (q.1 : ℕ)) q.2 :=
      (place_canon c.turn p.1 p.2).symm.trans (h.trans (place_canon c.turn q.1 q.2))
    refine c.firstCorner_injective ?_
    rcases le_total (p.1 : ℕ) q.1 with hpq | hpq
    · exact canon_eq_of_place_eq _ _ _ _ _ hpq h
    · exact (canon_eq_of_place_eq _ _ _ _ _ hpq h.symm).symm
  · beta_reduce
    rw [← h, place]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end Drawing

section ThirdSide

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The corner of the tile `j` at the vertex `v` of its first triangle, which is left by a side of
its own. -/
def firstAt (j : Fin d) (v : Fin 3) : Fin 4 :=
  ![2, 0, 1] (v - c.exit j)

/-- The corner of the tile `j` at the vertex `v` of its second triangle. -/
def secondAt (j : Fin d) (v : Fin 3) : Fin 4 :=
  ![0, 2, 3] (v - c.entry j)

/-- The triangle between two crossings lies in both tiles, and these are glued along its third
side: its vertex `v` is one vertex of the snake graph if `v` is an end of that side, and two if
not. -/
theorem vertexAt_eq_iff {j j' : Fin d} (h : (j : ℕ) + 1 = j') (v : Fin 3) :
    vertexAt c (j, secondAt c j v) = vertexAt c (j', firstAt c j' v) ↔
      ∃ m, m ≠ c.entry j ∧ m ≠ c.exit j' ∧ (v = m ∨ v = m + 1) := by
  have hne := c.entry_ne_exit j j' h
  obtain ⟨j', hj'⟩ := j'
  obtain rfl : (j : ℕ) + 1 = j' := h
  refine (c.firstCorner_injective.eq_iff (a := Quot.mk _ _) (b := Quot.mk _ _)).symm.trans ?_
  change canon c.turn j _ = canon c.turn (j + 1) _ ↔ _
  have ht : c.turn j = decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry j + 1) := by
    simp [CrossingPath.turn, hj']
  have hc : ∀ k k', canon c.turn j k ≠ ((j : ℕ) + 1, k') := fun k k' => canon_ne _ k k' (by omega)
  revert ht hne
  unfold firstAt secondAt
  generalize c.exit ⟨j + 1, hj'⟩ = x
  generalize c.entry j = n
  intro hne ht
  fin_cases n <;> fin_cases x <;> fin_cases v <;>
    simp [canon, Fin.exists_fin_succ, hc] at hne ht ⊢ <;> simp [ht, hc]

/-- The edge shared by two tiles carries the label of the third side of their common triangle. -/
theorem edgeLabel_third {j j' : Fin d} (h : (j : ℕ) + 1 = j') {m : Fin 3} (hm : m ≠ c.entry j)
    (hm' : m ≠ c.exit j') (e : c.SnakeEdge) (he : e.1 = (j, c.sharedOut j j')) :
    c.edgeLabel e = side (c.face j.succ) m := by
  have hne := c.entry_ne_exit j j' h
  have key : ∀ n x m : Fin 3, n ≠ x → m ≠ n → m ≠ x → m = if x = n + 1 then n + 2 else n + 1 := by
    decide
  rw [key _ _ _ hne hm hm', CrossingPath.edgeLabel, he, CrossingPath.sharedOut]
  split <;> rfl

/-- In a triple tile the tiles are glued along the radius of the self-folded triangle, an arc on two
of its sides: its loop is crossed before the radius or after it. -/
theorem edgeLabel_radius {j j' : Fin d} (h : (j : ℕ) + 1 = j') {r : ι} {a b : Fin 3} (hab : a ≠ b)
    (ha : side (c.face j.succ) a = Sum.inl r) (hb : side (c.face j.succ) b = Sum.inl r)
    (hr : c.label j ≠ r ∨ c.label j' ≠ r) (e : c.SnakeEdge) (he : e.1 = (j, c.sharedOut j j')) :
    c.edgeLabel e = Sum.inl r := by
  have hn : ∀ i, side (c.face j.succ) i = Sum.inl r → c.label j ≠ r → i ≠ c.entry j := by
    rintro i hi hr rfl
    exact hr (Sum.inl_injective ((c.side_entry j).symm.trans hi))
  have hx : ∀ i, side (c.face j.succ) i = Sum.inl r → c.label j' ≠ r → i ≠ c.exit j' := by
    rintro i hi hr rfl
    have hj : j.succ = j'.castSucc := Fin.ext h
    exact hr (Sum.inl_injective ((c.side_exit j').symm.trans (hj ▸ hi)))
  have key : ∀ n x a b : Fin 3, a ≠ b → (a ≠ n ∧ b ≠ n) ∨ (a ≠ x ∧ b ≠ x) →
      (a ≠ n ∧ a ≠ x) ∨ (b ≠ n ∧ b ≠ x) := by
    decide
  rcases key (c.entry j) (c.exit j') a b hab (hr.imp (fun hr => ⟨hn a ha hr, hn b hb hr⟩)
    fun hr => ⟨hx a ha hr, hx b hb hr⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (edgeLabel_third c h h1 h2 e he).trans ha
  · exact (edgeLabel_third c h h1 h2 e he).trans hb

end ThirdSide

/-- For one crossing of the pentagon the minimal matching gives the coefficient-free monomial of
the exchange relation `x' x_k = y_k ∏ x_i ^ [b_ik]₊ + ∏ x_i ^ [-b_ik]₊`, read from the signed
adjacency `b_ik` of the triangles. -/
theorem minimal_weight_exchange : ∀ (w : Fin 2 → ℚ) (c : CrossingPath pentagonSides 1)
    (P : Finset c.SnakeEdge), c.IsMinimalMatching P →
      c.matchingWeight w P = ∏ i, w i ^
        (Surface.skewAdjacency pentagonSides (Sum.inl i) (Sum.inl (c.label 0))).toNat := by
  classical
  intro w c P hP
  obtain rfl := hP.eq_zero
  let a : c.SnakeEdge := ⟨(0, 1), fun j h => absurd h (by simp)⟩
  let b : c.SnakeEdge := ⟨(0, 3), fun j h => absurd h (by simp)⟩
  have hv : ∀ x y : c.SnakeEdge, x = y ↔ x.1 = y.1 := fun x y =>
    ⟨congrArg Subtype.val, Subtype.ext⟩
  have hab : a ∉ ({b} : Finset c.SnakeEdge) := by
    rw [Finset.mem_singleton, hv]
    simp [a, b]
  have hE : c.heightMatching (fun _ => false) = {a, b} := by
    ext e
    rw [c.mem_iff_tileEdges, c.tileEdges_heightMatching, Finset.mem_insert, Finset.mem_singleton,
      hv, hv]
    obtain ⟨⟨j, k⟩, hj⟩ := e
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    fin_cases k <;>
      simp [a, b, ofHeight_first_zero, ofHeight_first_one, ofHeight_two, ofHeight_three, Joins]
  rw [hE, CrossingPath.matchingWeight, Finset.prod_insert hab, Finset.prod_singleton]
  have key : ∀ (f g i j : Fin 3) (l : Fin 2), pentagonSides f i = Sum.inl l →
      pentagonSides g j = Sum.inl l → (f, i) ≠ (g, j) → ∀ t : Fin 2,
        (if pentagonSides f (i + 2) = Sum.inl t then 1 else 0) +
          (if pentagonSides g (j + 2) = Sum.inl t then 1 else 0) =
        (Surface.skewAdjacency pentagonSides (Sum.inl t) (Sum.inl l)).toNat := by
    unfold Surface.skewAdjacency
    decide +kernel
  simp only [← key _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0), pow_add,
    Finset.prod_mul_distrib]
  have hw : ∀ x : Fin 2 ⊕ Fin 5, Sum.elim w (fun _ => (1 : ℚ)) x =
      ∏ t, w t ^ (if x = Sum.inl t then 1 else 0) := fun x => by
    rcases x with t | t
    · fin_cases t <;> simp
    · simp
  exact congrArg₂ (· * ·) (hw _) (hw _)

/-- The five crossings through a self-folded triangle in a bigon: twelve vertices and sixteen
edges; the middle tile has the loop on two neighbouring sides and is glued to both its neighbours
along the inner side of the self-folded triangle. -/
theorem tripleTile_values : Nat.card tripleTilePath.SnakeVertex = 12 ∧
    Fintype.card tripleTilePath.SnakeEdge = 16 ∧
    (∀ e : tripleTilePath.SnakeEdge, e.1 = (2, 1) ∨ e.1 = (2, 2) →
      tripleTilePath.edgeLabel e = Sum.inl 1) ∧
    (∀ e : tripleTilePath.SnakeEdge, e.1 = (1, 3) ∨ e.1 = (2, 3) →
      tripleTilePath.edgeLabel e = Sum.inl 0) ∧
    tripleTilePath.sharedOut 1 2 = 3 ∧ tripleTilePath.sharedOut 2 3 = 3 :=
  ⟨natCard_snakeVertex tripleTilePath, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The minimal matching of the five tiles. -/
theorem tripleTile_minimal : ∀ P, tripleTilePath.IsMinimalMatching P ↔
    ∀ e : tripleTilePath.SnakeEdge, e ∈ P ↔
      e.1 ∈ ({(0, 1), (0, 3), (2, 1), (3, 1), (3, 3), (4, 3)} : Finset (Fin 5 × Fin 4)) := by
  have key : ∀ e : tripleTilePath.SnakeEdge,
      e ∈ tripleTilePath.heightMatching (fun _ => false) ↔
        e.1 ∈ ({(0, 1), (0, 3), (2, 1), (3, 1), (3, 3), (4, 3)} : Finset (Fin 5 × Fin 4)) := by
    intro e
    rw [tripleTilePath.mem_iff_tileEdges, tripleTilePath.tileEdges_heightMatching]
    obtain ⟨⟨j, k⟩, hjk⟩ := e
    revert hjk
    fin_cases j <;> fin_cases k <;> intro hjk <;>
      first
      | exact absurd hjk (by decide +kernel)
      | simp [ofHeight_first_zero, ofHeight_first_one,
          ofHeight_succ_zero, ofHeight_succ_one, ofHeight_two, ofHeight_three, Joins,
          CrossingPath.turn, tripleTilePath]
  intro P
  refine ⟨fun h e => h.eq_zero ▸ key e, fun h => ?_⟩
  rw [show P = tripleTilePath.heightMatching fun _ => false from
    Finset.ext fun e => (h e).trans (key e).symm]
  exact tripleTilePath.isMinimalMatching_zero (by norm_num)

section Boundary

open scoped Manifold

/-- The edges of weight one for all variables of the arcs are the boundary segments of the
surface. -/
theorem matchingWeight_singleton_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
    (R : Realisation o T) {d : ℕ} (c : CrossingPath R.triangulation.side d) (e : c.SnakeEdge) :
    (∀ w : ι → ℚ, c.matchingWeight w {e} = 1) ↔
      R.triangulation.IsBoundaryEdge (c.edgeLabel e) := by
  simp only [CrossingPath.matchingWeight, Finset.prod_singleton, R.isBoundaryEdge_iff]
  rcases c.edgeLabel e with i | b
  · simpa using ⟨fun _ => 2, by norm_num⟩
  · simp

/-- In any triangulation with the labelled sides of a path, an edge labelled in `E` is a boundary
segment. -/
theorem isBoundaryEdge_of_edgeLabel {X F ι E : Type*} [TopologicalSpace X]
    (T : Surface.IdealTriangulation X F (ι ⊕ E)) {d : ℕ} (c : CrossingPath T.side d)
    (e : c.SnakeEdge) (b : E) (h : c.edgeLabel e = Sum.inr b) :
    T.IsBoundaryEdge (c.edgeLabel e) := by
  obtain ⟨f, k, hf⟩ := T.side_surjective (Sum.inr b)
  exact h ▸ ⟨(f, k), hf, fun q hq => c.eq_of_side_inr b q (f, k) hq hf⟩

end Boundary

section Annulus

/-- An annulus with two marked points on each boundary circle, cut into four triangles by the arcs
`0, 1, 2, 3` from one circle to the other: the triangle `i` lies between the arcs `i` and `i + 1`.
-/
def annulusSides : Fin 4 → Fin 3 → Fin 4 ⊕ Fin 4 :=
  ![![Sum.inl 0, Sum.inr 0, Sum.inl 1], ![Sum.inl 1, Sum.inr 1, Sum.inl 2],
    ![Sum.inl 2, Sum.inl 3, Sum.inr 2], ![Sum.inl 3, Sum.inl 0, Sum.inr 3]]

/-- An arc round the annulus, which crosses one of the four arcs twice. -/
def annulusPath : CrossingPath annulusSides 5 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![3, 0, 1, 2, 3, 0]
  exit := ![1, 2, 2, 1, 1]
  entry := ![0, 0, 0, 0, 0]
  label := ![0, 1, 2, 3, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- The snake graph of the arc round the annulus has five tiles and ten perfect matchings. The
lowest one contains the edge of the first tile that is labelled by the fourth arc. The first and the
last tile lie over the same two triangles; unlike in a band graph they have no vertex in common. -/
theorem annulus_values : Nat.card annulusPath.SnakeVertex = 12 ∧
    annulusPath.perfectMatchings.card = 10 ∧
    (∀ k l, vertexAt annulusPath (0, k) ≠ vertexAt annulusPath (4, l)) ∧
    ∀ P, annulusPath.IsMinimalMatching P →
      ∃ e ∈ P, e.1.1 = 0 ∧ annulusPath.edgeLabel e = Sum.inl 3 := by
  refine ⟨natCard_snakeVertex annulusPath, ?_, fun k l h => ?_, fun P hP => ?_⟩
  · rw [Finset.card_eq_sum_ones, annulusPath.sum_perfectMatchings (by norm_num)]
    decide +kernel
  · have key : ∀ k l, canon annulusPath.turn 0 k ≠ canon annulusPath.turn 4 l := by decide +kernel
    exact key k l (congrArg annulusPath.firstCorner h)
  · obtain ⟨e, he, h0, h1⟩ := hP.2.2
    refine ⟨e, he, Fin.ext h0, ?_⟩
    have h : e.1 = (0, 1) := Prod.ext (Fin.ext h0) h1
    rw [CrossingPath.edgeLabel, h]
    rfl

end Annulus

section Disk

open Cluster.Farey

/-- A disk with three punctures and four marked points on its boundary, cut into eight triangles by
a loop `0`, its radius `1` and eight further arcs `2, …, 9`. -/
def diskSides : Fin 8 → Fin 3 → Fin 10 ⊕ Fin 4 :=
  ![![Sum.inl 0, Sum.inl 1, Sum.inl 1], ![Sum.inl 0, Sum.inl 2, Sum.inr 0],
    ![Sum.inl 2, Sum.inr 1, Sum.inl 3], ![Sum.inl 3, Sum.inl 4, Sum.inr 2],
    ![Sum.inl 4, Sum.inl 5, Sum.inl 9], ![Sum.inl 5, Sum.inl 6, Sum.inl 8],
    ![Sum.inl 6, Sum.inr 3, Sum.inl 7], ![Sum.inl 7, Sum.inl 9, Sum.inl 8]]

/-- An arc round the puncture in the loop and on across the arcs `2, 3, 4, 5`. -/
def diskPath : CrossingPath diskSides 7 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![1, 0, 0, 1, 2, 3, 4, 5]
  exit := ![0, 1, 0, 1, 2, 1, 1]
  entry := ![0, 2, 0, 0, 0, 0, 0]
  label := ![0, 1, 0, 2, 3, 4, 5]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- The side glued to each side of the disk. -/
def diskGlue (a : Fin 8 × Fin 3) : Fin 8 × Fin 3 :=
  (![![(1, 0), (0, 2), (0, 1)], ![(0, 0), (2, 0), (1, 2)], ![(1, 1), (2, 1), (3, 0)],
    ![(2, 2), (4, 0), (3, 2)], ![(3, 1), (5, 0), (7, 1)], ![(4, 1), (6, 0), (7, 2)],
    ![(5, 1), (6, 1), (7, 0)], ![(6, 2), (4, 2), (5, 2)]] : Fin 8 → Fin 3 → Fin 8 × Fin 3) a.1 a.2

/-- The snake graph of the arc has nineteen perfect matchings. -/
theorem card_perfectMatchings_disk : diskPath.perfectMatchings.card = 19 := by
  rw [Finset.card_eq_sum_ones, diskPath.sum_perfectMatchings (by norm_num)]
  decide +kernel

/-- The Laurent expansion of the variable of the arc as computed in the source, with `x 0`, `x 1`
and `y 0`, `y 1` for the radius notched and plain: the loop weighs `x 0 * x 1`, and the radius has
the coefficient `y 1 / y 0`. -/
theorem disk_expansion {K : Type*} [Field K] (x y : Fin 10 → K) (hx : ∀ i, x i ≠ 0) (hy : y 0 ≠ 0)
    {Pmin : Finset diskPath.SnakeEdge} (hmin : diskPath.IsMinimalMatching Pmin)
    (J : Finset diskPath.SnakeEdge → Finset (Fin 7))
    (hJ : ∀ Q, diskPath.IsPerfectMatching Q → diskPath.IsHeightSet Pmin Q (J Q)) :
    let w : Fin 10 → K := Function.update x 0 (x 0 * x 1)
    let v : Fin 10 → K := Function.update y 1 (y 1 / y 0)
    (∑ Q ∈ diskPath.perfectMatchings,
        (∏ j ∈ J Q, v (diskPath.label j)) * diskPath.matchingWeight w Q) /
      ∏ j, w (diskPath.label j) =
    (x 0 * x 1 * x 3 ^ 2 * x 4 * x 8 + y 2 * (x 3 * x 4 * x 8) +
      y 5 * (x 0 * x 1 * x 3 ^ 2 * x 6 * x 9) + y 0 * y 2 * (x 2 * x 3 * x 4 * x 8) +
      y 2 * y 5 * (x 3 * x 6 * x 9) + y 4 * y 5 * (x 0 * x 1 * x 3 * x 5 * x 6) +
      y 1 * y 2 * (x 2 * x 3 * x 4 * x 8) + y 0 * y 2 * y 5 * (x 2 * x 3 * x 6 * x 9) +
      y 2 * y 4 * y 5 * (x 5 * x 6) + y 0 * y 1 * y 2 * (x 2 ^ 2 * x 3 * x 4 * x 8) +
      y 1 * y 2 * y 5 * (x 2 * x 3 * x 6 * x 9) + y 0 * y 2 * y 4 * y 5 * (x 2 * x 5 * x 6) +
      y 2 * y 3 * y 4 * y 5 * (x 2 * x 4 * x 5 * x 6) +
      y 0 * y 1 * y 2 * y 5 * (x 2 ^ 2 * x 3 * x 6 * x 9) +
      y 1 * y 2 * y 4 * y 5 * (x 2 * x 5 * x 6) +
      y 0 * y 2 * y 3 * y 4 * y 5 * (x 2 ^ 2 * x 4 * x 5 * x 6) +
      y 0 * y 1 * y 2 * y 4 * y 5 * (x 2 ^ 2 * x 5 * x 6) +
      y 1 * y 2 * y 3 * y 4 * y 5 * (x 2 ^ 2 * x 4 * x 5 * x 6) +
      y 0 * y 1 * y 2 * y 3 * y 4 * y 5 * (x 2 ^ 3 * x 4 * x 5 * x 6)) /
      (x 0 * x 1 * x 2 * x 3 * x 4 * x 5) := by
  intro w v
  have hcross : ∏ j, w (diskPath.label j) = x 0 ^ 2 * x 1 ^ 3 * x 2 * x 3 * x 4 * x 5 := by
    simp [Fin.prod_univ_succ, diskPath, w, Function.update]
    ring
  rw [diskPath.sum_perfectMatchings_eq_stripSum w v (by norm_num) (glue := diskGlue)
    (fun j => by fin_cases j <;> rfl) hmin J hJ, hcross,
    show diskPath.turnBits = [false, false, false, true, false, false] by decide +kernel]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  simp only [stripSum, stripStart, stripNext, cond_true, cond_false, diskPath,
    CrossingPath.exitDart, diskGlue, diskSides]
  simp [w, v, Function.update]
  field_simp
  ring

end Disk

end MarkedSurface.SnakeGraphTest

end
