/-
Tests for the link models of foams.
-/
import Canon.LinkPoly.FoamEvaluation.LinkModel
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundaryLink
import Canon.LinkPoly.FoamEvaluation.Slab
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# Tests for the link models of foams

* The three models and subdivisions of them are links of interior points: the triangle, the square,
  the theta graph with one, two and three inner points on its arcs, the complete graph on four
  points and the same with one edge subdivided.
* Not links of interior points: a path, also one that is infinite both ways, one point, no points,
  two circles, two circles joined by an edge, two circles with a common point, the complete
  bipartite graph with six branch points, the square with two opposite sides doubled, a tree.
* Links of boundary points: paths with two or more points, subdivided letters `Y`.  Not such
  links: one point, a circle, a star with four rays, the letter `H`, two separate segments, an
  infinite half-line.
* No graph is of both kinds.
* In a triangulation every vertex has at least two neighbours, so one point is never a link.
* In a foam these are the links of exactly the ends of boundary sides; in a foam with boundary two
  webs they occur only in the two planes of the webs.
* At an end of the common edge of three pages the link is of this kind with one branch point, at
  an outer corner of a page with none.
-/

namespace GlFoam.LinkModelTest

open FiniteCheck

/-- The graph with the listed edges. -/
def ofEdges {n : ℕ} (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ l ∨ (y, x) ∈ l)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (l : List (Fin n × Fin n)) : DecidableRel (ofEdges l).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ l ∨ (y, x) ∈ l)))

theorem interior_of_check {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (h : reach G.Adj n 0 = Finset.univ ∧
      (∀ w, (Finset.univ.filter fun x => G.Adj w x).card = 2 ∨
        (Finset.univ.filter fun x => G.Adj w x).card = 3) ∧
      (∀ x y, G.Adj x y → y ∈ reach (without G x y).Adj n x) ∧
      ((branchFinset G).card = 0 ∨ (branchFinset G).card = 2 ∨ (branchFinset G).card = 4) ∧
      ∀ u ∈ branchFinset G, ∀ w ∈ branchFinset G, u ≠ w → w ∈ reach (avoiding G u w).Adj n u) :
    IsInteriorLink G :=
  isInteriorLink_of_check G n 0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem boundary_of_check {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (h : reach G.Adj n 0 = Finset.univ ∧
      (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => G.Adj p.1 p.2).card + 2 =
        2 * Fintype.card (Fin (n + 1)) ∧
      2 ≤ Fintype.card (Fin (n + 1)) ∧
      (∀ w, (Finset.univ.filter fun x => G.Adj w x).card ≤ 3) ∧ (branchFinset G).card ≤ 1) :
    IsBoundaryLink G :=
  isBoundaryLink_of_check G n 0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- The complete graph on three points, that is, the triangle. -/
theorem complete_three_interior : IsInteriorLink (⊤ : SimpleGraph (Fin 3)) :=
  interior_of_check _ (by decide +kernel)

/-- The complete graph on four points less one edge: a theta graph. -/
theorem complete_four_less_edge_interior :
    IsInteriorLink (SimpleGraph.fromRel (V := Fin 4) fun x y => x.val + y.val ≠ 1) :=
  interior_of_check _ (by decide +kernel)

/-- The path on three points: a boundary point inside an edge. -/
theorem path_three_boundary :
    IsBoundaryLink (SimpleGraph.fromRel (V := Fin 3) fun x y => x.val + 1 = y.val) :=
  boundary_of_check _ (by decide +kernel)

/-- The triangle: a regular point. -/
theorem triangle_interior : IsInteriorLink (ofEdges ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × _))) :=
  interior_of_check _ (by decide +kernel)

/-- The square: a regular point. -/
theorem square_interior :
    IsInteriorLink (ofEdges ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × _))) :=
  interior_of_check _ (by decide +kernel)

/-- The theta graph with one point inside each arc: a binding point. -/
theorem theta_interior :
    IsInteriorLink (ofEdges ([(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)] : List (Fin 5 × _))) :=
  interior_of_check _ (by decide +kernel)

/-- The complete graph on four points: a singular point. -/
theorem tetrahedron_interior :
    IsInteriorLink
      (ofEdges ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × _))) :=
  interior_of_check _ (by decide +kernel)

/-- The complete graph on four points with an edge subdivided: a singular point. -/
theorem tetrahedron_subdivided_interior :
    IsInteriorLink
      (ofEdges ([(0, 4), (4, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 5 × _))) :=
  interior_of_check _ (by decide +kernel)

/-- A path is no link of an interior point. -/
theorem path_not_interior : ¬ IsInteriorLink (ofEdges ([(0, 1), (1, 2)] : List (Fin 3 × _))) := by
  rintro ⟨-, h, -⟩
  have := h 0
  rw [ncard_neighborSet] at this
  revert this
  decide +kernel

/-- One point is no link of an interior point. -/
theorem point_not_interior : ¬ IsInteriorLink (ofEdges ([] : List (Fin 1 × _))) := by
  rintro ⟨-, h, -⟩
  have := h 0
  rw [ncard_neighborSet] at this
  revert this
  decide +kernel

/-- The graph on no points is no link of an interior point. -/
theorem no_points_not_interior : ¬ IsInteriorLink (⊥ : SimpleGraph Empty) := fun h =>
  h.1.nonempty.elim Empty.elim

/-- The path on the integers is no link of an interior point: links are finite graphs. -/
theorem line_not_interior : ¬ IsInteriorLink (SimpleGraph.hasse ℤ) := by
  rintro ⟨-, -, h, -⟩
  refine h s(0, 1) (by simp [Order.covBy_iff_add_one_eq]) ?_
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have key : ∀ {a b : ℤ}, ((SimpleGraph.hasse ℤ).deleteEdges {s(0, 1)}).Walk a b →
      (a ≤ 0 ↔ b ≤ 0) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hab _ ih =>
      rw [← ih]
      simp [Order.covBy_iff_add_one_eq] at hab
      omega
  exact absurd (key p) (by decide)

/-- Two circles are no link of an interior point. -/
theorem two_circles_not_interior : ¬ IsInteriorLink
    (ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] : List (Fin 6 × _))) := by
  rintro ⟨h, -⟩
  obtain ⟨p⟩ := h.preconnected 0 3
  have key : ∀ {a b : Fin 6}, (ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] :
      List (Fin 6 × _))).Walk a b → (a < 3 ↔ b < 3) := by
    have step : ∀ x y : Fin 6, (ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] :
        List (Fin 6 × _))).Adj x y → (x < 3 ↔ y < 3) := by decide
    intro a b q
    induction q with
    | nil => rfl
    | cons hab _ ih => exact (step _ _ hab).trans ih
  exact absurd (key p) (by decide)

/-- Two circles joined by an edge are no link of an interior point. -/
theorem handcuff_not_interior : ¬ IsInteriorLink
    (ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)] : List (Fin 6 × _))) := by
  rintro ⟨-, -, h, -⟩
  refine h s(0, 3) (by decide) ?_
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have key : ∀ {a b : Fin 6}, ((ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)] :
      List (Fin 6 × _))).deleteEdges {s(0, 3)}).Walk a b → (a < 3 ↔ b < 3) := by
    have step : ∀ x y : Fin 6,
        (ofEdges ([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)] :
          List (Fin 6 × _))).Adj x y → ¬ s(x, y) = s(0, 3) → (x < 3 ↔ y < 3) := by decide
    intro a b q
    induction q with
    | nil => rfl
    | cons hab _ ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
      exact (step _ _ hab.1 hab.2).trans ih
  exact absurd (key p) (by decide)

/-- Two circles with a common point are no link of an interior point. -/
theorem eight_not_interior : ¬ IsInteriorLink
    (ofEdges ([(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)] : List (Fin 5 × _))) := by
  rintro ⟨-, h, -⟩
  have := h 0
  rw [ncard_neighborSet] at this
  revert this
  decide +kernel

/-- Six branch points are too many. -/
theorem six_branch_points_not_interior : ¬ IsInteriorLink (ofEdges
    ([(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] :
      List (Fin 6 × _))) := by
  rintro ⟨-, -, -, h, -⟩
  rw [← coe_branchFinset, Set.ncard_coe_finset] at h
  revert h
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The square with two opposite sides doubled is no link of an interior point: two of its branch
points are joined only through a third. -/
theorem doubled_square_not_interior : ¬ IsInteriorLink (ofEdges
    ([(0, 1), (0, 4), (4, 1), (2, 3), (2, 5), (5, 3), (1, 2), (3, 0)] : List (Fin 6 × _))) := by
  rintro ⟨-, -, -, -, h⟩
  have hb : ∀ x : Fin 6, x ∈ branchPoints (ofEdges
      ([(0, 1), (0, 4), (4, 1), (2, 3), (2, 5), (5, 3), (1, 2), (3, 0)] : List (Fin 6 × _))) ↔
      x < 4 := by
    intro x
    rw [← coe_branchFinset, Finset.mem_coe]
    revert x
    decide +kernel
  obtain ⟨p, hp⟩ := h 0 ((hb 0).2 (by decide)) 2 ((hb 2).2 (by decide)) (by decide)
  have key : ∀ {a b : Fin 6} (q : (ofEdges ([(0, 1), (0, 4), (4, 1), (2, 3), (2, 5), (5, 3),
      (1, 2), (3, 0)] : List (Fin 6 × _))).Walk a b), (∀ x ∈ q.support, x ≠ 1 ∧ x ≠ 3) →
      (a = 0 ∨ a = 4 ↔ b = 0 ∨ b = 4) := by
    have step : ∀ x y : Fin 6, (ofEdges ([(0, 1), (0, 4), (4, 1), (2, 3), (2, 5), (5, 3), (1, 2),
        (3, 0)] : List (Fin 6 × _))).Adj x y → x ≠ 1 ∧ x ≠ 3 → y ≠ 1 ∧ y ≠ 3 →
          (x = 0 ∨ x = 4 ↔ y = 0 ∨ y = 4) := by decide
    intro a b q hq
    induction q with
    | nil => rfl
    | cons hab r ih =>
      rename_i x y z
      rw [← ih fun w hw => hq w (by simp [hw])]
      exact step x y hab (hq x (by simp)) (hq y (by simp))
  have := key p fun x hx => by
    constructor <;> rintro rfl <;>
      exact absurd (hp _ hx ((hb _).2 (by decide))) (by decide)
  exact absurd this (by decide)

/-- Two points joined: a boundary point inside an edge. -/
theorem segment_boundary : IsBoundaryLink (ofEdges ([(0, 1)] : List (Fin 2 × _))) :=
  boundary_of_check _ (by decide +kernel)

/-- A path: a boundary point inside an edge. -/
theorem path_boundary :
    IsBoundaryLink (ofEdges ([(0, 1), (1, 2), (2, 3)] : List (Fin 4 × _))) :=
  boundary_of_check _ (by decide +kernel)

/-- The letter `Y`: a boundary point at a vertex. -/
theorem claw_boundary :
    IsBoundaryLink (ofEdges ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × _))) :=
  boundary_of_check _ (by decide +kernel)

/-- A subdivided letter `Y`. -/
theorem claw_subdivided_boundary :
    IsBoundaryLink (ofEdges ([(0, 1), (1, 4), (0, 2), (0, 3)] : List (Fin 5 × _))) :=
  boundary_of_check _ (by decide +kernel)

/-- One point is no link of a boundary point. -/
theorem point_not_boundary : ¬ IsBoundaryLink (ofEdges ([] : List (Fin 1 × _))) := by
  rintro ⟨-, h, -⟩
  rw [Nat.card_eq_fintype_card] at h
  exact absurd h (by decide)

/-- A circle is no link of a boundary point. -/
theorem triangle_not_boundary :
    ¬ IsBoundaryLink (ofEdges ([(0, 1), (1, 2), (2, 0)] : List (Fin 3 × _))) := by
  rintro ⟨h, -⟩
  have h' := h.card_edgeFinset
  revert h'
  decide +kernel

/-- A star with four rays is no link of a boundary point. -/
theorem star_not_boundary :
    ¬ IsBoundaryLink (ofEdges ([(0, 1), (0, 2), (0, 3), (0, 4)] : List (Fin 5 × _))) := by
  rintro ⟨-, -, h, -⟩
  have := h 0
  rw [ncard_neighborSet] at this
  revert this
  decide +kernel

/-- The letter `H` is no link of a boundary point. -/
theorem letter_h_not_boundary :
    ¬ IsBoundaryLink (ofEdges ([(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)] : List (Fin 6 × _))) := by
  rintro ⟨-, -, -, h⟩
  rw [← coe_branchFinset, Set.ncard_coe_finset] at h
  revert h
  decide +kernel

/-- Two separate segments are no link of a boundary point. -/
theorem two_segments_not_boundary :
    ¬ IsBoundaryLink (ofEdges ([(0, 1), (2, 3)] : List (Fin 4 × _))) := by
  rintro ⟨h, -⟩
  have h' := h.card_edgeFinset
  revert h'
  decide +kernel

/-- An infinite half-line is no link of a boundary point: links are finite graphs. -/
theorem half_line_not_boundary :
    ¬ IsBoundaryLink (SimpleGraph.fromRel fun x y : ℕ => x + 1 = y) := by
  rintro ⟨-, h, -⟩
  rw [Nat.card_eq_zero_of_infinite] at h
  exact absurd h (by decide)

/-- No finite graph is the link both of an interior point and of a boundary point. -/
theorem not_interior_and_boundary {V : Type} [Finite V] (G : SimpleGraph V)
    (hi : IsInteriorLink G) : ¬ IsBoundaryLink G := by
  rintro ⟨ht, -⟩
  obtain ⟨hc, hd, hb, -⟩ := hi
  obtain ⟨a⟩ := hc.nonempty
  have h2 : (G.neighborSet a).ncard ≠ 0 := by rcases hd a with h | h <;> omega
  obtain ⟨b, hab⟩ := Set.nonempty_of_ncard_ne_zero h2
  exact hb s(a, b) hab (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 ht.isAcyclic hab)

/-- In a triangulation by triangles with distinct corners every vertex has two or more neighbours,
so the link of a vertex is never a single point. -/
theorem two_le_card_neighbours {α : Type} [DecidableEq α] [Finite α] {T : ℕ}
    (vertex : Fin T → Fin 3 → α) (h : ∀ t, Function.Injective (vertex t)) (t : Fin T)
    (k : Fin 3) : 2 ≤ Nat.card (Triangulation.neighbours vertex (vertex t k)) := by
  rw [Nat.card_coe_set_eq]
  have h1 : vertex t (k + 1) ∈ Triangulation.neighbours vertex (vertex t k) := ⟨(t, k), rfl⟩
  have h2 : vertex t (k + 2) ∈ Triangulation.neighbours vertex (vertex t k) := by
    refine ⟨(t, k + 2), ?_⟩
    show s(vertex t (k + 2), vertex t (k + 2 + 1)) = _
    rw [show k + 2 + 1 = k from (by decide : ∀ j : Fin 3, j + 2 + 1 = j) k, Sym2.eq_swap]
  have hne : vertex t (k + 1) ≠ vertex t (k + 2) := fun e =>
    absurd (h t e) ((by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) k)
  rw [← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (Set.insert_subset h1 (Set.singleton_subset_iff.2 h2))

/-- Three pages along the edge from `0` to `1`. -/
def threePageVertex : Fin 3 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![1, 0, 4]]

/-- At an end of the common edge of three pages, where a binding runs into the boundary, the link is
that of a boundary point with one branch point, and it is not that of an interior point. -/
theorem pages_binding_end :
    IsBoundaryLink (Triangulation.linkGraph threePageVertex (0 : Fin 5)) ∧
      (branchPoints (Triangulation.linkGraph threePageVertex (0 : Fin 5))).ncard = 1 ∧
      ¬ IsInteriorLink (Triangulation.linkGraph threePageVertex (0 : Fin 5)) := by
  have h : IsBoundaryLink (Triangulation.linkGraph threePageVertex (0 : Fin 5)) := by
    obtain ⟨a, h1, h2, h3, h4, h5⟩ : ∃ a,
        reach (Triangulation.linkGraph threePageVertex (0 : Fin 5)).Adj 3 a = Finset.univ ∧
        (Finset.univ.filter fun p : Triangulation.neighbours threePageVertex (0 : Fin 5) ×
            Triangulation.neighbours threePageVertex (0 : Fin 5) =>
          (Triangulation.linkGraph threePageVertex (0 : Fin 5)).Adj p.1 p.2).card + 2 =
            2 * Fintype.card (Triangulation.neighbours threePageVertex (0 : Fin 5)) ∧
        2 ≤ Fintype.card (Triangulation.neighbours threePageVertex (0 : Fin 5)) ∧
        (∀ w, (Finset.univ.filter fun x =>
          (Triangulation.linkGraph threePageVertex (0 : Fin 5)).Adj w x).card ≤ 3) ∧
        (branchFinset (Triangulation.linkGraph threePageVertex (0 : Fin 5))).card ≤ 1 := by
      decide +kernel
    exact isBoundaryLink_of_check _ 3 a h1 h2 h3 h4 h5
  refine ⟨h, ?_, fun hi => not_interior_and_boundary _ hi h⟩
  rw [← coe_branchFinset, Set.ncard_coe_finset]
  decide +kernel

/-- At an outer corner of a page, inside an edge of the boundary, the link is that of a boundary
point without branch points. -/
theorem pages_outer_corner :
    IsBoundaryLink (Triangulation.linkGraph threePageVertex (2 : Fin 5)) ∧
      branchPoints (Triangulation.linkGraph threePageVertex (2 : Fin 5)) = ∅ := by
  constructor
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ : ∃ a,
        reach (Triangulation.linkGraph threePageVertex (2 : Fin 5)).Adj 3 a = Finset.univ ∧
        (Finset.univ.filter fun p : Triangulation.neighbours threePageVertex (2 : Fin 5) ×
            Triangulation.neighbours threePageVertex (2 : Fin 5) =>
          (Triangulation.linkGraph threePageVertex (2 : Fin 5)).Adj p.1 p.2).card + 2 =
            2 * Fintype.card (Triangulation.neighbours threePageVertex (2 : Fin 5)) ∧
        2 ≤ Fintype.card (Triangulation.neighbours threePageVertex (2 : Fin 5)) ∧
        (∀ w, (Finset.univ.filter fun x =>
          (Triangulation.linkGraph threePageVertex (2 : Fin 5)).Adj w x).card ≤ 3) ∧
        (branchFinset (Triangulation.linkGraph threePageVertex (2 : Fin 5))).card ≤ 1 := by
      decide +kernel
    exact isBoundaryLink_of_check _ 3 a h1 h2 h3 h4 h5
  · rw [← coe_branchFinset, Finset.coe_eq_empty]
    decide +kernel

/-- In a foam the links of boundary points are those of the vertices at which boundary sides
end. -/
theorem foam_boundary_link_iff {α : Type} [DecidableEq α] (F : Foam α) {v : α}
    (hv : v ∈ Triangulation.points F.vertex) :
    IsBoundaryLink (Triangulation.linkGraph F.vertex v) ↔
      ∃ s, Triangulation.IsBoundary F.vertex s ∧ v ∈ Triangulation.edge F.vertex s :=
  F.isBoundaryLink_iff hv

/-- In a foam with boundary two webs the link of a boundary point occurs only in the two planes of
the webs. -/
theorem foamBetween_boundary_link {bottom top : PlaneWeb} (W : FoamBetween bottom top)
    {v : (ℝ × ℝ) × ℝ} (hv : v ∈ Triangulation.points W.toFoam.vertex)
    (h : IsBoundaryLink (Triangulation.linkGraph W.toFoam.vertex v)) : v.2 = 0 ∨ v.2 = 1 := by
  obtain ⟨s, hs, hmem⟩ := (W.toFoam.isBoundaryLink_iff hv).1 h
  rcases Sym2.mem_iff.1 hmem with rfl | rfl
  · exact (W.boundary_mem_planes s hs).elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  · exact (W.boundary_mem_planes s hs).elim (fun h => Or.inl h.2) fun h => Or.inr h.2

end GlFoam.LinkModelTest
