/-
Sums of the local clockwise signs of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.ClockwiseSign
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Lemmas.Surface.HalfEdge
import Canon.Lemmas.Surface.IdealVertex
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums of local clockwise signs

The local clockwise sign of two half-edges at a vertex of an ideal triangulation is
antisymmetric in the two half-edges, and it vanishes at every vertex but their common one.  Its
sum over the vertices and over the half-edges of two edges is a signed count of pairs of
corners: a pair of half-edges at a common vertex, the first clockwise to the second, is a pair of
corners `c`, `c'` with `c'` reached from `c` by going counterclockwise, the first half-edge being
the starting half of the side that starts at `c` and the second the ending half of the side that
ends at `c'`.  So the sum is the entry of the orientation matrix of the triangulation at the two
edges.

## Main results

* `Surface.IdealTriangulation.finite_vertex`, `Surface.IdealTriangulation.finite_halfEdge`: an
  ideal triangulation has finitely many vertices and half-edges.
* `Surface.IdealTriangulation.clockwiseSign_antisymm`: the local sign is antisymmetric.
* `Surface.IdealTriangulation.finsum_halfEdge_eq_sum`: a sum over the vertices and the
  half-edges of two edges, as a sum with indicators over finite types.
* `Surface.IdealTriangulation.finsum_clockwiseSign_eq_orientationMatrix`: the sum of the local
  signs over the vertices and the half-edges of two edges is the entry of the orientation matrix.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- An ideal triangulation has finitely many ideal vertices. -/
theorem finite_vertex : Finite T.Vertex :=
  haveI := T.finite_faces
  inferInstanceAs (Finite (Quot (CornerGlued T.side)))

/-- An ideal triangulation has finitely many half-edges. -/
theorem finite_halfEdge : Finite T.HalfEdge :=
  haveI := T.finite_faces
  inferInstanceAs (Finite (Quot (SideHalfGlued T.side)))

/-- A half-edge that is clockwise to another one is incident to the same vertex. -/
theorem IsClockwiseTo.vertex_eq {a b : T.HalfEdge} (h : T.IsClockwiseTo a b) :
    a.vertex = b.vertex := by
  obtain ⟨c, c', hcc, rfl, rfl⟩ := h
  rw [vertex_halfEdge_false, vertex_halfEdge_true, fin_three_add_two_add_one']
  exact T.vertex_eq_of_reflTransGen hcc

/-- The local clockwise sign is antisymmetric: exchanging the two half-edges exchanges clockwise
and counterclockwise. -/
theorem clockwiseSign_antisymm (p : T.Vertex) (a b : T.HalfEdge) :
    T.clockwiseSign p b a = -T.clockwiseSign p a b := by
  rw [clockwiseSign, clockwiseSign]
  by_cases h : a.vertex = p ∧ b.vertex = p
  · rw [if_pos h, if_pos h.symm]
    ring
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    rfl

/-- The local clockwise sign of a half-edge and itself is zero. -/
theorem clockwiseSign_same (p : T.Vertex) (a : T.HalfEdge) : T.clockwiseSign p a a = 0 := by
  have h := T.clockwiseSign_antisymm p a a
  omega

open Classical in
/-- The sum over the vertices of the local signs of two half-edges: `1` when the first is
clockwise to the second, minus `1` when the second is clockwise to the first. -/
theorem sum_clockwiseSign [Fintype T.Vertex] (a b : T.HalfEdge) :
    ∑ p : T.Vertex, T.clockwiseSign p a b =
      (if T.IsClockwiseTo a b then 1 else 0) - (if T.IsClockwiseTo b a then 1 else 0) := by
  simp only [clockwiseSign]
  by_cases hv : a.vertex = b.vertex
  · rw [Finset.sum_eq_single a.vertex (fun p _ hpne => if_neg fun h => hpne h.1.symm)
      (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, hv.symm⟩]
  · rw [Finset.sum_eq_zero fun p _ => if_neg fun h => hv (h.1.trans h.2.symm),
      if_neg fun h => hv h.vertex_eq, if_neg fun h => hv h.vertex_eq.symm]
    rfl

/-- A sum over the vertices, the half-edges of an edge `a` and the half-edges of an edge `b`,
written as a sum over finite types with an indicator. -/
theorem finsum_halfEdge_eq_sum [Fintype T.Vertex] [Fintype T.HalfEdge] [DecidableEq E]
    (g : T.Vertex → T.HalfEdge → T.HalfEdge → ℤ) (a b : E) :
    ∑ᶠ (p : T.Vertex) (a' : T.HalfEdge) (b' : T.HalfEdge) (_ : a'.edge = a) (_ : b'.edge = b),
        g p a' b' =
      ∑ p : T.Vertex, ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge,
        if a'.edge = a ∧ b'.edge = b then g p a' b' else 0 := by
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [finsum_eq_if]
  by_cases ha : a'.edge = a
  · rw [if_pos ha, finsum_eq_if]
    by_cases hb : b'.edge = b
    · rw [if_pos hb, if_pos ⟨ha, hb⟩]
    · rw [if_neg hb, if_neg fun h => hb h.2]
  · rw [if_neg ha, if_neg fun h => ha h.1]

open Classical in
/-- Pairs of half-edges, the first clockwise to the second, are pairs of corners, the second
reached from the first by going counterclockwise through zero or more corners: the first
half-edge is the starting half of the side that starts at the first corner and the second the
ending half of the side that ends at the second corner. -/
theorem sum_isClockwiseTo [Fintype F] [Fintype T.HalfEdge] (g : T.HalfEdge → T.HalfEdge → ℤ) :
    ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge, (if T.IsClockwiseTo a' b' then g a' b' else 0) =
      ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
        if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
          g (T.halfEdge c.1 c.2 false) (T.halfEdge c'.1 (c'.2 + 2) true) else 0 := by
  let φ : (F × Fin 3) × (F × Fin 3) → T.HalfEdge × T.HalfEdge := fun y =>
    (T.halfEdge y.1.1 y.1.2 false, T.halfEdge y.2.1 (y.2.2 + 2) true)
  have hφ : Function.Injective φ := fun y z h =>
    Prod.ext (T.eq_of_halfEdge_false_eq (Prod.mk.inj h).1)
      (T.eq_of_halfEdge_true_eq (Prod.mk.inj h).2)
  have himg : (Finset.univ.filter fun x : T.HalfEdge × T.HalfEdge =>
      T.IsClockwiseTo x.1 x.2) =
      (Finset.univ.filter fun y : (F × Fin 3) × (F × Fin 3) =>
        Relation.ReflTransGen (fun p q => CornerGlued T.side q p) y.1 y.2).image φ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c, c', h, h1, h2⟩
      exact ⟨(c, c'), h, Prod.ext h1 h2⟩
    · rintro ⟨y, h, rfl⟩
      exact ⟨y.1, y.2, h, rfl, rfl⟩
  calc ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge, (if T.IsClockwiseTo a' b' then g a' b' else 0)
      = ∑ x : T.HalfEdge × T.HalfEdge, if T.IsClockwiseTo x.1 x.2 then g x.1 x.2 else 0 :=
        (Fintype.sum_prod_type' fun a' b' : T.HalfEdge =>
          if T.IsClockwiseTo a' b' then g a' b' else 0).symm
    _ = ∑ x ∈ Finset.univ.filter fun x : T.HalfEdge × T.HalfEdge =>
          T.IsClockwiseTo x.1 x.2, g x.1 x.2 := (Finset.sum_filter _ _).symm
    _ = ∑ y ∈ Finset.univ.filter fun y : (F × Fin 3) × (F × Fin 3) =>
          Relation.ReflTransGen (fun p q => CornerGlued T.side q p) y.1 y.2,
          g (φ y).1 (φ y).2 := by
        rw [himg, Finset.sum_image fun y _ z _ h => hφ h]
    _ = ∑ y : (F × Fin 3) × (F × Fin 3),
          if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) y.1 y.2 then
            g (φ y).1 (φ y).2 else 0 := Finset.sum_filter _ _
    _ = _ := Fintype.sum_prod_type' fun c c' : F × Fin 3 =>
          if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
            g (T.halfEdge c.1 c.2 false) (T.halfEdge c'.1 (c'.2 + 2) true) else 0

/-- The sum of the local clockwise signs over the vertices, the half-edges of an edge `a` and
the half-edges of an edge `b`, with indicators over finite types, is the entry of the
orientation matrix at `a`, `b`. -/
theorem sum_clockwiseSign_eq_orientationMatrix [Fintype F] [Fintype T.Vertex]
    [Fintype T.HalfEdge] [DecidableEq E] (a b : E) :
    (∑ p : T.Vertex, ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge,
        if a'.edge = a ∧ b'.edge = b then T.clockwiseSign p a' b' else 0) =
      T.orientationMatrix a b := by
  classical
  have h1 : ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge, (if T.IsClockwiseTo a' b' then
        (if a'.edge = a ∧ b'.edge = b then (1 : ℤ) else 0) else 0) =
      ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
        if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
          (if T.side c.1 c.2 = a ∧ T.side c'.1 (c'.2 + 2) = b then (1 : ℤ) else 0) else 0 :=
    T.sum_isClockwiseTo fun a' b' => if a'.edge = a ∧ b'.edge = b then 1 else 0
  have h2 : ∑ b' : T.HalfEdge, ∑ a' : T.HalfEdge, (if T.IsClockwiseTo b' a' then
        (if a'.edge = a ∧ b'.edge = b then (1 : ℤ) else 0) else 0) =
      ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
        if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
          (if T.side c'.1 (c'.2 + 2) = a ∧ T.side c.1 c.2 = b then (1 : ℤ) else 0) else 0 :=
    T.sum_isClockwiseTo fun b' a' => if a'.edge = a ∧ b'.edge = b then 1 else 0
  have hL : T.orientationMatrix a b = ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
      ((if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
          (if T.side c.1 c.2 = a ∧ T.side c'.1 (c'.2 + 2) = b then 1 else 0) else 0) -
        (if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
          (if T.side c'.1 (c'.2 + 2) = a ∧ T.side c.1 c.2 = b then 1 else 0) else 0)) := by
    rw [IdealTriangulation.orientationMatrix, Surface.orientationMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    by_cases h : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c'
    · simp only [if_pos h, and_comm]
      congr
    · simp only [if_neg h, sub_zero]
  rw [hL]
  simp only [Finset.sum_sub_distrib]
  rw [← h1, ← h2, Finset.sum_comm (γ := T.Vertex)]
  rw [Finset.sum_comm (f := fun b' a' : T.HalfEdge =>
    if T.IsClockwiseTo b' a' then (if a'.edge = a ∧ b'.edge = b then (1 : ℤ) else 0) else 0)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases h : a'.edge = a ∧ b'.edge = b
  · simp only [if_pos h]
    rw [T.sum_clockwiseSign]
  · simp only [if_neg h, Finset.sum_const_zero]
    split_ifs <;> rfl

/-- The sum of the local clockwise signs over the vertices, the half-edges of an edge `a` and
the half-edges of an edge `b` is the entry of the orientation matrix at `a`, `b`: Lê's vertex
matrix is Muller's orientation matrix. -/
theorem finsum_clockwiseSign_eq_orientationMatrix [Fintype F] (a b : E) :
    ∑ᶠ (p : T.Vertex) (a' : T.HalfEdge) (b' : T.HalfEdge) (_ : a'.edge = a) (_ : b'.edge = b),
        T.clockwiseSign p a' b' = T.orientationMatrix a b := by
  classical
  have := T.finite_vertex
  have := T.finite_halfEdge
  have := Fintype.ofFinite T.Vertex
  have := Fintype.ofFinite T.HalfEdge
  rw [T.finsum_halfEdge_eq_sum, T.sum_clockwiseSign_eq_orientationMatrix]

end Surface.IdealTriangulation
