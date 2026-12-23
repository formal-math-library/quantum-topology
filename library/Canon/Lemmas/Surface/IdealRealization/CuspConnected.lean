/-
The neighbourhoods of a cusp of a space glued from ideal triangles are connected, when the
triangles at that cusp form a chain.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Logic.Relation

/-!
# Connected neighbourhoods of the cusps of a glued space of ideal triangles

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles and let `vert` name
their missing vertices compatibly with the gluing
(`Surface.IdealRealization.IsVertexLabelling`).  The points of height more than `1 - ε` at a
cusp `v` are the union of the corners of the triangles at the vertices named `v`.  Each corner is
convex, and two corners meet when their triangles are glued along a side that ends at the
vertex.  So when any two corners at `v` are joined by a chain of such gluings, the points of
height more than `1 - ε` form a connected set: the neighbourhoods of the cusp `v` have a basis
of connected sets, the cusp is one end of the glued space.

## Main definitions and statements

* `Surface.IdealRealization.FanAdj side p q`: the corners `p` and `q` of two triangles lie on
  the two sides of a glued side that ends at their vertices.
* `Surface.IdealRealization.IsVertexLabelling.isPreconnected_cuspHeight_gt`: the points of
  height more than `1 - ε` at a cusp form a connected set.
* `Surface.IdealRealization.IsVertexLabelling.exists_isPreconnected_mem_cusp`: the
  neighbourhoods of a cusp have a basis of connected sets.
-/

open Filter Topology

namespace Surface

namespace IdealRealization

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- The corner of the triangle `p.1` at its vertex `p.2` and the corner of the triangle `q.1`
at its vertex `q.2` are *adjacent*: the side of the first triangle that arrives at the vertex is
glued to the side of the second that leaves the vertex, or the other way round. -/
def FanAdj (side : F → Fin 3 → E) (p q : F × Fin 3) : Prop :=
  (side p.1 (p.2 + 2) = side q.1 q.2 ∧ (p.1, p.2 + 2) ≠ (q.1, q.2)) ∨
    (side p.1 p.2 = side q.1 (q.2 + 2) ∧ (p.1, p.2) ≠ (q.1, q.2 + 2))

/-- Adjacency of corners is symmetric. -/
theorem FanAdj.symm {p q : F × Fin 3} (h : FanAdj side p q) : FanAdj side q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1.symm, fun e => h2 e.symm⟩
  · exact Or.inl ⟨h1.symm, fun e => h2 e.symm⟩

/-- The point of the side `k` of the ideal triangle with the barycentric coordinate `t` at the
vertex `k` and `1 - t` at the vertex `k + 1`. -/
noncomputable def edgePoint (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : idealTriangle :=
  ⟨fun j => if j = k then t else if j = k + 1 then 1 - t else 0, by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith
    · fin_cases k <;> simp
    · split_ifs <;> linarith⟩

/-- The point `edgePoint k t` of the side `k` has the barycentric coordinate `t` at the vertex `k`.
-/
theorem edgePoint_apply_self (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (edgePoint k t h0 h1 : Fin 3 → ℝ) k = t :=
  if_pos rfl

/-- The point `edgePoint k t` of the side `k` has the barycentric coordinate `1 - t` at the vertex
`k + 1`. -/
theorem edgePoint_apply_add_one (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (edgePoint k t h0 h1 : Fin 3 → ℝ) (k + 1) = 1 - t := by
  have hne : k + 1 ≠ k := by fin_cases k <;> decide
  simp [edgePoint, hne]

/-- The point `edgePoint k t` of the side `k` has the barycentric coordinate `0` at the vertex `k +
2`. -/
theorem edgePoint_apply_add_two (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (edgePoint k t h0 h1 : Fin 3 → ℝ) (k + 2) = 0 := by
  have hne : k + 2 ≠ k := by fin_cases k <;> decide
  have hne' : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  simp [edgePoint, hne, hne']

/-- Two sides with the same label are glued: the point of the side `k` of the triangle `f` at
the distance `t` from its second end is the point of the side `l` of the triangle `g` at the
distance `t` from its first end. -/
theorem mk_edgePoint_eq {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : side f k = side g l) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    IdealRealization.mk side f (edgePoint k t h0 h1) =
      IdealRealization.mk side g (edgePoint l (1 - t) (by linarith) (by linarith)) := by
  refine mk_eq_mk_of_glued ⟨k, l, hne, hs, ?_, ?_, ?_, ?_⟩
  · exact edgePoint_apply_add_two k t h0 h1
  · exact edgePoint_apply_add_two l (1 - t) (by linarith) (by linarith)
  · show (edgePoint l (1 - t) (by linarith) (by linarith) : Fin 3 → ℝ) l =
      (edgePoint k t h0 h1 : Fin 3 → ℝ) (k + 1)
    rw [edgePoint_apply_self, edgePoint_apply_add_one]
  · show (edgePoint l (1 - t) (by linarith) (by linarith) : Fin 3 → ℝ) (l + 1) =
      (edgePoint k t h0 h1 : Fin 3 → ℝ) k
    rw [edgePoint_apply_self, edgePoint_apply_add_one]
    ring

/-- The corner of the ideal triangle at its vertex `k`: the points whose barycentric coordinate
at `k` is more than `1 - ε`.  It is a connected set. -/
theorem isPreconnected_corner (k : Fin 3) (ε : ℝ) :
    IsPreconnected {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) k} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) k}) =
      stdSimplex ℝ (Fin 3) ∩ (⋂ i : Fin 3, {x : Fin 3 → ℝ | x i < 1}) ∩
        {x : Fin 3 → ℝ | 1 - ε < x k} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.2.1, fun i => idealTriangle_lt_one y.2 i⟩, hy⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x, h1, fun i => (h2 i).ne⟩, h3, rfl⟩
  rw [e]
  refine Convex.isPreconnected ?_
  exact ((convex_stdSimplex ℝ (Fin 3)).inter (convex_iInter fun i =>
    convex_halfSpace_lt (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear 1)).inter
      (convex_halfSpace_gt (LinearMap.proj k : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear (1 - ε))

namespace IsVertexLabelling

/-- Adjacent corners have the same cusp at their vertices. -/
theorem vert_eq_of_fanAdj (h : IsVertexLabelling side vert) {p q : F × Fin 3}
    (hpq : FanAdj side p q) : vert p.1 p.2 = vert q.1 q.2 := by
  rcases hpq with ⟨hs, hne⟩ | ⟨hs, hne⟩
  · have e := (h.eq_of_side_eq p.1 q.1 (p.2 + 2) q.2 hne hs).2
    have hk : p.2 + 2 + 1 = p.2 := by
      generalize p.2 = k
      fin_cases k <;> rfl
    rwa [hk] at e
  · have e := (h.eq_of_side_eq p.1 q.1 p.2 (q.2 + 2) hne hs).1
    have hk : q.2 + 2 + 1 = q.2 := by
      generalize q.2 = k
      fin_cases k <;> rfl
    rwa [hk] at e

/-- The corners of two adjacent triangles at a common vertex meet in the glued space: the points
of their common side near the vertex lie in both. -/
theorem nonempty_inter_of_fanAdj {p q : F × Fin 3} (hpq : FanAdj side p q) {ε : ℝ}
    (hε : 0 < ε) :
    ((IdealRealization.mk side p.1 '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) p.2}) ∩
      (IdealRealization.mk side q.1 '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) q.2})).Nonempty
      := by
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 - ε < t :=
    ⟨max (1 - ε / 2) (1 / 2), by positivity, max_lt (by linarith) (by norm_num),
      lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
  rcases hpq with ⟨hs, hne⟩ | ⟨hs, hne⟩
  · -- the side `p.2 + 2` of the first triangle is glued to the side `q.2` of the second
    have hk : p.2 + 2 + 1 = p.2 := by
      generalize p.2 = k
      fin_cases k <;> rfl
    have e := mk_edgePoint_eq hne hs (1 - t) (by linarith) (by linarith)
    refine ⟨_, ⟨edgePoint (p.2 + 2) (1 - t) (by linarith) (by linarith), ?_, rfl⟩,
      ⟨edgePoint q.2 (1 - (1 - t)) (by linarith) (by linarith), ?_, e.symm⟩⟩
    · have := edgePoint_apply_add_one (p.2 + 2) (1 - t) (by linarith) (by linarith)
      rw [hk] at this
      simp only [Set.mem_ofPred_eq, this]
      linarith
    · simp only [Set.mem_ofPred_eq, edgePoint_apply_self]
      linarith
  · -- the side `p.2` of the first triangle is glued to the side `q.2 + 2` of the second
    have hk : q.2 + 2 + 1 = q.2 := by
      generalize q.2 = k
      fin_cases k <;> rfl
    have e := mk_edgePoint_eq hne hs t ht0 ht1
    refine ⟨_, ⟨edgePoint p.2 t ht0 ht1, ?_, rfl⟩,
      ⟨edgePoint (q.2 + 2) (1 - t) (by linarith) (by linarith), ?_, e.symm⟩⟩
    · simp only [Set.mem_ofPred_eq, edgePoint_apply_self]
      exact htε
    · have := edgePoint_apply_add_one (q.2 + 2) (1 - t) (by linarith) (by linarith)
      rw [hk] at this
      simp only [Set.mem_ofPred_eq, this]
      linarith

/-- The points of height more than `1 - ε` at the cusp `v` are the points of the corners of the
triangles at the vertices named `v`, for `ε ≤ 1`. -/
theorem setOf_cuspHeight_gt (h : IsVertexLabelling side vert) (v : C) {ε : ℝ} (hε : ε ≤ 1) :
    {z | 1 - ε < h.cuspHeight v z} =
      ⋃ p ∈ {p : F × Fin 3 | vert p.1 p.2 = v},
        IdealRealization.mk side p.1 '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) p.2} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · intro hz
    obtain ⟨f, x, rfl⟩ := exists_rep z
    by_cases hv : ∃ k, vert f k = v
    · obtain ⟨k, hk⟩ := hv
      rw [h.cuspHeight_mk_of_eq hk] at hz
      exact ⟨(f, k), hk, x, hz, rfl⟩
    · push Not at hv
      rw [h.cuspHeight_mk_of_ne hv] at hz
      linarith
  · rintro ⟨p, hp, x, hx, rfl⟩
    rw [h.cuspHeight_mk_of_eq hp]
    exact hx

/-- **The neighbourhoods of a cusp are connected.**  If any two corners of triangles at the
vertices named `v` are joined by a chain of adjacent corners, then the points of height more
than `1 - ε` at the cusp `v` form a connected set, for `0 < ε ≤ 1`. -/
theorem isPreconnected_cuspHeight_gt (h : IsVertexLabelling side vert) (v : C)
    (hfan : ∀ p q : F × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side) p q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsPreconnected {z | 1 - ε < h.cuspHeight v z} := by
  rw [h.setOf_cuspHeight_gt v hε1]
  refine IsPreconnected.biUnion_of_reflTransGen
    (fun p _ => (isPreconnected_corner p.2 ε).image _ (continuous_mk side p.1).continuousOn)
    fun p hp q hq => ?_
  have key : ∀ b, Relation.ReflTransGen (FanAdj side) p b →
      vert b.1 b.2 = v ∧ Relation.ReflTransGen (fun i j : F × Fin 3 =>
        ((IdealRealization.mk side i.1 '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) i.2}) ∩
          (IdealRealization.mk side j.1 ''
            {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) j.2})).Nonempty ∧
          i ∈ {p : F × Fin 3 | vert p.1 p.2 = v}) p b := by
    intro b hb
    induction hb with
    | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      exact ⟨(h.vert_eq_of_fanAdj hbc).symm.trans ih.1,
        ih.2.tail ⟨nonempty_inter_of_fanAdj hbc hε, ih.1⟩⟩
  exact (key q (hfan p q hp hq)).2

/-- **A cusp is one end.**  If any two corners of triangles at the vertices named `v` are joined
by a chain of adjacent corners, then every neighbourhood of the cusp `v` contains a connected
one. -/
theorem exists_isPreconnected_mem_cusp (h : IsVertexLabelling side vert) (v : C)
    (hfan : ∀ p q : F × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side) p q) :
    ∀ A ∈ h.cusp v, ∃ B ∈ h.cusp v, B ⊆ A ∧ IsPreconnected B := by
  intro A hA
  obtain ⟨t, ht, htA⟩ := hA
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨{z | 1 - min ε 1 < h.cuspHeight v z},
    preimage_mem_comap (Ioi_mem_nhds (by linarith)), fun z hz => htA (hball ?_),
    h.isPreconnected_cuspHeight_gt v hfan hδ (min_le_right _ _)⟩
  have h1 := h.cuspHeight_le_one v z
  have h2 := min_le_left ε 1
  simp only [Set.mem_ofPred_eq] at hz
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

end IsVertexLabelling

end IdealRealization

end Surface
