/-
The blocks of the twisted boundary matrices of a triangulation at the faces of a simplex, in
every degree.
-/
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.HollowTriangleShear

/-!
# The twisted boundary of a simplex, face by face

For a simplex `q` with vertices `v₀ < v₁ < ⋯ < v_{n+1}` of a triangulation, the twisted boundary
matrix has one block for each face of `q`.  The face opposite `v₀` has the least vertex `v₁`; its
block is the image of the loop class of the edge from `v₀` to `v₁`, with the sign `+1`.  The face
opposite `v_m`, `m ≥ 1`, keeps the least vertex `v₀`; its block is the sign `(-1) ^ m` times the
identity.  For a triangle with the vertices `a < b < c` this is the boundary
`ρ(g) [b, c] - [a, c] + [a, b]`, for the loop class `g` of the edge from `a` to `b`.

On the boundary of a triangle, for the representation in which the generator acts by an
invertible matrix `U`, the block of the one edge outside the spanning tree is `U` itself.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The face of a simplex opposite a vertex other than the least one keeps the least vertex. -/
theorem Simplex.vertex_zero_face_succ {n : ℕ} (q : T.Simplex (n + 1)) (m : Fin (n + 1)) :
    (q.face m.succ).vertex 0 = q.vertex 0 := by
  apply le_antisymm
  · refine (q.face m.succ).vertex_zero_le ?_
    change q.vertex 0 ∈ q.1.erase (q.vertex m.succ)
    exact Finset.mem_erase.2 ⟨fun h => absurd (q.vertex.injective h) (Fin.succ_ne_zero m).symm,
      q.vertex_mem 0⟩
  · have h : (q.face m.succ).vertex 0 ∈ q.1.erase (q.vertex m.succ) := (q.face m.succ).vertex_mem 0
    exact q.vertex_zero_le (Finset.mem_of_mem_erase h)

/-- The least vertex of the face of a simplex opposite its least vertex is its second vertex. -/
theorem Simplex.vertex_zero_face_zero {n : ℕ} (q : T.Simplex (n + 1)) :
    (q.face 0).vertex 0 = q.vertex 1 := by
  apply le_antisymm
  · refine (q.face 0).vertex_zero_le ?_
    change q.vertex 1 ∈ q.1.erase (q.vertex 0)
    exact Finset.mem_erase.2 ⟨fun h => absurd (q.vertex.injective h) (by simp),
      q.vertex_mem 1⟩
  · have h : (q.face 0).vertex 0 ∈ q.1.erase (q.vertex 0) := (q.face 0).vertex_mem 0
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
    have hr : (q.face 0).vertex 0 ∈ Set.range (q.1.orderEmbOfFin q.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨i, hi⟩ := hr
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne hi.symm
    rw [← hi]
    refine (q.1.orderEmbOfFin q.2.2).monotone ?_
    rw [Fin.le_def]
    have h0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 => hi0 (Fin.ext h0)
    have h1 : ((1 : Fin (n + 1 + 1)) : ℕ) = 1 := rfl
    omega

variable {x₀ : X} {F : Type*} [Field F] {k : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The block of the twisted boundary matrix at the face of a simplex opposite its least vertex:
the image under the representation of the loop class of the edge from the least vertex to the
second vertex, with the sign `+1`. -/
theorem twistedBoundary_face_zero {n : ℕ} (q : T.Simplex (n + 1)) (i j : Fin k) :
    T.twistedBoundary ρ γ n (q.face 0, i) (q, j) =
      (ρ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) F) i j := by
  rw [T.twistedBoundary_apply_of_erase_eq ρ γ n (q.face 0, i) (q, j) (q.vertex_mem 0) rfl]
  change (-1 : F) ^ (q.1.filter (· < q.vertex 0)).card *
    (ρ (T.edgeLoop γ (q.vertex 0) ((q.face 0).vertex 0)) : Matrix (Fin k) (Fin k) F) i j = _
  rw [q.card_filter_lt_vertex 0, q.vertex_zero_face_zero]
  simp

/-- The block of the twisted boundary matrix at the face of a simplex opposite its vertex number
`m + 1`, which is not the least one: the sign `(-1) ^ (m + 1)` times the identity, whatever the
representation. -/
theorem twistedBoundary_face_succ {n : ℕ} (q : T.Simplex (n + 1)) (m : Fin (n + 1))
    (i j : Fin k) :
    T.twistedBoundary ρ γ n (q.face m.succ, i) (q, j) =
      if i = j then (-1 : F) ^ ((m : ℕ) + 1) else 0 := by
  rw [T.twistedBoundary_apply_of_erase_eq ρ γ n (q.face m.succ, i) (q, j)
    (q.vertex_mem m.succ) rfl]
  change (-1 : F) ^ (q.1.filter (· < q.vertex m.succ)).card *
    (ρ (T.edgeLoop γ (q.vertex 0) ((q.face m.succ).vertex 0)) : Matrix (Fin k) (Fin k) F) i j = _
  rw [q.card_filter_lt_vertex m.succ, q.vertex_zero_face_succ, T.edgeLoop_self, map_one,
    Units.val_one, Matrix.one_apply, Fin.val_succ]
  split_ifs <;> simp

/-- The twisted boundary of a triangle with the vertices `a < b < c`: the block at the edge
`{b, c}`, opposite the least vertex, is the image of the loop class of the edge from `a` to `b`;
the block at the edge `{a, c}` is minus the identity and the block at the edge `{a, b}` is the
identity. -/
theorem twistedBoundary_triangle {a b c : Fin T.numVertices} (hab : a < b) (hbc : b < c)
    (p : T.Simplex 1 × Fin k) (q : T.Simplex 2 × Fin k) (hq : q.1.1 = {a, b, c}) :
    (p.1.1 = {b, c} → T.twistedBoundary ρ γ 1 p q =
        (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2) ∧
      (p.1.1 = {a, c} → T.twistedBoundary ρ γ 1 p q = if p.2 = q.2 then -1 else 0) ∧
      (p.1.1 = {a, b} → T.twistedBoundary ρ γ 1 p q = if p.2 = q.2 then 1 else 0) := by
  have hac : a < c := hab.trans hbc
  have hq0 : q.1.vertex 0 = a := by
    have h := q.1.vertex_mem 0
    have ha : q.1.vertex 0 ≤ a := q.1.vertex_zero_le (by rw [hq]; simp)
    rw [hq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact h
    · rw [h] at ha; exact absurd hab (not_lt.2 ha)
    · rw [h] at ha; exact absurd hac (not_lt.2 ha)
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have hv : a ∈ q.1.1 := by rw [hq]; simp
    have he : q.1.1.erase a = p.1.1 := by
      rw [hq, hp, Finset.erase_insert]
      simp [hab.ne, hac.ne]
    have hf : q.1.1.filter (· < a) = ∅ := by
      rw [hq]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (hx | hx | hx) hlt
      · exact absurd hlt (hx ▸ lt_irrefl a)
      · exact absurd (hx ▸ hlt) (not_lt.2 hab.le)
      · exact absurd (hx ▸ hlt) (not_lt.2 hac.le)
    rw [T.twistedBoundary_apply_of_erase_eq ρ γ 1 p q hv he, hq0,
      p.1.vertex_zero_of_eq_pair hbc hp, hf, Finset.card_empty, pow_zero, one_mul]
  · have hv : b ∈ q.1.1 := by rw [hq]; simp
    have he : q.1.1.erase b = p.1.1 := by
      rw [hq, hp]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxb, hx | hx | hx⟩
        · exact Or.inl hx
        · exact absurd hx hxb
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨hx ▸ hab.ne, Or.inl hx⟩
        · exact ⟨hx ▸ hbc.ne', Or.inr (Or.inr hx)⟩
    have hf : q.1.1.filter (· < b) = {a} := by
      rw [hq]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx | hx, hlt⟩
        · exact hx
        · exact absurd hlt (hx ▸ lt_irrefl b)
        · exact absurd (hx ▸ hlt) (not_lt.2 hbc.le)
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [T.twistedBoundary_apply_of_erase_eq ρ γ 1 p q hv he, hq0,
      p.1.vertex_zero_of_eq_pair hac hp, T.edgeLoop_self, map_one, hf, Finset.card_singleton,
      pow_one, Units.val_one, Matrix.one_apply]
    split_ifs <;> simp
  · have hv : c ∈ q.1.1 := by rw [hq]; simp
    have he : q.1.1.erase c = p.1.1 := by
      rw [hq, hp]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxc, hx | hx | hx⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · exact absurd hx hxc
      · rintro (hx | hx)
        · exact ⟨hx ▸ hac.ne, Or.inl hx⟩
        · exact ⟨hx ▸ hbc.ne, Or.inr (Or.inl hx)⟩
    have hf : q.1.1.filter (· < c) = {a, b} := by
      rw [hq]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx | hx, hlt⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · exact absurd hlt (hx ▸ lt_irrefl c)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc⟩
    rw [T.twistedBoundary_apply_of_erase_eq ρ γ 1 p q hv he, hq0,
      p.1.vertex_zero_of_eq_pair hab hp, T.edgeLoop_self, map_one, hf,
      Finset.card_pair hab.ne, Units.val_one, Matrix.one_apply]
    split_ifs <;> simp

section HollowTriangle

open AbstractSimplicialComplex

/-- The block of the twisted boundary matrix of the boundary of a triangle at the edge from `1`
to `2` and its target `2`, for the representation in which the loop of winding number `m` acts
as `U ^ m` and the lifts along the spanning tree at the vertex `0`: the matrix `U` itself, entry
by entry, neither transposed nor inverted. -/
theorem twistedBoundary_hollowTriangle_zpowers {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) (i j : Fin k) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      (U : Matrix (Fin k) (Fin k) F) i j := by
  have h12 : (hollowTriangleEdgeSimplex 0).1 = {1, 2} := by decide
  rw [twistedBoundary_edge_target _ _ _ (by decide : (1 : Fin 3) < 2) _ _ h12 rfl,
    edgeLoop_hollowTriangle,
    hollowTriangleZPowersRep_of_winding_one U _ hollowTriangleWinding_edgeClass_one_two]

/-- The block of the twisted boundary matrix of the boundary of a triangle at the edge from `1`
to `2` and its target `2`, for the shear representation: the shear `!![1, 1; 0, 1]` itself. -/
theorem twistedBoundary_hollowTriangle_shear {F : Type*} [Field F] (i j : Fin 2) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleShearRep F)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) i j :=
  twistedBoundary_hollowTriangle_zpowers (shearUnit F) i j

/-- The block of the twisted boundary matrix of the boundary of a triangle at the edge from `1`
to `2` and its target `2`, for the regular representation of the quotient of order three of the
fundamental group: the matrix of left multiplication by the generator, with the entry `1` at
`(j + 1, j)`. -/
theorem twistedBoundary_hollowTriangle_cyclic {F : Type*} [Field F] (i j : Fin 3) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleCyclicRep F)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      if i = j + 1 then 1 else 0 :=
  (twistedBoundary_hollowTriangle_zpowers (cyclicUnit F) i j).trans (cyclicUnit_apply F i j)

end HollowTriangle

end TriangulationB
