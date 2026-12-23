/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.Algebra.BigOperators.Fin

/-!
# A 3-sphere whose simplices are ordered, but not by an order of its vertices

The join of the boundaries of two triangles is a triangulation of the 3-sphere with six vertices
and nine tetrahedra, each spanned by an edge of the first triangle and an edge of the second.
The three edges of the first triangle do not span a simplex, so they may be ordered cyclically:
with `0 < 1 < 2 < 0` on the first triangle, `3 < 4 < 5` on the second and the vertices of the
first below those of the second, every simplex is totally ordered, compatibly with passing to
faces, but the relation is not transitive and is induced by no total order of the six vertices.

* `PreAbstractSimplicialComplex.JoinVertex`: the six vertices with this relation `<`.
* `PreAbstractSimplicialComplex.joinSphere`, `joinSphereOrientation`: the complex, obtained from
  the boundary of the 4-simplex by the stellar subdivision on the triangle `{0, 1, 2}`, and the
  induced orientation; `isSingularManifold_joinSphere`, `isOrientation_joinSphere`,
  `mem_faces_joinSphere`, `ncard_vertices_joinSphere`.
* `PreAbstractSimplicialComplex.isOrdered_joinSphere`: the relation orders every simplex;
  `JoinVertex.not_transitive`, `JoinVertex.not_exists_linearOrder`: it is not an order.
* `PreAbstractSimplicialComplex.joinTet`, `joinTet_bijective`, `joinTet_toFun_mem`,
  `finprod_ordTetrahedron_joinSphere`: the nine ordered tetrahedra and their signs.
* `PreAbstractSimplicialComplex.cyclicSimplexBoundary`: the boundary of the 4-simplex on five of
  the six vertices, an oriented 3-sphere whose triangle `{0, 1, 2}` the relation does not order
  (`not_isVertexOrder_cyclicSimplexBoundary`).
-/

namespace PreAbstractSimplicialComplex

/-- The six vertices `0, …, 5` of the join of the boundaries of the triangles `{0, 1, 2}` and
`{3, 4, 5}`: a copy of `Fin 6` that carries another relation `<`. -/
def JoinVertex : Type := Fin 6

namespace JoinVertex

instance instDecidableEq : DecidableEq JoinVertex :=
  inferInstanceAs (DecidableEq (Fin 6))

instance instFintype : Fintype JoinVertex :=
  inferInstanceAs (Fintype (Fin 6))

instance instOfNat (i : ℕ) : OfNat JoinVertex i :=
  inferInstanceAs (OfNat (Fin 6) i)

/-- The relation on `Fin 6` that orders the six vertices: `x` is below `y` for `y` among
`0, 1, 2` when `x` is the vertex before `y` in the cyclic order `0, 1, 2, 0`, and for `y` among
`3, 4, 5` when the number `x` is smaller than `y`. -/
def cyclicLT (x y : Fin 6) : Prop :=
  if (y : ℕ) < 3 then (x : ℕ) < 3 ∧ (y : ℕ) = ((x : ℕ) + 1) % 3 else (x : ℕ) < (y : ℕ)

instance decidableCyclicLT : DecidableRel cyclicLT :=
  fun x y => inferInstanceAs (Decidable
    (if (y : ℕ) < 3 then (x : ℕ) < 3 ∧ (y : ℕ) = ((x : ℕ) + 1) % 3 else (x : ℕ) < (y : ℕ)))

/-- The relation `<` on the six vertices: `0 < 1 < 2 < 0`, `3 < 4 < 5`, and each of `0, 1, 2` is
below each of `3, 4, 5`. -/
instance instLT : LT JoinVertex :=
  ⟨cyclicLT⟩

instance instDecidableLT : DecidableRel (fun x y : JoinVertex => x < y) :=
  fun x y => decidableCyclicLT x y

/-- The relation `<` of the six vertices is not transitive. -/
theorem not_transitive : ¬ ∀ x y z : JoinVertex, x < y → y < z → x < z := by
  decide

/-- No total order of the six vertices induces the relation `<`. -/
theorem not_exists_linearOrder :
    ¬ ∃ o : LinearOrder JoinVertex, ∀ x y : JoinVertex, x < y ↔ o.lt x y := by
  rintro ⟨o, h⟩
  exact not_transitive fun x y z hxy hyz =>
    (h x z).2 (@lt_trans _ o.toPartialOrder.toPreorder x y z ((h x y).1 hxy) ((h y z).1 hyz))

end JoinVertex

/-- The join of the boundaries of the triangles `{0, 1, 2}` and `{3, 4, 5}`, a triangulation of
the 3-sphere with six vertices: the stellar subdivision of the boundary of the 4-simplex on the
triangle `{0, 1, 2}`, with new vertex `5`. -/
def joinSphere : PreAbstractSimplicialComplex JoinVertex :=
  (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5 :
    PreAbstractSimplicialComplex (Fin 6))

/-- The orientation of the join induced by the standard orientation of the boundary of the
4-simplex. -/
def joinSphereOrientation : Set (Fin 4 → JoinVertex) :=
  (stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) {0, 1, 2} 5 :
    Set (Fin 4 → Fin 6))

/-- The triangle `{0, 1, 2}` is a face of the boundary of the 4-simplex, with its vertices
renamed in `Fin 6`. -/
theorem mem_faces_map_castSucc_triangle :
    ({0, 1, 2} : Finset (Fin 6)) ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces :=
  mem_faces_map_castSucc_skeleton.2 ⟨by decide, by decide, by decide⟩

/-- The point `5` is not a vertex of the boundary of the 4-simplex, with its vertices renamed
in `Fin 6`. -/
theorem notMem_vertices_map_castSucc_last :
    (5 : Fin 6) ∉ ((skeleton (Fin 5) 3).map Fin.castSucc).vertices := by
  rw [vertices_map]
  rintro ⟨x, -, hx⟩
  exact Fin.castSucc_ne_last x hx

/-- The join is a singular 3-manifold. -/
theorem isSingularManifold_joinSphere : joinSphere.IsSingularManifold :=
  ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5)).stellarSubdivisionB
    mem_faces_map_castSucc_triangle notMem_vertices_map_castSucc_last

/-- The induced orientation is an orientation of the join. -/
theorem isOrientation_joinSphere : joinSphere.IsOrientation joinSphereOrientation :=
  (isOrientation_skeleton.map (Fin.castSucc_injective 5)).stellarOrientation
    ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5))
    mem_faces_map_castSucc_triangle notMem_vertices_map_castSucc_last

/-- The faces of the stellar subdivision of the boundary of the 4-simplex on the triangle
`{0, 1, 2}`: the nonempty sets of vertices that contain neither `{0, 1, 2}` nor `{3, 4, 5}`. -/
theorem mem_faces_stellarSubdivisionB_triangle {t : Finset (Fin 6)} :
    t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).faces ↔
      t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ ¬ {0, 1, 2} ⊆ t) ∨
    (5 ∈ t ∧ ¬ {0, 1, 2} ⊆ t.erase 5 ∧
      t.erase 5 ∪ {0, 1, 2} ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
  rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
  revert t
  decide

/-- The faces of the join: the nonempty sets of vertices that contain neither of the two
triangles. -/
theorem mem_faces_joinSphere {t : Finset JoinVertex} :
    t ∈ joinSphere.faces ↔ t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t :=
  mem_faces_stellarSubdivisionB_triangle

/-- The join has six vertices. -/
theorem ncard_vertices_joinSphere : joinSphere.vertices.ncard = 6 := by
  have h : joinSphere.vertices = Set.univ := Set.eq_univ_of_forall fun v => by
    change ({v} : Finset JoinVertex) ∈ joinSphere.faces
    rw [mem_faces_joinSphere]
    revert v
    decide
  rw [h, Set.ncard_univ]
  exact Nat.card_fin 6

/-- The relation `<` of the six vertices orders every simplex of the join: the join is a
simplicial complex whose orders of the simplices come from no order of the vertices. -/
instance isOrdered_joinSphere : joinSphere.IsOrdered := by
  have h1 : ∀ v : JoinVertex, ¬ v < v := by decide
  have h2 : ∀ σ : Finset JoinVertex, σ.Nonempty ∧ ¬ {0, 1, 2} ⊆ σ ∧ ¬ {3, 4, 5} ⊆ σ →
      ∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, u < v → v < w → u < w := by
    decide
  have h3 : ∀ σ : Finset JoinVertex, σ.Nonempty ∧ ¬ {0, 1, 2} ⊆ σ ∧ ¬ {3, 4, 5} ⊆ σ →
      ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → v < w ∨ w < v := by
    decide
  exact ⟨fun σ hσ => ⟨fun v _ => h1 v, h2 σ (mem_faces_joinSphere.1 hσ),
    h3 σ (mem_faces_joinSphere.1 hσ)⟩⟩

/-- The boundary of the 4-simplex on the vertices `0, …, 4` among the six: a triangulation of
the 3-sphere one of whose triangles is `{0, 1, 2}`. -/
def cyclicSimplexBoundary : PreAbstractSimplicialComplex JoinVertex :=
  ((skeleton (Fin 5) 3).map Fin.castSucc : PreAbstractSimplicialComplex (Fin 6))

/-- The standard orientation of the boundary of the 4-simplex on the vertices `0, …, 4`. -/
def cyclicSimplexBoundaryOrientation : Set (Fin 4 → JoinVertex) :=
  ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4 : Set (Fin 4 → Fin 6))

/-- The boundary of the 4-simplex on five of the six vertices is a singular 3-manifold. -/
theorem isSingularManifold_cyclicSimplexBoundary : cyclicSimplexBoundary.IsSingularManifold :=
  (isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5)

/-- The standard orientation is an orientation of the boundary of the 4-simplex on five of the
six vertices. -/
theorem isOrientation_cyclicSimplexBoundary :
    cyclicSimplexBoundary.IsOrientation cyclicSimplexBoundaryOrientation :=
  isOrientation_skeleton.map (Fin.castSucc_injective 5)

/-- The relation `<` of the six vertices does not order the simplices of the boundary of the
4-simplex on the vertices `0, …, 4`: on its triangle `{0, 1, 2}` the relation is cyclic. -/
theorem not_isVertexOrder_cyclicSimplexBoundary :
    ¬ cyclicSimplexBoundary.IsVertexOrder (· < ·) := by
  intro h
  have hf : ({0, 1, 2} : Finset JoinVertex) ∈ cyclicSimplexBoundary.faces :=
    mem_faces_map_castSucc_triangle
  exact absurd ((h _ hf).2.1 0 (by decide) 1 (by decide) 2 (by decide) (by decide) (by decide))
    (by decide)

/-- The vertices of the nine ordered tetrahedra of the join. -/
def joinTetVertices : Fin 9 → JoinVertex × JoinVertex × JoinVertex × JoinVertex :=
  ![(0, 1, 3, 4), (1, 2, 3, 4), (2, 0, 3, 4), (0, 1, 3, 5), (1, 2, 3, 5), (2, 0, 3, 5),
    (0, 1, 4, 5), (1, 2, 4, 5), (2, 0, 4, 5)]

/-- Each of the nine quadruples is increasing and spans a face of the join. -/
theorem joinTetVertices_spec (i : Fin 9) :
    (joinTetVertices i).1 < (joinTetVertices i).2.1 ∧
      (joinTetVertices i).2.1 < (joinTetVertices i).2.2.1 ∧
      (joinTetVertices i).2.2.1 < (joinTetVertices i).2.2.2 ∧
      ({(joinTetVertices i).1, (joinTetVertices i).2.1, (joinTetVertices i).2.2.1,
        (joinTetVertices i).2.2.2} : Finset JoinVertex) ∈ joinSphere.faces := by
  simp only [mem_faces_joinSphere]
  revert i
  decide

/-- The nine ordered tetrahedra of the join. -/
def joinTet (i : Fin 9) : joinSphere.OrdTetrahedron :=
  ⟨joinTetVertices i, joinTetVertices_spec i⟩

/-- The join has exactly nine ordered tetrahedra. -/
theorem joinTet_bijective : Function.Bijective joinTet := by
  constructor
  · intro i j h
    have key : ∀ i j : Fin 9, joinTetVertices i = joinTetVertices j → i = j := by decide
    exact key i j (congrArg Subtype.val h)
  · intro σ
    obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hf⟩ := σ
    rw [mem_faces_joinSphere] at hf
    have key : ∀ a b c d : JoinVertex, a < b → b < c → c < d →
        (¬ ({0, 1, 2} : Finset JoinVertex) ⊆ {a, b, c, d} ∧
          ¬ ({3, 4, 5} : Finset JoinVertex) ⊆ {a, b, c, d}) →
        ∃ i : Fin 9, joinTetVertices i = (a, b, c, d) := by
      decide
    obtain ⟨i, hi⟩ := key a b c d hab hbc hcd hf.2
    exact ⟨i, Subtype.ext hi⟩

/-- A product over the ordered tetrahedra of the join is the product of nine factors. -/
theorem finprod_ordTetrahedron_joinSphere {M : Type*} [CommMonoid M]
    (f : joinSphere.OrdTetrahedron → M) :
    ∏ᶠ σ, f σ = f (joinTet 0) * f (joinTet 1) * f (joinTet 2) * f (joinTet 3) * f (joinTet 4) *
      f (joinTet 5) * f (joinTet 6) * f (joinTet 7) * f (joinTet 8) := by
  rw [← finprod_eq_of_bijective joinTet joinTet_bijective fun _ => rfl,
    finprod_eq_prod_of_fintype, Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

open Equiv in
/-- An ordering of a tetrahedron of the boundary of the 4-simplex that does not contain the
subdivided triangle keeps its sign in the join. -/
theorem castSucc_comp_mem_joinSphereOrientation (v : Fin 4 → Fin 5)
    (h : ¬ ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.image (Fin.castSucc ∘ v)) :
    (Fin.castSucc ∘ v : Fin 4 → Fin 6) ∈ joinSphereOrientation ↔
      v ∈ simplexBoundaryOrientation 4 := by
  constructor
  · rintro (⟨⟨v', hv', e⟩, -⟩ | ⟨v', -, i, -, -, e⟩)
    · rwa [← (Fin.castSucc_injective 5).comp_left e]
    · have h1 := congrFun e i
      rw [Function.update_self] at h1
      exact absurd h1 (Fin.castSucc_ne_last (v i))
  · exact fun hv => Or.inl ⟨⟨v, hv, rfl⟩, h⟩

open Equiv in
/-- Replacing by the new vertex an entry, in the subdivided triangle, of a positive ordering of
a tetrahedron of the boundary of the 4-simplex that contains the triangle gives a positive
ordering of the join. -/
theorem update_mem_joinSphereOrientation {v : Fin 4 → Fin 5}
    (hv : v ∈ simplexBoundaryOrientation 4) (i : Fin 4)
    (hs : ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.image (Fin.castSucc ∘ v))
    (hi : (v i).castSucc ∈ ({0, 1, 2} : Finset (Fin 6))) :
    (Function.update (Fin.castSucc ∘ v) i (5 : Fin 6) : Fin 4 → Fin 6) ∈
      joinSphereOrientation :=
  Or.inr ⟨Fin.castSucc ∘ v, ⟨v, hv, rfl⟩, i, hs, hi, rfl⟩

open Equiv in
/-- The sign of a permuted increasing ordering of a tetrahedron of the boundary of the
4-simplex. -/
theorem succAbove_comp_perm_mem_simplexBoundaryOrientation (m : Fin 5) (π : Perm (Fin 4)) :
    (m.succAbove ∘ π : Fin 4 → Fin 5) ∈ simplexBoundaryOrientation 4 ↔
      (Even (m : ℕ) ↔ Perm.sign π = 1) := by
  rw [comp_perm_mem_simplexBoundaryOrientation Fin.succAbove_right_injective,
    succAbove_mem_simplexBoundaryOrientation]

open Equiv in
/-- Of the nine ordered tetrahedra of the join, the three through the edge `(3, 5)` of the
second triangle are negative and the six through `(3, 4)` or `(4, 5)` are positive: the boundary
of the triangle `(3, 4, 5)` is `(4, 5) - (3, 5) + (3, 4)`. -/
theorem joinTet_toFun_mem (i : Fin 9) :
    (joinTet i).toFun ∈ joinSphereOrientation ↔ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by
  have hneg : ∀ (σ : joinSphere.OrdTetrahedron),
      σ.toFun ∘ swap 0 1 ∈ joinSphereOrientation → σ.toFun ∉ joinSphereOrientation :=
    fun σ h => (isOrientation_joinSphere.comp_swap_mem_iff σ.toFun_injective
      (by rw [σ.image_toFun]; exact σ.verts_mem) (by decide : (0 : Fin 4) ≠ 1)).1 h
  have hup : ∀ (m : Fin 5) (π : Perm (Fin 4)), (Even (m : ℕ) ↔ Perm.sign π = 1) →
      ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.image (Fin.castSucc ∘ m.succAbove ∘ π) →
      ((m.succAbove (π 3)).castSucc ∈ ({0, 1, 2} : Finset (Fin 6))) →
      (Function.update (Fin.castSucc ∘ m.succAbove ∘ π) 3 (5 : Fin 6) : Fin 4 → Fin 6) ∈
        joinSphereOrientation :=
    fun m π h hs hi => update_mem_joinSphereOrientation
      ((succAbove_comp_perm_mem_simplexBoundaryOrientation m π).2 h) 3 hs hi
  have hlow : ∀ (m : Fin 5) (π : Perm (Fin 4)), (Even (m : ℕ) ↔ Perm.sign π = 1) →
      ¬ ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.image (Fin.castSucc ∘ m.succAbove ∘ π) →
      (Fin.castSucc ∘ m.succAbove ∘ π : Fin 4 → Fin 6) ∈ joinSphereOrientation :=
    fun m π h hs => (castSucc_comp_mem_joinSphereOrientation _ hs).2
      ((succAbove_comp_perm_mem_simplexBoundaryOrientation m π).2 h)
  have h0 : (joinTet 0).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 0).toFun = Fin.castSucc ∘ (2 : Fin 5).succAbove ∘ (1 : Perm (Fin 4)) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hlow 2 1 (by decide) (by decide)
  have h1 : (joinTet 1).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 1).toFun = Fin.castSucc ∘ (0 : Fin 5).succAbove ∘ (1 : Perm (Fin 4)) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hlow 0 1 (by decide) (by decide)
  have h2 : (joinTet 2).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 2).toFun =
        Fin.castSucc ∘ (1 : Fin 5).succAbove ∘ (swap 0 1 : Perm (Fin 4)) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hlow 1 (swap 0 1) (by decide) (by decide)
  have h3 : (joinTet 3).toFun ∉ joinSphereOrientation := by
    refine hneg _ ?_
    have e : (joinTet 3).toFun ∘ swap 0 1 =
        Function.update (Fin.castSucc ∘ (4 : Fin 5).succAbove ∘
          (swap 0 1 * swap 2 3 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 4 _ (by decide) (by decide) (by decide)
  have h4 : (joinTet 4).toFun ∉ joinSphereOrientation := by
    refine hneg _ ?_
    have e : (joinTet 4).toFun ∘ swap 0 1 =
        Function.update (Fin.castSucc ∘ (4 : Fin 5).succAbove ∘
          (swap 0 2 * swap 2 3 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 4 _ (by decide) (by decide) (by decide)
  have h5 : (joinTet 5).toFun ∉ joinSphereOrientation := by
    refine hneg _ ?_
    have e : (joinTet 5).toFun ∘ swap 0 1 =
        Function.update (Fin.castSucc ∘ (4 : Fin 5).succAbove ∘
          (swap 1 2 * swap 2 3 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 4 _ (by decide) (by decide) (by decide)
  have h6 : (joinTet 6).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 6).toFun =
        Function.update (Fin.castSucc ∘ (3 : Fin 5).succAbove ∘
          (swap 2 3 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 3 _ (by decide) (by decide) (by decide)
  have h7 : (joinTet 7).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 7).toFun =
        Function.update (Fin.castSucc ∘ (3 : Fin 5).succAbove ∘
          (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 3 _ (by decide) (by decide) (by decide)
  have h8 : (joinTet 8).toFun ∈ joinSphereOrientation := by
    have e : (joinTet 8).toFun =
        Function.update (Fin.castSucc ∘ (3 : Fin 5).succAbove ∘
          (swap 0 2 * swap 2 3 * swap 3 1 : Perm (Fin 4))) 3 (5 : Fin 6) := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hup 3 _ (by decide) (by decide) (by decide)
  fin_cases i
  · exact iff_of_true h0 (by decide)
  · exact iff_of_true h1 (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false h3 (by decide)
  · exact iff_of_false h4 (by decide)
  · exact iff_of_false h5 (by decide)
  · exact iff_of_true h6 (by decide)
  · exact iff_of_true h7 (by decide)
  · exact iff_of_true h8 (by decide)

end PreAbstractSimplicialComplex
