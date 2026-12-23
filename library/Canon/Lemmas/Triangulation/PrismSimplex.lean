/-
The top-dimensional simplices of the prism over a triangulation and their signs.
-/
import Canon.Lemmas.Triangulation.PrismOrientation
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# The simplices of the prism and their signs

Let `T` be a triangulation without simplices of dimension above `d`.  The `(d + 1)`-simplices of
the prism over `T` are the simplices `a₀⁰ … a_j⁰ a_j¹ … a_d¹` over the `d`-simplices
`a₀ < ⋯ < a_d` of `T`, for `j = 0, …, d`, so there are `d + 1` of them over every `d`-simplex;
and every orientation of the prism over an orientation `ε` of `T` gives this simplex the sign
`(-1) ^ j * ε (a₀ … a_d)`.  For the boundary of the tetrahedron, the prism is a triangulation of
the product of the `2`-sphere with the interval with twelve tetrahedra.

## Main definitions and results

* `TriangulationB.prismSimplex T s j`: the simplex `a₀⁰ … a_j⁰ a_j¹ … a_d¹` of the prism.
* `TriangulationB.exists_eq_prismSimplex`, `TriangulationB.prismSimplex_injective`,
  `TriangulationB.card_simplex_prism`: these are all the top-dimensional simplices of the prism.
* `TriangulationB.Cylinder.Orientation.sign_prismSimplex`: their signs in every orientation of
  the prism.
* `TriangulationB.simplexBoundaryB.card_simplex_prism`,
  `TriangulationB.simplexBoundaryB.sign_prismSimplex_facet`: the prism over the boundary of a
  simplex.
-/

namespace TriangulationB

section Layers

variable {n : ℕ}

/-- The bottom layer of the set of the bottom copies of `A` and the top copies of `B` is `A`. -/
theorem prismBottom_map_union_map (A B : Finset (Fin n)) :
    prismBottom (A.map (Fin.castAddOrderEmb n).toEmbedding ∪
      B.map (Fin.natAddOrderEmb n).toEmbedding) = A := by
  ext a
  rw [mem_prismBottom, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, -, h⟩)
    · rwa [← Fin.castAdd_inj.1 h]
    · exact absurd h.symm (castAdd_ne_natAdd a c)
  · intro h
    exact Or.inl ⟨a, h, rfl⟩

/-- The top layer of the set of the bottom copies of `A` and the top copies of `B` is `B`. -/
theorem prismTop_map_union_map (A B : Finset (Fin n)) :
    prismTop (A.map (Fin.castAddOrderEmb n).toEmbedding ∪
      B.map (Fin.natAddOrderEmb n).toEmbedding) = B := by
  ext b
  rw [mem_prismTop, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨c, -, h⟩ | ⟨c, hc, h⟩)
    · exact absurd h (castAdd_ne_natAdd c b)
    · rwa [← (Fin.natAdd_inj n).1 h]
  · intro h
    exact Or.inr ⟨b, h, rfl⟩

end Layers

section PrismSimplex

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {d : ℕ}

/-- The vertices of the `j`-th simplex of the prism over a simplex `s` with the vertices
`a₀ < ⋯ < a_d`: the bottom copies of `a₀, …, a_j` and the top copies of `a_j, …, a_d`. -/
def prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    Finset (Fin (T.numVertices + T.numVertices)) :=
  (s.1.filter (· ≤ s.vertex j)).map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∪
    (s.1.filter (s.vertex j ≤ ·)).map (Fin.natAddOrderEmb T.numVertices).toEmbedding

/-- The bottom layer of the `j`-th simplex of the prism over `s`. -/
theorem prismBottom_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    prismBottom (T.prismSimplexSet s j) = s.1.filter (· ≤ s.vertex j) :=
  prismBottom_map_union_map _ _

/-- The top layer of the `j`-th simplex of the prism over `s`. -/
theorem prismTop_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    prismTop (T.prismSimplexSet s j) = s.1.filter (s.vertex j ≤ ·) :=
  prismTop_map_union_map _ _

/-- The `j`-th simplex of the prism over `s` lies over `s`. -/
theorem image_prismProj_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    (T.prismSimplexSet s j).image (prismProj T.numVertices) = s.1 := by
  rw [image_prismProj, prismBottom_prismSimplexSet, prismTop_prismSimplexSet]
  ext a
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    rcases le_total a (s.vertex j) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

/-- The `j`-th simplex of the prism over `s` has `j + 1` bottom vertices. -/
theorem card_prismBottom_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    (prismBottom (T.prismSimplexSet s j)).card = j + 1 := by
  rw [prismBottom_prismSimplexSet]
  have h : s.1.filter (· ≤ s.vertex j) = insert (s.vertex j) (s.1.filter (· < s.vertex j)) := by
    ext a
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ha, h⟩
    · rintro (rfl | ⟨ha, hlt⟩)
      · exact ⟨Finset.orderEmbOfFin_mem _ _ _, le_rfl⟩
      · exact ⟨ha, hlt.le⟩
  have hj : (s.1.filter (· < s.vertex j)).card = j :=
    Finset.card_filter_lt_orderEmbOfFin s.1 s.2.2 j
  have hn : s.vertex j ∉ s.1.filter (· < s.vertex j) := fun h' =>
    lt_irrefl _ (Finset.mem_filter.1 h').2
  rw [h, Finset.card_insert_of_notMem hn, hj]

/-- The `j`-th simplex of the prism over `s` has `d + 1 - j` top vertices. -/
theorem card_prismTop_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    (prismTop (T.prismSimplexSet s j)).card + j = d + 1 := by
  rw [prismTop_prismSimplexSet]
  have hj : (s.1.filter (· < s.vertex j)).card = j :=
    Finset.card_filter_lt_orderEmbOfFin s.1 s.2.2 j
  have h := Finset.card_filter_add_card_filter_not (s := s.1) (fun a => a < s.vertex j)
  rw [hj, s.2.2] at h
  simp only [not_lt] at h
  omega

/-- The `j`-th simplex of the prism over `s` is a simplex of the prism. -/
theorem prismSimplexSet_mem (s : T.Simplex d) (j : Fin (d + 1)) :
    T.prismSimplexSet s j ∈ T.prismFaces := by
  refine ⟨?_, fun a b ha hb => ?_⟩
  · rw [image_prismProj_prismSimplexSet]
    exact s.2.1
  · have ha' := mem_prismTop.2 ha
    have hb' := mem_prismBottom.2 hb
    rw [prismTop_prismSimplexSet] at ha'
    rw [prismBottom_prismSimplexSet] at hb'
    exact (Finset.mem_filter.1 hb').2.trans (Finset.mem_filter.1 ha').2

/-- The `j`-th simplex of the prism over `s` has `d + 2` vertices. -/
theorem card_prismSimplexSet (s : T.Simplex d) (j : Fin (d + 1)) :
    (T.prismSimplexSet s j).card = d + 2 := by
  have h1 := T.card_prismBottom_prismSimplexSet s j
  have h2 := T.card_prismTop_prismSimplexSet s j
  rw [card_eq_card_prismBottom_add]
  omega

/-- The `j`-th simplex `a₀⁰ … a_j⁰ a_j¹ … a_d¹` of the prism over the simplex `s` with the
vertices `a₀ < ⋯ < a_d`. -/
def prismSimplex (s : T.Simplex d) (j : Fin (d + 1)) : T.prism.toTriangulationB.Simplex (d + 1) :=
  ⟨T.prismSimplexSet s j, T.prismSimplexSet_mem s j, T.card_prismSimplexSet s j⟩

variable {T}

/-- The simplices of the prism over different simplices, or with different numbers of bottom
vertices, are different. -/
theorem prismSimplex_injective :
    Function.Injective fun p : T.Simplex d × Fin (d + 1) => T.prismSimplex p.1 p.2 := by
  rintro ⟨s, j⟩ ⟨s', j'⟩ h
  have h' : T.prismSimplexSet s j = T.prismSimplexSet s' j' := congrArg Subtype.val h
  have hs : s = s' := Subtype.ext (by
    rw [← T.image_prismProj_prismSimplexSet s j, h', T.image_prismProj_prismSimplexSet])
  have hj : (j : ℕ) + 1 = j' + 1 := by
    rw [← T.card_prismBottom_prismSimplexSet s j, h', T.card_prismBottom_prismSimplexSet]
  exact Prod.ext hs (Fin.ext (Nat.succ_injective hj))

/-- Every simplex with `d + 2` vertices of the prism over a triangulation without
`(d + 1)`-simplices is the set `a₀⁰ … a_j⁰ a_j¹ … a_d¹` over a `d`-simplex `a₀ < ⋯ < a_d`, for
some `j`. -/
theorem exists_eq_prismSimplexSet (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    {S : Finset (Fin (T.numVertices + T.numVertices))} (hS : S ∈ T.prismFaces)
    (hc : S.card = d + 2) :
    ∃ (s : T.Simplex d) (j : Fin (d + 1)), S = T.prismSimplexSet s j := by
  obtain ⟨a₀, h0, h1⟩ := exists_castAdd_mem_and_natAdd_mem hT hS hc
  let s : T.Simplex d := ⟨S.image (prismProj T.numVertices), hS.1, card_image_prismProj hT hS hc⟩
  have hmem : ∀ a, a ∈ s.1 ↔ Fin.castAdd T.numVertices a ∈ S ∨
      Fin.natAdd T.numVertices a ∈ S := by
    intro a
    change a ∈ S.image (prismProj T.numVertices) ↔ _
    rw [image_prismProj, Finset.mem_union, mem_prismBottom, mem_prismTop]
  have ha₀ : a₀ ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact (hmem a₀).2 (Or.inl h0)
  obtain ⟨j, hj⟩ := ha₀
  have hj' : s.vertex j = a₀ := hj
  refine ⟨s, j, prism_ext ?_ ?_⟩
  · refine Eq.trans ?_ (T.prismBottom_prismSimplexSet s j).symm
    ext a
    rw [mem_prismBottom, Finset.mem_filter, hj']
    constructor
    · intro ha
      exact ⟨(hmem a).2 (Or.inl ha), hS.2 a₀ a h1 ha⟩
    · rintro ⟨ha, hle⟩
      rcases (hmem a).1 ha with h | h
      · exact h
      · rw [le_antisymm hle (hS.2 a a₀ h h0)]
        exact h0
  · refine Eq.trans ?_ (T.prismTop_prismSimplexSet s j).symm
    ext a
    rw [mem_prismTop, Finset.mem_filter, hj']
    constructor
    · intro ha
      exact ⟨(hmem a).2 (Or.inr ha), hS.2 a a₀ ha h0⟩
    · rintro ⟨ha, hle⟩
      rcases (hmem a).1 ha with h | h
      · rw [← le_antisymm hle (hS.2 a₀ a h1 h)]
        exact h1
      · exact h

/-- Every `(d + 1)`-simplex of the prism over a triangulation without `(d + 1)`-simplices is the
simplex `a₀⁰ … a_j⁰ a_j¹ … a_d¹` over a `d`-simplex `a₀ < ⋯ < a_d`, for some `j`. -/
theorem exists_eq_prismSimplex (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (Δ : T.prism.toTriangulationB.Simplex (d + 1)) :
    ∃ (s : T.Simplex d) (j : Fin (d + 1)), Δ = T.prismSimplex s j := by
  obtain ⟨s, j, h⟩ := exists_eq_prismSimplexSet hT Δ.2.1 Δ.2.2
  exact ⟨s, j, Subtype.ext h⟩

/-- The prism over a triangulation without `(d + 1)`-simplices has `d + 1` simplices of dimension
`d + 1` over every `d`-simplex. -/
theorem card_simplex_prism (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) :
    Nat.card (T.prism.toTriangulationB.Simplex (d + 1)) = Nat.card (T.Simplex d) * (d + 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨prismSimplex_injective (T := T) (d := d),
    fun Δ => by
      obtain ⟨s, j, h⟩ := exists_eq_prismSimplex hT Δ
      exact ⟨(s, j), h.symm⟩⟩), Nat.card_prod, Nat.card_fin]

/-- The orientation of the prism gives the simplex `a₀⁰ … a_j⁰ a_j¹ … a_d¹` over the simplex `s`
with the vertices `a₀ < ⋯ < a_d` the sign `(-1) ^ j` times the sign of `s`. -/
theorem prismOrientation_sign_prismSimplex (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (s : T.Simplex d) (j : Fin (d + 1)) :
    (T.prismOrientation o hT).sign (T.prismSimplex s j) = (-1) ^ (j : ℕ) * o.sign s := by
  have h : (prismBottom (n := T.numVertices) (T.prismSimplex s j).1).card = j + 1 :=
    T.card_prismBottom_prismSimplexSet s j
  rw [prismOrientation_sign o hT _ s (T.image_prismProj_prismSimplexSet s j), h, pow_succ,
    pow_succ, mul_assoc ((-1) ^ (j : ℕ)), neg_mul_neg, mul_one, mul_one]

/-- Every orientation of the prism over a triangulation oriented in dimension `d`, without
`(d + 1)`-simplices, gives the simplex `a₀⁰ … a_j⁰ a_j¹ … a_d¹` over the simplex `s` with the
vertices `a₀ < ⋯ < a_d` the sign `(-1) ^ j` times the sign of `s`: the signs of the prism
operator. -/
theorem Cylinder.Orientation.sign_prismSimplex {o : T.Orientation d} (ε : T.prism.Orientation o)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (s : T.Simplex d) (j : Fin (d + 1)) :
    ε.sign (T.prismSimplex s j) = (-1) ^ (j : ℕ) * o.sign s := by
  rw [ε.eq_prismOrientation hT]
  exact prismOrientation_sign_prismSimplex o hT s j

end PrismSimplex

namespace simplexBoundaryB

variable {n : ℕ}

/-- A simplex of the boundary of the simplex with the vertices `0, …, n + 1` has at most `n + 1`
vertices. -/
theorem card_le (n : ℕ) : ∀ s ∈ (TriangulationB.simplexBoundaryB n).faces, s.card ≤ n + 1 := by
  intro s hs
  have h : (s : Finset (Fin (n + 2))).card < (Finset.univ : Finset (Fin (n + 2))).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact Nat.lt_succ_iff.1 h

/-- The prism over the boundary of the simplex with the vertices `0, …, n + 1`, a triangulation of
the product of the `n`-sphere with the interval, has `(n + 2) * (n + 1)` simplices of dimension
`n + 1`: twelve tetrahedra for the `2`-sphere. -/
theorem card_simplex_prism (n : ℕ) :
    Nat.card ((TriangulationB.simplexBoundaryB n).prism.toTriangulationB.Simplex (n + 1)) =
      (n + 2) * (n + 1) := by
  rw [_root_.TriangulationB.card_simplex_prism (card_le n), ← Nat.card_congr (facetEquiv n),
    Nat.card_fin]

/-- Every orientation of the prism over the oriented boundary of the simplex with the vertices
`0, …, n + 1` gives the `j`-th simplex over the `n`-simplex omitting the vertex `a` the sign
`(-1) ^ (j + a)`. -/
theorem sign_prismSimplex_facet
    (ε : (TriangulationB.simplexBoundaryB n).prism.Orientation (orientation n)) (a : Fin (n + 2))
    (j : Fin (n + 1)) :
    ε.sign ((TriangulationB.simplexBoundaryB n).prismSimplex (facet a) j) =
      (-1) ^ ((j : ℕ) + a) := by
  rw [ε.sign_prismSimplex (card_le n), orientation_sign_facet, pow_add]

end simplexBoundaryB

end TriangulationB
