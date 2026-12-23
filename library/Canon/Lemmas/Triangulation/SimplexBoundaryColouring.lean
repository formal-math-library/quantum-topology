/-
Edge colourings of the boundary of the 4-simplex and of the filled triangle.
-/
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Edge colourings of the boundary of the 4-simplex

Let `K` be the boundary of the `4`-simplex: the complex on the vertices `0, …, 4` whose faces are
the nonempty proper sets of vertices.  For a triangulation `TriangulationB.ofHomeomorph K e` by `K`:

* `TriangulationB.simplexBoundaryB.edgeOf`, `triangleOf`, `facetOf`: the edge, the triangle and
  the tetrahedron with given vertices, with their vertices in increasing order.
* `TriangulationB.simplexBoundaryB.edgeVal c a b`: the value of a function `c` on the edges at the
  edge from `a` to `b`, for `a < b`.
* `TriangulationB.simplexBoundaryB.flatEquiv`: the functions `c` on the edges with
  `c₀₁ * c₁₂ = c₀₂` on every triangle correspond to the families of four group elements, the
  values of `c` on the edges that start at the vertex `0`.
* `TriangulationB.simplexBoundaryB.natCard_mul_mul_eq_one_lt`: there are fewer functions `c` on
  the edges with `c₀₁ * c₁₂ * c₀₂ = 1` on every triangle, as soon as the group has an element
  whose square is not `1`.

For the filled triangle, the complex on the vertices `0, 1, 2` whose faces are all nonempty sets
of vertices:

* `TriangulationB.filledTriangle.flatEquiv`: the functions `c` on the three edges with
  `c₀₁ * c₁₂ = c₀₂` correspond to the pairs of group elements.
-/

namespace TriangulationB

/-- The vertices of a simplex in increasing order are given by any strictly increasing
enumeration of them. -/
theorem Simplex.vertex_eq_of_strictMono {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {d : ℕ} (s : T.Simplex d) (f : Fin (d + 1) → Fin T.numVertices) (hf : StrictMono f)
    (hmem : ∀ i, f i ∈ s.1) (i : Fin (d + 1)) : s.vertex i = f i :=
  (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hf) i).symm

/-- The two vertices of the edge of a simplex that joins its `i`-th vertex to its `j`-th one. -/
theorem Simplex.vertex_edge {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}
    (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (s.edge i j h).vertex 0 = s.vertex i ∧ (s.edge i j h).vertex 1 = s.vertex j := by
  have hlt : s.vertex i < s.vertex j := s.vertex.strictMono h
  have hmono : StrictMono ![s.vertex i, s.vertex j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact hlt | exact absurd hab (by decide)
  have hmem : ∀ a, ![s.vertex i, s.vertex j] a ∈ (s.edge i j h).1 := by
    intro a
    change ![s.vertex i, s.vertex j] a ∈ ({s.vertex i, s.vertex j} : Finset _)
    fin_cases a <;> simp
  exact ⟨(s.edge i j h).vertex_eq_of_strictMono _ hmono hmem 0,
    (s.edge i j h).vertex_eq_of_strictMono _ hmono hmem 1⟩

namespace simplexBoundaryB

open AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex (Fin 5)}
  (hK : ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
  (e : K.stdRealization ≃ₜ X)

/-- The edge of the boundary of the `4`-simplex that joins the vertices `a < b`. -/
def edgeOf (a b : Fin 5) (h : a < b) : (TriangulationB.ofHomeomorph K e).Simplex 1 :=
  ⟨{a, b}, (hK _).2 ⟨Finset.insert_nonempty _ _, fun h' => by
    have h5 := congrArg Finset.card h'
    rw [Finset.card_pair h.ne, Finset.card_univ, Fintype.card_fin] at h5
    exact absurd h5 (show ¬ (2 : ℕ) = 5 by decide)⟩, Finset.card_pair h.ne⟩

/-- The first vertex of the edge from `a` to `b` is `a` and the second is `b`. -/
theorem vertex_edgeOf (a b : Fin 5) (h : a < b) :
    (edgeOf hK e a b h).vertex 0 = a ∧ (edgeOf hK e a b h).vertex 1 = b := by
  have hmono : StrictMono ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
  have hmem : ∀ i, ![a, b] i ∈ (edgeOf hK e a b h).1 := by
    intro i
    change ![a, b] i ∈ ({a, b} : Finset _)
    fin_cases i <;> simp
  exact ⟨(edgeOf hK e a b h).vertex_eq_of_strictMono _ hmono hmem 0,
    (edgeOf hK e a b h).vertex_eq_of_strictMono _ hmono hmem 1⟩

/-- Every edge of a simplex is the edge joining its two vertices. -/
theorem edge_eq_edgeOf {d : ℕ} (s : (TriangulationB.ofHomeomorph K e).Simplex d)
    (i j : Fin (d + 1))
    (h : i < j) : s.edge i j h = edgeOf hK e (s.vertex i) (s.vertex j) (s.vertex.strictMono h) :=
  Subtype.ext rfl

/-- Every edge is the edge joining its two vertices. -/
theorem eq_edgeOf (t : (TriangulationB.ofHomeomorph K e).Simplex 1) :
    t = edgeOf hK e (t.vertex 0) (t.vertex 1) (t.vertex.strictMono (by decide)) := by
  refine Subtype.ext ?_
  have h := Finset.image_orderEmbOfFin_univ t.1 t.2.2
  change t.1 = {t.vertex 0, t.vertex 1}
  rw [← h]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The triangle of the boundary of the `4`-simplex with the vertices `a < b < c`. -/
def triangleOf (a b c : Fin 5) (hab : a < b) (hbc : b < c) :
    (TriangulationB.ofHomeomorph K e).Simplex 2 :=
  have hc : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hab.ne h
    · exact (hab.trans hbc).ne h
  ⟨{a, b, c}, (hK _).2 ⟨Finset.insert_nonempty _ _, fun h' => by
    have h5 := congrArg Finset.card h'
    rw [hc, Finset.card_univ, Fintype.card_fin] at h5
    exact absurd h5 (show ¬ (3 : ℕ) = 5 by decide)⟩, hc⟩

/-- The vertices of the triangle with the vertices `a < b < c`, in increasing order. -/
theorem vertex_triangleOf (a b c : Fin 5) (hab : a < b) (hbc : b < c) :
    (triangleOf hK e a b c hab hbc).vertex 0 = a ∧ (triangleOf hK e a b c hab hbc).vertex 1 = b ∧
      (triangleOf hK e a b c hab hbc).vertex 2 = c := by
  have hmono : StrictMono ![a, b, c] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hbc | exact hab.trans hbc | exact absurd hij (by decide)
  have hmem : ∀ i, ![a, b, c] i ∈ (triangleOf hK e a b c hab hbc).1 := by
    intro i
    change ![a, b, c] i ∈ ({a, b, c} : Finset _)
    fin_cases i <;> simp
  exact ⟨(triangleOf hK e a b c hab hbc).vertex_eq_of_strictMono _ hmono hmem 0,
    (triangleOf hK e a b c hab hbc).vertex_eq_of_strictMono _ hmono hmem 1,
    (triangleOf hK e a b c hab hbc).vertex_eq_of_strictMono _ hmono hmem 2⟩

/-- The tetrahedron of the boundary of the `4`-simplex that omits the vertex `a`. -/
def facetOf (a : Fin 5) : (TriangulationB.ofHomeomorph K e).Simplex 3 :=
  ⟨Finset.univ.erase a, (hK _).2 (erase_univ_mem_faces_simplexBoundary (n := 3) a),
    card_erase_univ (n := 3) a⟩

/-- The vertices of the tetrahedron omitting `a`, in increasing order. -/
theorem vertex_facetOf (a : Fin 5) (i : Fin 4) : (facetOf hK e a).vertex i = a.succAbove i :=
  orderEmbOfFin_erase_univ (n := 3) a _ i

/-- The tetrahedra of the boundary of the `4`-simplex correspond to the vertices: each omits
exactly one vertex. -/
noncomputable def facetOfEquiv : Fin 5 ≃ (TriangulationB.ofHomeomorph K e).Simplex 3 :=
  Equiv.ofBijective (facetOf hK e)
    ⟨fun a b h => by
      have h1 : Finset.univ.erase a = Finset.univ.erase b := congrArg Subtype.val h
      by_contra hab
      exact Finset.notMem_erase a Finset.univ
        (h1 ▸ Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
    fun s => by
      obtain ⟨a, ha⟩ := exists_eq_erase_of_card (n := 3) s.2.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩

/-- A product over the tetrahedra of the boundary of the `4`-simplex is a product over the
vertices they omit. -/
theorem finprod_eq_prod_facetOf {M : Type*} [CommMonoid M]
    (W : (TriangulationB.ofHomeomorph K e).Simplex 3 → M) :
    ∏ᶠ s, W s = ∏ a : Fin 5, W (facetOf hK e a) := by
  rw [← finprod_comp_equiv (facetOfEquiv hK e), finprod_eq_prod_of_fintype]
  rfl

/-- A tetrahedron that does not contain the vertex `a` is the one omitting `a`. -/
theorem eq_facetOf_of_notMem {a : Fin 5} {s : (TriangulationB.ofHomeomorph K e).Simplex 3}
    (h : a ∉ s.1) : s = facetOf hK e a := by
  obtain ⟨b, hb⟩ := exists_eq_erase_of_card (n := 3) s.2.2
  refine Subtype.ext ?_
  change s.1 = Finset.univ.erase a
  rw [hb] at h ⊢
  by_contra hne
  exact h (Finset.mem_erase.mpr ⟨fun hab => hne (by rw [hab]), Finset.mem_univ a⟩)

variable {G : Type*} [Group G]

/-- The value of a function `c` on the edges at the edge from `a` to `b` when `a < b`, and `1`
otherwise. -/
def edgeVal (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) (a b : Fin 5) : G :=
  if h : a < b then c (edgeOf hK e a b h) else 1

/-- The value at a pair of equal vertices is `1`. -/
theorem edgeVal_self (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) (a : Fin 5) :
    edgeVal hK e c a a = 1 :=
  dif_neg (lt_irrefl a)

/-- The value at a pair of vertices `a < b` is the value of `c` on the edge joining them. -/
theorem edgeVal_of_lt (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) {a b : Fin 5}
    (h : a < b) :
    edgeVal hK e c a b = c (edgeOf hK e a b h) :=
  dif_pos h

/-- The value of `c` on an edge of a simplex. -/
theorem apply_edge (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) {d : ℕ}
    (s : (TriangulationB.ofHomeomorph K e).Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    c (s.edge i j h) = edgeVal hK e c (s.vertex i) (s.vertex j) := by
  rw [edgeVal, dif_pos (s.vertex.strictMono h), ← edge_eq_edgeOf]

/-- The vertices of the five tetrahedra, in increasing order. -/
theorem succAbove_eq_table (a : Fin 5) (i : Fin 4) :
    a.succAbove i =
      ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]] a i := by
  revert a i
  decide

/-- The value of `c` on an edge of the tetrahedron omitting the vertex `a`. -/
theorem apply_edge_facetOf (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) (a : Fin 5)
    (i j : Fin 4) (h : i < j) :
    c ((facetOf hK e a).edge i j h) = edgeVal hK e c (a.succAbove i) (a.succAbove j) := by
  rw [apply_edge hK e c, vertex_facetOf, vertex_facetOf]

/-- The value of `c` on an edge, through its two vertices. -/
theorem apply_eq_edgeVal (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G)
    (t : (TriangulationB.ofHomeomorph K e).Simplex 1) :
    c t = edgeVal hK e c (t.vertex 0) (t.vertex 1) := by
  rw [edgeVal, dif_pos (t.vertex.strictMono (by decide)), ← eq_edgeOf]

/-- For a function on the edges that is multiplicative on every triangle, the values on the
edges between three vertices `a < b < d` satisfy `c_ab * c_bd = c_ad`. -/
theorem edgeVal_mul (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G)
    (hc : ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) = c (s.edge 0 2 (by decide)))
    {a b d : Fin 5} (hab : a < b) (hbd : b < d) :
    edgeVal hK e c a b * edgeVal hK e c b d = edgeVal hK e c a d := by
  have h := hc (triangleOf hK e a b d hab hbd)
  obtain ⟨h0, h1, h2⟩ := vertex_triangleOf hK e a b d hab hbd
  rw [apply_edge hK e c, apply_edge hK e c, apply_edge hK e c, h0, h1, h2] at h
  exact h

/-- A function on the edges that is multiplicative on every triangle is a pure gauge: its value
on the edge from `a` to `b` is `φ a⁻¹ * φ b`, where `φ a` is its value on the edge from `0` to
`a`. -/
theorem edgeVal_eq_inv_mul (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G)
    (hc : ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) = c (s.edge 0 2 (by decide)))
    {a b : Fin 5} (hab : a < b) :
    edgeVal hK e c a b = (edgeVal hK e c 0 a)⁻¹ * edgeVal hK e c 0 b := by
  rcases eq_or_lt_of_le (Fin.zero_le a) with h | h
  · rw [← h, edgeVal_self, inv_one, one_mul]
  · rw [← edgeVal_mul hK e c hc h hab, inv_mul_cancel_left]

/-- The function on the edges given by the potential `φ` on the vertices: the edge from `a` to
`b` gets `φ a⁻¹ * φ b`.  It is multiplicative on every triangle. -/
theorem inv_mul_flat {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (φ : Fin T.numVertices → G) (s : T.Simplex 2) :
    (φ ((s.edge 0 1 (by decide)).vertex 0))⁻¹ * φ ((s.edge 0 1 (by decide)).vertex 1) *
        ((φ ((s.edge 1 2 (by decide)).vertex 0))⁻¹ * φ ((s.edge 1 2 (by decide)).vertex 1)) =
      (φ ((s.edge 0 2 (by decide)).vertex 0))⁻¹ * φ ((s.edge 0 2 (by decide)).vertex 1) := by
  rw [(s.vertex_edge 0 1 (by decide)).1, (s.vertex_edge 0 1 (by decide)).2,
    (s.vertex_edge 1 2 (by decide)).1, (s.vertex_edge 1 2 (by decide)).2,
    (s.vertex_edge 0 2 (by decide)).1, (s.vertex_edge 0 2 (by decide)).2, mul_assoc,
    mul_inv_cancel_left]

/-- The functions on the edges of the boundary of the `4`-simplex that are multiplicative on
every triangle correspond to the families of four group elements: the values on the four edges
that start at the vertex `0`. -/
def flatEquiv : {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
    ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) = c (s.edge 0 2 (by decide))} ≃
    (Fin 4 → G) where
  toFun c k := edgeVal hK e c.1 0 k.succ
  invFun ψ := ⟨fun t => (Fin.cons (α := fun _ => G) 1 ψ (t.vertex 0))⁻¹ *
    Fin.cons (α := fun _ => G) 1 ψ (t.vertex 1),
    inv_mul_flat (TriangulationB.ofHomeomorph K e) _⟩
  left_inv c := by
    refine Subtype.ext (funext fun t => ?_)
    have hφ : ∀ a : Fin 5, Fin.cons (α := fun _ => G) 1
        (fun k : Fin 4 => edgeVal hK e c.1 0 k.succ) a = edgeVal hK e c.1 0 a := by
      intro a
      refine Fin.cases ?_ (fun k => ?_) a
      · rw [Fin.cons_zero, edgeVal_self]
      · rw [Fin.cons_succ]
    change (Fin.cons (α := fun _ => G) 1 (fun k : Fin 4 => edgeVal hK e c.1 0 k.succ)
      (t.vertex 0))⁻¹ * Fin.cons (α := fun _ => G) 1
        (fun k : Fin 4 => edgeVal hK e c.1 0 k.succ) (t.vertex 1) = c.1 t
    rw [hφ, hφ, apply_eq_edgeVal hK e c.1 t,
      edgeVal_eq_inv_mul hK e c.1 c.2 (t.vertex.strictMono (by decide))]
  right_inv ψ := by
    funext k
    change edgeVal hK e (fun t => (Fin.cons (α := fun _ => G) 1 ψ (t.vertex 0))⁻¹ *
      Fin.cons (α := fun _ => G) 1 ψ (t.vertex 1)) 0 k.succ = ψ k
    rw [edgeVal_of_lt hK e _ (Fin.succ_pos k), (vertex_edgeOf hK e 0 k.succ (Fin.succ_pos k)).1,
      (vertex_edgeOf hK e 0 k.succ (Fin.succ_pos k)).2, Fin.cons_zero, Fin.cons_succ, inv_one,
      one_mul]

/-- For a function on the edges whose three values around every triangle, none of them inverted,
have product `1`, the values on the edges between three vertices `a < b < d` satisfy
`c_ab * c_bd * c_ad = 1`. -/
theorem edgeVal_mul_mul (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G)
    (hc : ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) * c (s.edge 0 2 (by decide)) = 1)
    {a b d : Fin 5} (hab : a < b) (hbd : b < d) :
    edgeVal hK e c a b * edgeVal hK e c b d * edgeVal hK e c a d = 1 := by
  have h := hc (triangleOf hK e a b d hab hbd)
  obtain ⟨h0, h1, h2⟩ := vertex_triangleOf hK e a b d hab hbd
  rw [apply_edge hK e c, apply_edge hK e c, apply_edge hK e c, h0, h1, h2] at h
  exact h

/-- Such a function is determined by its values on the four edges that start at the vertex `0`:
the edge from `a` to `b`, for `0 < a < b`, gets `c_0a⁻¹ * c_0b⁻¹`. -/
theorem edgeVal_eq_inv_mul_inv (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G)
    (hc : ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) * c (s.edge 0 2 (by decide)) = 1)
    {a b : Fin 5} (ha : 0 < a) (hab : a < b) :
    edgeVal hK e c a b = (edgeVal hK e c 0 a)⁻¹ * (edgeVal hK e c 0 b)⁻¹ := by
  have h := edgeVal_mul_mul hK e c hc ha hab
  rw [eq_inv_mul_iff_mul_eq, ← mul_eq_one_iff_eq_inv]
  exact h

include hK in
/-- If the product around a triangle is taken without inverting the third edge, the boundary of
the `4`-simplex has fewer than `|G| ^ 4` such functions, as soon as the group has an element
whose square is not `1`: the values `x, 1, 1, 1` on the edges from the vertex `0` do not extend,
because the triangle `123` would give `x⁻¹ * 1 * x⁻¹ = 1`. -/
theorem natCard_mul_mul_eq_one_lt [Finite G] (x : G) (hx : x * x ≠ 1) :
    Nat.card {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
      ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
        c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) *
          c (s.edge 0 2 (by decide)) = 1} < Nat.card G ^ 4 := by
  classical
  have := Fintype.ofFinite G
  have hfin : Finite ((TriangulationB.ofHomeomorph K e).Simplex 1) :=
    Finite.of_injective (fun t : (TriangulationB.ofHomeomorph K e).Simplex 1 => t.1)
      fun _ _ h => Subtype.ext h
  have := Fintype.ofFinite {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
      ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
        c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) *
          c (s.edge 0 2 (by decide)) = 1}
  let f : {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
      ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
        c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) *
          c (s.edge 0 2 (by decide)) = 1} → Fin 4 → G :=
    fun c k => edgeVal hK e c.1 0 k.succ
  have hval : ∀ (c : {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
      ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
        c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) *
          c (s.edge 0 2 (by decide)) = 1}) (k : Fin 4), edgeVal hK e c.1 0 k.succ = f c k :=
    fun _ _ => rfl
  have hinj : Function.Injective f := by
    intro c c' h
    refine Subtype.ext (funext fun t => ?_)
    have hlt : t.vertex 0 < t.vertex 1 := t.vertex.strictMono (by decide)
    have h1 : ∀ a : Fin 5, 0 < a → edgeVal hK e c.1 0 a = edgeVal hK e c'.1 0 a := by
      intro a ha
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha.ne'
      rw [hval, hval, h]
    rw [apply_eq_edgeVal hK e c.1 t, apply_eq_edgeVal hK e c'.1 t]
    rcases eq_or_lt_of_le (Fin.zero_le (t.vertex 0)) with h0 | h0
    · rw [← h0]
      exact h1 _ (h0 ▸ hlt)
    · rw [edgeVal_eq_inv_mul_inv hK e c.1 c.2 h0 hlt,
        edgeVal_eq_inv_mul_inv hK e c'.1 c'.2 h0 hlt, h1 _ h0, h1 _ (h0.trans hlt)]
  have hnot : (Fin.cons x fun _ => 1 : Fin 4 → G) ∉ Set.range f := by
    rintro ⟨c, hc⟩
    have h1 : edgeVal hK e c.1 0 1 = x := congrFun hc 0
    have h2 : edgeVal hK e c.1 0 2 = 1 := congrFun hc 1
    have h3 : edgeVal hK e c.1 0 3 = 1 := congrFun hc 2
    have h := edgeVal_mul_mul hK e c.1 c.2 (a := 1) (b := 2) (d := 3) (by decide) (by decide)
    rw [edgeVal_eq_inv_mul_inv hK e c.1 c.2 (a := 1) (b := 2) (by decide) (by decide),
      edgeVal_eq_inv_mul_inv hK e c.1 c.2 (a := 2) (b := 3) (by decide) (by decide),
      edgeVal_eq_inv_mul_inv hK e c.1 c.2 (a := 1) (b := 3) (by decide) (by decide),
      h1, h2, h3] at h
    simp only [inv_one, mul_one] at h
    exact hx (by rw [← mul_inv_rev] at h; exact inv_eq_one.1 h)
  have h := Fintype.card_lt_of_injective_of_notMem f hinj hnot
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc _ < Fintype.card (Fin 4 → G) := h
    _ = Fintype.card G ^ 4 := by rw [Fintype.card_fun, Fintype.card_fin]

end simplexBoundaryB

namespace filledTriangle

open AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex (Fin 3)}
  (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty) (e : K.stdRealization ≃ₜ X)
  {G : Type*} [Group G]

/-- The filled triangle has no tetrahedron. -/
theorem isEmpty_simplex_three : IsEmpty ((TriangulationB.ofHomeomorph K e).Simplex 3) :=
  ⟨fun s => absurd (s.2.2 ▸ (Finset.card_le_univ s.1).trans_eq (Fintype.card_fin 3))
    (by decide)⟩

/-- The edge of the filled triangle that joins the vertices `a < b`. -/
def edgeOf (a b : Fin 3) (h : a < b) : (TriangulationB.ofHomeomorph K e).Simplex 1 :=
  ⟨{a, b}, (hK _).2 (Finset.insert_nonempty _ _), Finset.card_pair h.ne⟩

/-- The triangle of the filled triangle. -/
def triangle : (TriangulationB.ofHomeomorph K e).Simplex 2 :=
  ⟨Finset.univ, (hK _).2 Finset.univ_nonempty, Finset.card_univ.trans (Fintype.card_fin 3)⟩

/-- The vertices of a triangle of the filled triangle are `0, 1, 2` in this order. -/
theorem vertex_eq (s : (TriangulationB.ofHomeomorph K e).Simplex 2) (i : Fin 3) :
    s.vertex i = i := by
  have hs : s.1 = Finset.univ :=
    Finset.eq_univ_of_card s.1 (s.2.2.trans (Fintype.card_fin 3).symm)
  exact s.vertex_eq_of_strictMono (fun i => i) (fun _ _ h => h)
    (fun i => hs ▸ Finset.mem_univ i) i

/-- The edge of a triangle of the filled triangle between its `i`-th and `j`-th vertices. -/
theorem edge_eq (s : (TriangulationB.ofHomeomorph K e).Simplex 2) (i j : Fin 3) (h : i < j) :
    s.edge i j h = edgeOf hK e i j h :=
  Subtype.ext (by
    change ({s.vertex i, s.vertex j} : Finset (Fin 3)) = {i, j}
    rw [vertex_eq, vertex_eq])

/-- Every edge of the filled triangle is one of the three edges `01`, `12`, `02`. -/
theorem eq_edgeOf (t : (TriangulationB.ofHomeomorph K e).Simplex 1) :
    t = edgeOf hK e 0 1 (by decide) ∨ t = edgeOf hK e 1 2 (by decide) ∨
      t = edgeOf hK e 0 2 (by decide) := by
  have hcases : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by
    decide
  rcases hcases t.1 t.2.2 with ht | ht | ht
  · exact Or.inl (Subtype.ext ht)
  · exact Or.inr (Or.inl (Subtype.ext ht))
  · exact Or.inr (Or.inr (Subtype.ext ht))

/-- The function on the edges of the filled triangle with the values `a`, `b`, `a * b` on the
edges `01`, `12`, `02`. -/
def ofPair (a b : G) (t : (TriangulationB.ofHomeomorph K e).Simplex 1) : G :=
  if t.1 = {0, 1} then a else if t.1 = {1, 2} then b else a * b

/-- The values of `ofPair a b` on the three edges. -/
theorem ofPair_edgeOf (a b : G) :
    ofPair e a b (edgeOf hK e 0 1 (by decide)) = a ∧
      ofPair e a b (edgeOf hK e 1 2 (by decide)) = b ∧
      ofPair e a b (edgeOf hK e 0 2 (by decide)) = a * b := by
  have n12 : ¬ ({1, 2} : Finset (Fin 3)) = {0, 1} := by decide
  have n02 : ¬ ({0, 2} : Finset (Fin 3)) = {0, 1} := by decide
  have n02' : ¬ ({0, 2} : Finset (Fin 3)) = {1, 2} := by decide
  exact ⟨if_pos rfl, (if_neg n12).trans (if_pos rfl), (if_neg n02).trans (if_neg n02')⟩

/-- The functions on the edges of the filled triangle with `c₀₁ * c₁₂ = c₀₂` on the triangle
correspond to the pairs of group elements, the values on the edges `01` and `12`. -/
def flatEquiv : {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
    ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) = c (s.edge 0 2 (by decide))} ≃
      G × G where
  toFun c := (c.1 (edgeOf hK e 0 1 (by decide)), c.1 (edgeOf hK e 1 2 (by decide)))
  invFun p := ⟨ofPair e p.1 p.2, fun s => by
    rw [edge_eq hK e, edge_eq hK e, edge_eq hK e, (ofPair_edgeOf hK e p.1 p.2).1,
      (ofPair_edgeOf hK e p.1 p.2).2.1, (ofPair_edgeOf hK e p.1 p.2).2.2]⟩
  left_inv c := by
    refine Subtype.ext (funext fun t => ?_)
    have hflat := c.2 (triangle hK e)
    rw [edge_eq hK e, edge_eq hK e, edge_eq hK e] at hflat
    have h := ofPair_edgeOf hK e (c.1 (edgeOf hK e 0 1 (by decide)))
      (c.1 (edgeOf hK e 1 2 (by decide)))
    rcases eq_edgeOf hK e t with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.trans hflat
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact (ofPair_edgeOf hK e p.1 p.2).1
    · exact (ofPair_edgeOf hK e p.1 p.2).2.1

end filledTriangle

end TriangulationB
