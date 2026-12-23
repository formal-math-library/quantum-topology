/-
Tests for normal surfaces of a triangulation and the vector of their normal coordinates.
-/
import Canon.NormalSurface.Normal
import Canon.NormalSurface.Basic.Sanity

namespace NormalSurface

namespace NormalSanity

open TriangulationB TriangulationB.NormalSurfaceSanity AbstractSimplicialComplex Set

variable {X : Type*} [TopologicalSpace X]

/-! ### The two notions and the ones they are stated through -/

/-- A normal surface in the sense of this file is one in the sense of
`TriangulationB.IsNormalSurface`. -/
theorem isNormal_iff_isNormalSurface (T : TriangulationB X) (S : Set X) :
    IsNormal T S ↔ T.IsNormalSurface S :=
  Iff.rfl

/-- The entries of the vector of normal coordinates are the numbers `T.normalCoord S`. -/
theorem coordinates_eq_natCast (T : TriangulationB X) (S : Set X)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    coordinates T S i = (T.normalCoord S i : ℤ) :=
  rfl

/-! ### The clauses of the definition of a normal surface -/

/-- A normal surface is a compact surface properly embedded in the space. -/
theorem isProperSurface_of_isNormal {T : TriangulationB X} {S : Set X} (h : IsNormal T S) :
    Manifold3.IsProperSurface S :=
  h.1

/-- A normal surface meets each tetrahedron in finitely many pieces, and each piece is a closed,
compact, connected, nonempty subset of that tetrahedron. -/
theorem finite_pieces_of_isNormal {T : TriangulationB X} {S : Set X} (h : IsNormal T S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    (pieces (S ∩ T.simplex s.1)).Finite ∧
      ∀ δ ∈ pieces (S ∩ T.simplex s.1),
        IsClosed δ ∧ IsCompact δ ∧ IsPreconnected δ ∧ δ.Nonempty ∧ δ ⊆ T.simplex s.1 := by
  refine ⟨(h.2.2 s).1, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := (h.2.2 s).2 δ hδ
  exact ⟨isClosed_of_isElementaryDisc hk, isCompact_of_isElementaryDisc hk,
    isPreconnected_of_isElementaryDisc hk, nonempty_of_isElementaryDisc hk,
    subset_simplex_of_isElementaryDisc hk⟩

/-- The pieces of a normal surface in a tetrahedron are pairwise disjoint and cover the part of
the surface in that tetrahedron. -/
theorem disjoint_pieces_of_isNormal {T : TriangulationB X} {S : Set X} (_h : IsNormal T S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    (∀ δ ∈ pieces (S ∩ T.simplex s.1), ∀ δ' ∈ pieces (S ∩ T.simplex s.1),
        (δ ∩ δ').Nonempty → δ = δ') ∧
      ⋃₀ pieces (S ∩ T.simplex s.1) = S ∩ T.simplex s.1 :=
  ⟨fun _ hδ _ hδ' hne => eq_of_mem_pieces_of_inter_nonempty hδ hδ' hne, sUnion_pieces _⟩

/-- The corners of the discs of a normal surface lie on different edges: a piece of the surface in
a tetrahedron meets each edge of the tetrahedron in at most one point, it meets three or four of
the six edges, and it passes through no vertex. -/
theorem corners_of_isNormal {T : TriangulationB X} {S : Set X} (h : IsNormal T S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) {δ : Set X}
    (hδ : δ ∈ pieces (S ∩ T.simplex s.1)) :
    (∀ u ∈ s.1, ∀ v ∈ s.1, u ≠ v → (δ ∩ T.simplex {u, v}).Subsingleton) ∧
      ({e : Finset (Fin T.numVertices) |
          e ⊆ s.1 ∧ e.card = 2 ∧ (δ ∩ T.simplex e).Nonempty}.ncard = 3 ∨
        {e : Finset (Fin T.numVertices) |
          e ⊆ s.1 ∧ e.card = 2 ∧ (δ ∩ T.simplex e).Nonempty}.ncard = 4) ∧
      ∀ v ∈ s.1, δ ∩ T.simplex {v} = ∅ := by
  obtain ⟨k, hk⟩ := (h.2.2 s).2 δ hδ
  refine ⟨fun u hu v hv huv => inter_simplex_pair_subsingleton hk hu hv huv, ?_,
    fun v hv => inter_simplex_singleton_of_isElementaryDisc hk hv⟩
  rw [ncard_edges_of_isElementaryDisc hk]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Normal surfaces -/

/-- The empty set is a normal surface. -/
theorem isNormal_empty (T : TriangulationB X) : IsNormal T ∅ :=
  isNormalSurface_empty T

/-- The four triangles of a tetrahedron: the level set `x v = t` of a barycentric coordinate, for
`0 < t < 1`, is a normal surface of the single tetrahedron. -/
theorem isNormal_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 v = t} :=
  isNormalSurface_level v ht0 ht1

/-- The three quadrilaterals of a tetrahedron are normal surfaces of the single tetrahedron. -/
theorem isNormal_quadrilateral :
    IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 + x.1 1 = 1 / 2} ∧
      IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 + x.1 2 = 1 / 2} ∧
      IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 + x.1 3 = 1 / 2} :=
  isNormalSurface_level_pair

/-- A normal surface need not be connected: two parallel triangles form one. -/
theorem isNormal_parallel :
    IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} :=
  isNormalSurface_parallel

/-- In the ball made of two tetrahedra glued along a triangle, the link of a vertex of that
triangle is a normal surface, with one triangle in each tetrahedron. -/
theorem isNormal_vertexLink :
    IsNormal (TriangulationB.ofComplex twoTetrahedra) {x | x.1 1 = 1 / 2} :=
  isNormalSurface_vertexLink

/-- Taking the square roots of the barycentric coordinates and rescaling them to the sum `1` is
continuous on the tetrahedron. -/
theorem continuousOn_sqrtNormalize :
    ContinuousOn (sqrtNormalize (ι := Fin 4)) (stdSimplex ℝ (Fin 4)) := by
  refine continuousOn_pi.mpr fun i => ContinuousOn.div ?_ ?_ fun x hx => (sum_sqrt_pos hx).ne'
  · fun_prop
  · fun_prop

/-- The homeomorphism of the tetrahedron onto itself that squares the barycentric coordinates
and rescales them to the sum `1`. -/
noncomputable def sqHomeomorph :
    ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization ≃ₜ
      ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization where
  toFun x := ⟨sqNormalize x.1, (Set.ext_iff.mp realization_top _).mpr
    (sqNormalize_mem_stdSimplex (coe_mem_stdSimplex x))⟩
  invFun y := ⟨sqrtNormalize y.1, (Set.ext_iff.mp realization_top _).mpr
    (sqrtNormalize_mem_stdSimplex (coe_mem_stdSimplex y))⟩
  left_inv x := Subtype.ext (sqrtNormalize_sqNormalize (coe_mem_stdSimplex x))
  right_inv y := Subtype.ext (sqNormalize_sqrtNormalize (coe_mem_stdSimplex y))
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_sqNormalize.comp_continuous continuous_subtype_val coe_mem_stdSimplex) _
  continuous_invFun := Continuous.subtype_mk
    (continuousOn_sqrtNormalize.comp_continuous continuous_subtype_val coe_mem_stdSimplex) _

/-- The curved triangle `√(x 0) = √(x 1) + √(x 2) + √(x 3)` is the image of the flat triangle
`x 0 = 1 / 2` under the homeomorphism `sqHomeomorph` of the tetrahedron. -/
theorem image_sqHomeomorph_level :
    sqHomeomorph '' {x | x.1 0 = 1 / 2} = {x | √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3)} := by
  ext y
  rw [Homeomorph.image_eq_preimage_symm]
  have hy := sum_sqrt_pos (coe_mem_stdSimplex y)
  rw [Fin.sum_univ_four] at hy
  have e : (sqHomeomorph.symm y).1 0 = √(y.1 0) / ∑ j, √(y.1 j) := rfl
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [e, Fin.sum_univ_four, div_eq_iff hy.ne']
  constructor <;> intro h <;> linarith

/-- A normal surface need not be flat: its discs are curvilinear.  The curved triangle
`√(x 0) = √(x 1) + √(x 2) + √(x 3)` of the single tetrahedron, with its corners on the three
edges at the vertex `0`, is a normal surface, and it lies in no plane. -/
theorem isNormal_sqrt :
    IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3)} ∧
      ∀ c : Fin 4 → ℝ, c ≠ 0 →
        ¬ {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization |
          √(x.1 0) = √(x.1 1) + √(x.1 2) + √(x.1 3)} ⊆ {x | ∑ i, c i * x.1 i = 0} := by
  refine ⟨isNormalSurface_of_isElementaryDisc_top isElementaryDisc_sqrt.1 ?_,
    isElementaryDisc_sqrt.2⟩
  rw [← image_sqHomeomorph_level]
  exact (Manifold3.isProperSurface_of_isProperDiscRel boundary_realization_top
    (isProperDiscRel_level 0 (t := 1 / 2) (by norm_num) (by norm_num))).image sqHomeomorph

/-! ### Sets that are not normal surfaces -/

/-- A face of the tetrahedron is not a normal surface: it lies in the boundary. -/
theorem not_isNormal_face :
    ¬ IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = 0} :=
  not_isNormalSurface_face

/-- The flat disc `x 0 = x 1` is properly embedded in the tetrahedron, but it is not a normal
surface: it passes through two vertices. -/
theorem not_isNormal_diagonal :
    ¬ IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = x.1 1} :=
  not_isNormalSurface_diagonal

/-- The whole tetrahedron is not a normal surface. -/
theorem not_isNormal_univ :
    ¬ IsNormal (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))) univ :=
  not_isNormalSurface_univ

/-! ### Normal coordinates -/

/-- No normal coordinate is negative. -/
theorem coordinates_nonneg (T : TriangulationB X) (S : Set X)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    0 ≤ coordinates T S i :=
  Int.natCast_nonneg _

/-- With `t` tetrahedra the vector of normal coordinates has `7 * t` entries. -/
theorem card_index (T : TriangulationB X) :
    Nat.card ({s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) =
      7 * Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := by
  rw [Nat.card_prod, Nat.card_fin, Nat.mul_comm]

/-- The normal coordinates of the empty surface vanish. -/
theorem coordinates_empty (T : TriangulationB X) : coordinates T ∅ = 0 := by
  funext i
  unfold coordinates
  rw [normalCoord_empty]
  rfl

/-- The triangle `x 0 = 1 / 2` of a single tetrahedron has the coordinates
`(1, 0, 0, 0, 0, 0, 0)`. -/
theorem coordinates_level_zero :
    coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = 1 / 2} = Pi.single (tetTop, 0) 1 := by
  funext i
  unfold coordinates
  rw [normalCoord_level_zero]
  by_cases hi : i = (tetTop, 0)
  · subst hi
    simp
  · simp [hi]

/-- The triangle `x v = t` that cuts off the vertex `v` of a single tetrahedron has one
coordinate `1`, at the triangle type of `v`, and the others `0`. -/
theorem coordinates_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 v = t} = Pi.single (tetTop, Fin.castLE (by norm_num) v) 1 := by
  funext i
  unfold coordinates
  rw [normalCoord_level v ht0 ht1]
  by_cases hi : i = (tetTop, Fin.castLE (by norm_num) v)
  · subst hi
    simp
  · simp [hi]

/-- The quadrilateral that separates the vertices `0, 1` from `2, 3` has one coordinate `1`, at
the type `4`; the one that separates `0, 3` from `1, 2` has it at the type `6`. -/
theorem coordinates_quadrilateral :
    coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 + x.1 1 = 1 / 2} = Pi.single (tetTop, 4) 1 ∧
      coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 + x.1 3 = 1 / 2} = Pi.single (tetTop, 6) 1 := by
  refine ⟨?_, ?_⟩
  · funext i
    unfold coordinates
    rw [normalCoord_level_pair.1]
    by_cases hi : i = (tetTop, 4)
    · subst hi
      simp
    · simp [hi]
  · funext i
    unfold coordinates
    rw [normalCoord_level_pair.2.2]
    by_cases hi : i = (tetTop, 6)
    · subst hi
      simp
    · simp [hi]

/-- The quadrilateral that separates the vertices `0, 2` from `1, 3` has one coordinate `1`, at
the type `5`: the three quadrilaterals of a tetrahedron have the three types `4`, `5`, `6`. -/
theorem coordinates_quadrilateral_middle :
    coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 + x.1 2 = 1 / 2} = Pi.single (tetTop, 5) 1 := by
  funext i
  unfold coordinates
  rw [normalCoord_level_pair.2.1]
  by_cases hi : i = (tetTop, 5)
  · subst hi
    simp
  · simp [hi]

/-- Every disc is counted: two parallel triangles at the vertex `0` have the coordinates
`(2, 0, 0, 0, 0, 0, 0)`. -/
theorem coordinates_parallel :
    coordinates (TriangulationB.ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} = Pi.single (tetTop, 0) 2 := by
  funext i
  unfold coordinates
  rw [normalCoord_parallel]
  by_cases hi : i = (tetTop, 0)
  · subst hi
    simp
  · simp [hi]

/-- The coordinates of the link of a vertex in two glued tetrahedra: one triangle of type `1` in
the first tetrahedron and one triangle of type `0` in the second one. -/
theorem coordinates_vertexLink :
    coordinates (TriangulationB.ofComplex twoTetrahedra) {x | x.1 1 = 1 / 2} =
      Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 := by
  funext i
  unfold coordinates
  rw [normalCoord_vertexLink]
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The coordinates of a normal surface in a tetrahedron add up to the number of its discs in that
tetrahedron. -/
theorem sum_coordinates {T : TriangulationB X} {S : Set X} (h : IsNormal T S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    ∑ k : Fin 7, coordinates T S (s, k) = ((pieces (S ∩ T.simplex s.1)).ncard : ℤ) := by
  unfold coordinates
  rw [← sum_normalCoord h s]
  push_cast
  rfl

/-- The vector of the normal coordinates of a normal surface satisfies the matching conditions:
it lies in the Haken cone of the triangulation. -/
theorem coordinates_mem_hakenCone {T : TriangulationB X} {S : Set X} (h : IsNormal T S) :
    (fun i => (coordinates T S i : ℝ)) ∈ hakenCone T.complex := by
  have h' := normalCoord_mem_hakenCone h
  convert h' using 2
  unfold coordinates
  push_cast
  rfl

/-- A set has discs of at most one quadrilateral type in a tetrahedron. -/
theorem coordinates_eq_zero_or_of_ne (T : TriangulationB X) (S : Set X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) {k k' : Fin 7}
    (hk : 4 ≤ (k : ℕ)) (hk' : 4 ≤ (k' : ℕ)) (hne : k ≠ k') :
    coordinates T S (s, k) = 0 ∨ coordinates T S (s, k') = 0 := by
  unfold coordinates
  rcases normalCoord_eq_zero_or_of_ne T S s hk hk' hne with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

/-- The link of a vertex in two glued tetrahedra is a vertex surface: its vector of normal
coordinates is a minimal vertex solution of the Haken cone. -/
theorem isMinimalVertexSolution_coordinates_vertexLink :
    IsMinimalVertexSolution (hakenCone twoTetrahedra)
      (coordinates (TriangulationB.ofComplex twoTetrahedra) {x | x.1 1 = 1 / 2}) :=
  isMinimalVertexSolution_normalCoord_vertexLink

/-! ### Proper embedding -/

/-- Two tetrahedra with a common edge: the set `x 1 = 1 / 2` meets each of them in one elementary
disc, a triangle, but the two triangles have a single point in common, and the set is not a
surface near that point.  So it is not a normal surface. -/
theorem not_isNormal_hingedLink :
    (TriangulationB.ofComplex hingedTetrahedra).IsElementaryDisc hingeA 1
        ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex hingedTetrahedra).simplex hingeA.1) ∧
      (TriangulationB.ofComplex hingedTetrahedra).IsElementaryDisc hingeB 0
        ({x | x.1 1 = 1 / 2} ∩ (TriangulationB.ofComplex hingedTetrahedra).simplex hingeB.1) ∧
      ¬ IsNormal (TriangulationB.ofComplex hingedTetrahedra) {x | x.1 1 = 1 / 2} :=
  ⟨isElementaryDisc_hingedLink.1, isElementaryDisc_hingedLink.2, not_isNormalSurface_hingedLink⟩

/-- The part in the first tetrahedron of the link of the vertex `1` in the two glued tetrahedra:
the points with `x 1 = 1 / 2` and `x 4 = 0`. -/
theorem vertexLink_inter_simplex_tetA :
    ({x | x.1 1 = 1 / 2} : Set ↥twoTetrahedra.stdRealization) ∩
        (TriangulationB.ofComplex twoTetrahedra).simplex tetA.1 =
      {x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} := by
  rw [simplex_ofComplex]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.2 4 (by decide)⟩
  · rintro ⟨h1, h4⟩
    refine ⟨h1, (mem_realization_twoTetrahedra.mp x.2).1, fun i hi => ?_⟩
    fin_cases i <;> first | exact h4 | exact absurd (by decide) hi

/-- A disc that is not properly embedded.  In the ball made of two tetrahedra glued along a
triangle, take only the triangle of the link of the vertex `1` that lies in the first
tetrahedron.  It is an elementary disc of that tetrahedron and a compact disc, but one of its
sides runs inside the common triangle, through interior points of the ball, so its boundary does
not lie in the boundary of the ball: it is not properly embedded, and it is not a normal
surface. -/
theorem not_isNormal_halfVertexLink :
    (TriangulationB.ofComplex twoTetrahedra).IsElementaryDisc tetA 1
        {x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} ∧
      ¬ Manifold3.IsProperSurface
        ({x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} : Set ↥twoTetrahedra.stdRealization) ∧
      ¬ IsNormal (TriangulationB.ofComplex twoTetrahedra) {x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} := by
  have hproper : ¬ Manifold3.IsProperSurface
      ({x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} : Set ↥twoTetrahedra.stdRealization) := by
    -- the triangle as the image of the standard triangle
    have hmem : ∀ y : stdSimplex ℝ (Fin 3),
        (![y.1 0 / 2, 1 / 2, y.1 1 / 2, y.1 2 / 2, 0] : Fin 5 → ℝ) ∈
          twoTetrahedra.stdRealization := by
      intro y
      have h0 := y.2.1 0; have h1 := y.2.1 1; have h2 := y.2.1 2
      have hs := y.2.2
      rw [Fin.sum_univ_three] at hs
      refine mem_realization_twoTetrahedra.mpr ⟨⟨fun i => ?_, ?_⟩, Or.inr rfl⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_five]
        linarith
    set g : stdSimplex ℝ (Fin 3) → ↥twoTetrahedra.stdRealization := fun y => ⟨_, hmem y⟩ with hg
    have hcont : Continuous g := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_subtype_val).div_const _
      · exact continuous_const
      · exact ((continuous_apply 1).comp continuous_subtype_val).div_const _
      · exact ((continuous_apply 2).comp continuous_subtype_val).div_const _
      · exact continuous_const
    have hinj : Function.Injective g := by
      intro y y' h
      have h' : (![y.1 0 / 2, 1 / 2, y.1 1 / 2, y.1 2 / 2, 0] : Fin 5 → ℝ) =
          ![y'.1 0 / 2, 1 / 2, y'.1 1 / 2, y'.1 2 / 2, 0] := congrArg Subtype.val h
      have e0 := congrFun h' 0
      have e2 := congrFun h' 2
      have e3 := congrFun h' 3
      simp at e0 e2 e3
      apply Subtype.ext
      funext j
      fin_cases j
      · exact e0
      · exact e2
      · exact e3
    have hrange : range g = {x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h4⟩
        obtain ⟨⟨hnn, hsum⟩, -⟩ := mem_realization_twoTetrahedra.mp x.2
        rw [Fin.sum_univ_five] at hsum
        have h1' : x.1 1 = 1 / 2 := h1
        have h4' : x.1 4 = 0 := h4
        refine ⟨⟨![2 * x.1 0, 2 * x.1 2, 2 * x.1 3], fun j => ?_, ?_⟩, ?_⟩
        · fin_cases j <;> simp <;> [exact hnn 0; exact hnn 2; exact hnn 3]
        · rw [Fin.sum_univ_three]
          simp
          linarith
        · apply Subtype.ext
          funext i
          fin_cases i <;> simp [hg] <;> linarith
    obtain ⟨e, he⟩ := exists_homeomorph_stdSimplex_closedBall
    have hf : Topology.IsEmbedding (g ∘ e.symm) :=
      ((hcont.comp e.symm.continuous).isClosedEmbedding
        (hinj.comp e.symm.injective)).isEmbedding
    have hrange' : range (g ∘ e.symm) = {x | x.1 1 = 1 / 2 ∧ x.1 4 = 0} := by
      rw [range_comp, e.symm.surjective.range_eq, image_univ, hrange]
    intro hS
    rw [← hrange'] at hS
    have hpre := (Manifold3.isProperSurface_range_iff hf).mp hS
    -- the midpoint of the side on the common triangle
    have hy0 : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp
      · rw [Fin.sum_univ_three]
        simp
        norm_num
    have hz : e ⟨_, hy0⟩ ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
      (he ⟨_, hy0⟩).mpr ⟨0, rfl⟩
    rw [← hpre, mem_preimage, Function.comp_apply, e.symm_apply_apply,
      boundary_twoTetrahedra] at hz
    have h1 : (g ⟨_, hy0⟩).1 1 = 1 / 2 := rfl
    have h2 : (g ⟨_, hy0⟩).1 2 = 1 / 2 / 2 := rfl
    have h3 : (g ⟨_, hy0⟩).1 3 = 1 / 2 / 2 := rfl
    rcases hz with h | h | h
    · rw [h1] at h; norm_num at h
    · rw [h2] at h; norm_num at h
    · rw [h3] at h; norm_num at h
  refine ⟨?_, hproper, fun h => hproper (isProperSurface_of_isNormal h)⟩
  rw [← vertexLink_inter_simplex_tetA]
  exact isElementaryDisc_vertexLink.1

end NormalSanity

end NormalSurface
