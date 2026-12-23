import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Canon.Lemmas.Port.Manifold.PL.TopologicalChart
import Canon.Lemmas.TopManifold.Basic
import Canon.Published3.Triangulation.ConedGluing

/-!
# The gluing of a three-manifold complex with coned boundary

The proofs glue the tetrahedra of a complex on a three-manifold with boundary and the cones over its
boundary triangles. This is the official triangulation obtained by coning the boundary, and every
such triangulation is the gluing of the proofs up to the names of the tetrahedra and of their
vertices.

## Main results

* `Published3.Links.ConedGluing.exists_isOwn`: the triangulation of the polyhedron by the complex.
* `Published3.Links.ConedGluing.exists_isConedGluing_iff`: the coned gluings.
-/

namespace Published3.Links.ConedGluing

open Set LowDimensionalTopology.Tower Port Port.TriangleSurface
open SharedLemmasB.FiniteTriangulations (exists_triangulation exists_homeomorph_polyhedron)
open Checks.GluedSimplices (coords coords_nonneg sum_coords)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}

/-- The triangulation `T` of the polyhedron of `K` is that by `K` itself, whose vertices are
numbered by `Φ`. -/
structure IsOwn (T : TriangulationB K.space) (Φ : Fin T.numVertices ↪ E) : Prop where
  /-- The simplices correspond. -/
  mem_faces_iff : ∀ t, t ∈ K.faces ↔ ∃ s ∈ T.faces, s.map Φ = t
  /-- The simplices are those of `K` as sets of points. -/
  simplex_eq : ∀ s ∈ T.faces, T.simplex s = {p | p.1 ∈ convexHull ℝ (s.map Φ : Set E)}

/-- The polyhedron of a finite complex is triangulated by the complex. -/
theorem exists_isOwn (hK : K.faces.Finite) :
    ∃ (T : TriangulationB K.space) (Φ : Fin T.numVertices ↪ E), IsOwn T Φ := by
  obtain ⟨T, Φ, hT⟩ := exists_triangulation (⟨K, .refl _⟩ : SpaceTriangulation K.Polyhedron E) hK
  have h := hT.isPlacement
  obtain ⟨e, he⟩ := exists_homeomorph_polyhedron h
  have : CompactSpace K.Polyhedron := e.compactSpace
  let j : K.Polyhedron → K.space := fun z => z
  have hj : Continuous j := continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 (by fun_prop)
  let φ : K.Polyhedron ≃ₜ K.space := hj.homeoOfEquivCompactToT2 (f := Equiv.refl _)
  refine ⟨.ofHomeomorph T.complex (e.trans φ), ⟨Φ, h.1⟩, fun t => ?_, fun s hs => ?_⟩
  · refine (h.2 t).trans (exists_congr fun s => and_congr_right fun _ => ?_)
    rw [← Finset.coe_inj, Finset.coe_map, eq_comm]
    rfl
  · ext p
    rw [mem_ofPred_eq, Finset.coe_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine (he y).symm ▸ ?_
      rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [hy.2 v hv, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun v _ => hy.1.1 v) ?_
        fun v hv => subset_convexHull ℝ _ (mem_image_of_mem Φ hv)
      rw [← hy.1.2, Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hy.2 v hv]
    · intro hp
      obtain ⟨x, hx⟩ := h.mem_convexHull_iff.1 hp
      have h0 : ∀ v ∉ s, coords x v = 0 := fun v hv => dif_neg hv
      have hy : coords x ∈ AbstractSimplicialComplex.closedFace s :=
        ⟨⟨coords_nonneg x, by rw [← sum_coords x, Finset.sum_subset (Finset.subset_univ s)
          fun v _ hv => h0 v hv]⟩, h0⟩
      refine ⟨⟨_, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩, hy, Subtype.ext ((he _).trans
        ((Finset.sum_subset (Finset.subset_univ s) fun v _ hv => ?_).symm.trans hx))⟩
      exact (congrArg (· • Φ v) (h0 v hv)).trans (zero_smul ℝ _)

variable [FiniteDimensional ℝ E] [DecidableEq E] (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

omit [DecidableEq E] in
include hX in
/-- The polyhedron of the complex is a 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 K.space := by
  have := FiniteDimensional.proper_real E
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  obtain ⟨U, f, hf, hxU⟩ := hX x.1 x.2
  obtain ⟨e, he, -⟩ := hf.exists_halfSpace_chart x
  exact ⟨e, he ▸ hxU⟩

omit [DecidableEq E] in
include hX in
/-- The boundary of the proofs is the official one. -/
theorem mem_boundary_iff (p : K.space) :
    p ∈ TopManifold.boundary 3 K.space ↔ p.1 ∈ plBoundary 3 K.space :=
  ((isTopologicalManifold hX).mem_boundary_iff p).trans
    (mem_plBoundary_iff_mem_manifoldBoundary hX p).symm

variable {T : TriangulationB K.space} {Φ : Fin T.numVertices ↪ E}

include hX in
/-- A triangle lies in a component of the boundary when it is a boundary triangle of the proofs. -/
theorem map_mem_boundaryTriangles_iff (hT : IsOwn T Φ) {r : Finset (Fin T.numVertices)}
    (hr : r ∈ T.faces) (h3 : r.card = 3) : r.map Φ ∈ boundaryTriangles (topFaces hK 3) ↔
      ∃ C : ConnectedComponents (TopManifold.boundary 3 K.space),
        T.simplex r ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) := by
  have hrK : r.map Φ ∈ K.faces := (hT.mem_faces_iff _).2 ⟨r, hr, rfl⟩
  rw [hT.simplex_eq r hr]
  constructor
  · intro hF
    have hb (y : convexHull ℝ (r.map Φ : Set E)) :
        (⟨y, K.convexHull_subset_space hrK y.2⟩ : K.space) ∈ TopManifold.boundary 3 K.space :=
      (mem_boundary_iff hX _).2 (convexHull_subset_plBoundary hK hX hF y.2)
    let f (y : convexHull ℝ (r.map Φ : Set E)) :
        ConnectedComponents (TopManifold.boundary 3 K.space) := .mk ⟨_, hb y⟩
    have hf : Continuous f := ConnectedComponents.continuous_coe.comp
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    have : PreconnectedSpace (convexHull ℝ (r.map Φ : Set E)) :=
      Subtype.preconnectedSpace (convex_convexHull ℝ _).isPreconnected
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hrK
    exact ⟨f ⟨x, subset_convexHull ℝ _ hx⟩, fun p hp => ⟨⟨p, hb ⟨p, hp⟩⟩,
      (isPreconnected_range hf).subsingleton ⟨⟨p, hp⟩, rfl⟩ ⟨_, rfl⟩, rfl⟩⟩
  · rintro ⟨C, hC⟩
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hrK)
    obtain ⟨p, -, hp⟩ := hC (a := ⟨y, openFace_subset_space hrK hy⟩)
      (openFace_subset_convexHull _ hy)
    obtain ⟨u, hu, hru⟩ := exists_boundaryTriangle_superset hK hX hrK hy
      ((mem_boundary_iff hX _).1 (hp ▸ p.2))
    rwa [Finset.eq_of_subset_of_card_le hru (by
      rw [(mem_boundaryTriangles.1 hu).1, Finset.card_map, h3])]

/-- The vertex of the proofs that belongs to a vertex of the official gluing: all cone points have
one name. -/
def toOption (Φ : Fin T.numVertices ↪ E) :
    Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 K.space) → Option E :=
  Sum.elim (fun i => some (Φ i)) fun _ => none

/-- The tetrahedra of the triangulation with its boundary coned, as sets of vertices. -/
def tetrahedra (T : TriangulationB K.space) :
    Set (Set (Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 K.space))) :=
  {s | ∃ q ∈ T.faces, q.card = 4 ∧ s = Sum.inl '' q} ∪
    {s | ∃ r ∈ T.faces, ∃ C, r.card = 3 ∧
      T.simplex r ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) ∧
      s = insert (Sum.inr C) (Sum.inl '' r)}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The vertices of a tetrahedron of the triangulation, in the proofs. -/
theorem image_inl (q : Finset (Fin T.numVertices)) :
    toOption Φ '' (Sum.inl '' q) = ((q.map Φ).map .some : Finset (Option E)) := by
  rw [image_image, Finset.coe_map, Finset.coe_map, image_image]
  rfl

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The vertices of a tetrahedron at a cone point, in the proofs. -/
theorem image_insert (r : Finset (Fin T.numVertices))
    (C : ConnectedComponents (TopManifold.boundary 3 K.space)) :
    toOption Φ '' insert (Sum.inr C) (Sum.inl '' r) = Finset.insertNone (r.map Φ) := by
  rw [image_insert_eq, image_inl]
  ext (_ | x) <;> simp [toOption]

include hX in
/-- The tetrahedra of the proofs are official ones. -/
theorem exists_mem_tetrahedra (hT : IsOwn T Φ) {m : Finset (Option E)} (hm : m ∈ conedTets hK) :
    ∃ s ∈ tetrahedra T, toOption Φ '' s = m := by
  rcases mem_coneFamily.1 hm with ⟨q, hq, rfl⟩ | ⟨F, hF, rfl⟩
  · obtain ⟨hq, h4⟩ := (mem_topFaces hK).1 hq
    obtain ⟨s, hs, rfl⟩ := (hT.mem_faces_iff q).1 hq
    exact ⟨_, Or.inl ⟨s, hs, (Finset.card_map Φ).symm.trans h4, rfl⟩, image_inl s⟩
  · obtain ⟨hFK, h3, -⟩ := (mem_boundaryTriangles_topFaces hK).1 hF
    obtain ⟨r, hr, rfl⟩ := (hT.mem_faces_iff F).1 hFK
    rw [Finset.card_map] at h3
    obtain ⟨C, hC⟩ := (map_mem_boundaryTriangles_iff hK hX hT hr h3).1 hF
    exact ⟨_, Or.inr ⟨r, hr, C, h3, hC, rfl⟩, image_insert r C⟩

include hX in
/-- The official tetrahedra are those of the proofs. -/
theorem exists_image_eq (hT : IsOwn T Φ)
    {s : Set (Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 K.space))}
    (hs : s ∈ tetrahedra T) : ∃ m ∈ conedTets hK, toOption Φ '' s = m := by
  rcases hs with ⟨q, hq, h4, rfl⟩ | ⟨r, hr, C, h3, hC, rfl⟩
  · exact ⟨_, mem_coneFamily.2 (Or.inl ⟨_, (mem_topFaces hK).2 ⟨(hT.mem_faces_iff _).2 ⟨q, hq, rfl⟩,
      (Finset.card_map Φ).trans h4⟩, rfl⟩), image_inl q⟩
  · exact ⟨_, mem_coneFamily.2 (Or.inr ⟨_,
      (map_mem_boundaryTriangles_iff hK hX hT hr h3).2 ⟨C, hC⟩, rfl⟩), image_insert r C⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Different vertices of a tetrahedron have different names in the proofs. -/
theorem injOn_toOption
    {s : Set (Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 K.space))}
    (hs : s ∈ tetrahedra T) : InjOn (toOption Φ) s := by
  rcases hs with ⟨q, -, -, rfl⟩ | ⟨r, -, C, -, -, rfl⟩
  · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    exact congrArg Sum.inl (Φ.injective (Option.some.inj h))
  · rintro _ (rfl | ⟨i, -, rfl⟩) _ (rfl | ⟨j, -, rfl⟩) h
    · rfl
    · exact (Option.some_ne_none _ h.symm).elim
    · exact (Option.some_ne_none _ h).elim
    · exact congrArg Sum.inl (Φ.injective (Option.some.inj h))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A vertex that a tetrahedron joins to the cone point of a component lies in this component. -/
theorem exists_mk_eq (hT : IsOwn T Φ)
    {s : Set (Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 K.space))}
    (hs : s ∈ tetrahedra T) {i : Fin T.numVertices} {C} (hi : Sum.inl i ∈ s) (hC : Sum.inr C ∈ s) :
    ∃ p : TopManifold.boundary 3 K.space, p.1.1 = Φ i ∧ ConnectedComponents.mk p = C := by
  rcases hs with ⟨q, -, -, rfl⟩ | ⟨r, hr, C, -, h, rfl⟩
  · obtain ⟨_, -, h⟩ := hC
    exact absurd h Sum.inl_ne_inr
  · obtain rfl := Sum.inr.inj (hC.resolve_right fun ⟨_, _, h⟩ => Sum.inl_ne_inr h)
    obtain ⟨j, hj, h1⟩ := hi.resolve_left Sum.inl_ne_inr
    obtain rfl := Sum.inl.inj h1
    have hj : Φ j ∈ r.map Φ := Finset.mem_map_of_mem Φ hj
    have hp : (⟨Φ j, K.subset_space ((hT.mem_faces_iff _).2 ⟨r, hr, rfl⟩) hj⟩ : K.space) ∈
        T.simplex r := by
      rw [hT.simplex_eq r hr]
      exact subset_convexHull ℝ _ hj
    obtain ⟨x, hx, hxp⟩ := h hp
    exact ⟨x, congrArg Subtype.val hxp, hx⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A tetrahedron is known by its vertices in the proofs. -/
theorem injOn_image (hT : IsOwn T Φ) : InjOn (toOption Φ '' ·) (tetrahedra T) := by
  have hn (q : Finset (Fin T.numVertices)) (m : Finset E) :
      ((q.map Φ).map .some : Finset (Option E)) ≠ Finset.insertNone m := fun h => by
    have h1 : none ∈ (q.map Φ).map .some := h ▸ Finset.none_mem_insertNone
    simp at h1
  rintro _ (⟨q, -, -, rfl⟩ | ⟨r, hr, C, h3, hC, rfl⟩) _
    (⟨q', -, -, rfl⟩ | ⟨r', -, C', -, hC', rfl⟩) h
  all_goals simp only [image_inl, image_insert, Finset.coe_inj] at h
  · rw [Finset.map_injective Φ (Finset.map_injective _ h)]
  · exact (hn _ _ h).elim
  · exact (hn _ _ h.symm).elim
  · obtain rfl := Finset.map_injective Φ (Finset.insertNone.injective h)
    obtain ⟨i, hi⟩ := T.nonempty_of_mem r hr
    obtain ⟨x, hx, rfl⟩ := exists_mk_eq hT (Or.inr ⟨r, hr, C, h3, hC, rfl⟩)
      (Or.inr ⟨i, hi, rfl⟩) (Or.inl rfl)
    obtain ⟨y, hy, rfl⟩ := exists_mk_eq hT (Or.inr ⟨r, hr, C', h3, hC', rfl⟩)
      (Or.inr ⟨i, hi, rfl⟩) (Or.inl rfl)
    rw [Subtype.ext (Subtype.ext (hx.trans hy.symm))]

/-- The vertices of a face of the coned gluing. -/
theorem image_compl (f : Fin (conedTets hK).card × Fin 4) :
    conedVertex hK hX f.1 '' {f.2}ᶜ = (isClosedFamily_conedTets hK hX).faceSet f := by
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (isClosedFamily_conedTets hK hX).vtx_mem_faceSet.2 hi
  · intro hw
    obtain ⟨i, rfl⟩ := (isClosedFamily_conedTets hK hX).exists_vtx_eq
      ((isClosedFamily_conedTets hK hX).faceSet_subset f hw)
    exact ⟨i, (isClosedFamily_conedTets hK hX).vtx_mem_faceSet.1 hw, rfl⟩

/-- **The coned gluing** of the proofs is a triangulation obtained by coning the boundary. -/
theorem exists_isConedGluing (hT : IsOwn T Φ) : ∃ v, IsConedGluing T (conedGluing hK hX) v := by
  have hm (t : Fin (conedTets hK).card) := exists_mem_tetrahedra hK hX hT
    ((isClosedFamily_conedTets hK hX).member_mem t)
  choose s hs hsm using hm
  have hv (t : Fin (conedTets hK).card) (a : Fin 4) :
      ∃ x ∈ s t, toOption Φ x = conedVertex hK hX t a :=
    (hsm t).ge ((isClosedFamily_conedTets hK hX).vtx_mem t a)
  choose v hvs hv using hv
  have hr (t : Fin (conedTets hK).card) : range (v t) = s t := by
    refine (range_subset_iff.2 (hvs t)).antisymm fun x hx => ?_
    obtain ⟨a, ha⟩ := (isClosedFamily_conedTets hK hX).exists_vtx_eq
      ((hsm t).le (mem_image_of_mem _ hx))
    exact ⟨a, injOn_toOption (hs t) (hvs t a) hx ((hv t a).trans ha)⟩
  refine ⟨v, isTopologicalManifold hX, ⟨fun t _ => ?_, fun t _ t' _ h => ?_, fun x hx => ?_⟩,
    fun f f' hne h => ?_, fun f a ha => ?_⟩
  · exact (congrArg (· ∈ tetrahedra T) (hr t)).mpr (hs t)
  · refine (isClosedFamily_conedTets hK hX).member_injective (Finset.coe_injective ?_)
    rw [← hsm, ← hsm, ← hr, ← hr]
    exact congrArg (toOption Φ '' ·) h
  · obtain ⟨m, hm, hxm⟩ := exists_image_eq hK hX hT hx
    obtain ⟨t, rfl⟩ := (isClosedFamily_conedTets hK hX).exists_member_eq hm
    exact ⟨t, trivial, (hr t).trans (injOn_image hT (hs t) hx ((hsm t).trans hxm.symm))⟩
  · replace h := congrArg (toOption Φ '' ·) h
    simp only [image_image, hv, image_compl, Finset.coe_inj] at h
    exact (isClosedFamily_conedTets hK hX).mate_eq hne.symm h.symm
  · have hc (c : Fin 4) (hc : c ≠ f.2) :
        toOption Φ (v ((conedGluing hK hX).partner f).1 ((conedGluing hK hX).vertexMap f c)) =
          toOption Φ (v f.1 c) := by
      rw [hv, hv, conedVertex_vertexMap hK hX hc]
    have h1 := hc a ha
    rcases hx : v f.1 a with i | C <;> rcases hy :
      v ((conedGluing hK hX).partner f).1 ((conedGluing hK hX).vertexMap f a) with j | C'
    all_goals rw [hx, hy] at h1
    · exact congrArg Sum.inl (Φ.injective (Option.some.inj h1))
    · exact (Option.some_ne_none _ h1.symm).elim
    · exact (Option.some_ne_none _ h1).elim
    · obtain ⟨c, hca, hcf⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a f.2
      have h2 := hc c hcf
      rcases hz : v f.1 c with i | D
      · rcases hw : v ((conedGluing hK hX).partner f).1 ((conedGluing hK hX).vertexMap f c) with
          j | D
        all_goals rw [hz, hw] at h2
        · obtain rfl := Φ.injective (Option.some.inj h2)
          obtain ⟨p, hp, rfl⟩ := exists_mk_eq hT (hs f.1) (hz ▸ hvs f.1 c) (hx ▸ hvs f.1 a)
          obtain ⟨q, hq, rfl⟩ := exists_mk_eq hT (hs _) (hw ▸ hvs _ _) (hy ▸ hvs _ _)
          rw [Subtype.ext (Subtype.ext (hp.trans hq.symm))]
        · exact (Option.some_ne_none _ h2.symm).elim
      · refine absurd (conedVertex_injective hK hX f.1 ?_) hca
        rw [← hv, ← hv, hx, hz]
        rfl

section Renaming

variable {M τ τ' : Type*} [TopologicalSpace M] {T : TriangulationB M} {g : TetrahedralGluing τ}
  {g' : TetrahedralGluing τ'}
  {v : τ → Fin 4 → Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 M)}
  {v' : τ' → Fin 4 → Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 M)}

/-- The four vertices of a tetrahedron are different. -/
theorem vertex_injective (h : IsConedGluing T g v) (t : τ) : Function.Injective (v t) := by
  have h4 : (range (v t)).ncard = 4 := by
    rcases h.bijOn.mapsTo (mem_univ t) with ⟨q, -, h4, hq⟩ | ⟨r, -, C, h3, -, hr⟩
    · refine (congrArg ncard hq).trans ?_
      rw [ncard_image_of_injective _ Sum.inl_injective, ncard_coe_finset, h4]
    · refine (congrArg ncard hr).trans ?_
      rw [ncard_insert_of_notMem (by simp), ncard_image_of_injective _ Sum.inl_injective,
        ncard_coe_finset, h3]
  rw [← image_univ] at h4
  exact injOn_univ.1 (injOn_of_ncard_image_eq (h4.trans (by simp)))

/-- A face has a vertex for each vertex of the face to which it is glued. -/
theorem subset_partner (h : IsConedGluing T g v) (f : τ × Fin 4) :
    v f.1 '' {f.2}ᶜ ⊆ v (g.partner f).1 '' {(g.partner f).2}ᶜ := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨g.vertexMap f a, fun e => ha ?_, h.vertexMap_eq f a ha⟩
  exact (g.vertexMap f).injective (e.trans (g.vertexMap_self f).symm)

/-- Renaming the tetrahedra and their vertices keeps the faces apart. -/
theorem rename_injective (e : τ ≃ τ') (p : τ → Equiv.Perm (Fin 4)) :
    Function.Injective fun f : τ × Fin 4 => (e f.1, p f.1 f.2) := by
  rintro ⟨t, a⟩ ⟨t', a'⟩ h
  obtain rfl := e.injective (congrArg Prod.fst h)
  exact Prod.ext rfl ((p t).injective (congrArg Prod.snd h))

/-- The vertices of a face after renaming. -/
theorem image_rename {e : τ ≃ τ'} {p : τ → Equiv.Perm (Fin 4)}
    (hp : ∀ t a, v' (e t) (p t a) = v t a) (f : τ × Fin 4) :
    v' (e f.1) '' {p f.1 f.2}ᶜ = v f.1 '' {f.2}ᶜ := by
  rw [← image_singleton, ← image_compl_eq (p f.1).bijective, image_image]
  exact image_congr fun a _ => hp f.1 a

/-- Two gluings that arise from one triangulation by coning the boundary are isomorphic. -/
theorem isIso (h : IsConedGluing T g v) (h' : IsConedGluing T g' v') : g.IsIso g' := by
  obtain ⟨e, he⟩ : ∃ e : τ ≃ τ', ∀ t, range (v' (e t)) = range (v t) := by
    refine ⟨(Equiv.Set.univ τ).symm.trans ((h.bijOn.equiv _).trans
      ((h'.bijOn.equiv _).symm.trans (Equiv.Set.univ τ'))), fun t => ?_⟩
    exact congrArg Subtype.val ((h'.bijOn.equiv _).apply_symm_apply (h.bijOn.equiv _ ⟨t, trivial⟩))
  have hp (t : τ) : ∃ p : Equiv.Perm (Fin 4), ∀ a, v' (e t) (p a) = v t a := by
    refine ⟨(Equiv.ofInjective _ (vertex_injective h t)).trans ((Equiv.setCongr (he t).symm).trans
      (Equiv.ofInjective _ (vertex_injective h' (e t))).symm), fun a => ?_⟩
    exact Equiv.apply_ofInjective_symm (vertex_injective h' (e t)) _
  choose p hp using hp
  have hpar (f : τ × Fin 4) : g'.partner (e f.1, p f.1 f.2) =
      (e (g.partner f).1, p (g.partner f).1 (g.partner f).2) := by
    refine h'.partner_eq _ _ (fun e' => g.partner_ne f (rename_injective e p e').symm) ?_
    rw [image_rename hp f, image_rename hp (g.partner f)]
    refine (subset_partner h f).antisymm ?_
    have := subset_partner h (g.partner f)
    rwa [g.partner_partner] at this
  refine ⟨e, p, fun f => ⟨hpar f, Equiv.ext fun b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (p f.1).surjective b
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    show (p f.1)⁻¹ (p f.1 a) = a from (p f.1).symm_apply_apply a]
  by_cases ha : a = f.2
  · rw [ha, g.vertexMap_self]
    exact (g'.vertexMap_self (e f.1, p f.1 f.2)).trans (congrArg Prod.snd (hpar f))
  · have h1 := h'.vertexMap_eq (e f.1, p f.1 f.2) (p f.1 a) fun e' => ha ((p f.1).injective e')
    rw [hpar f] at h1
    refine vertex_injective h' _ (h1.trans ?_)
    rw [hp, hp, h.vertexMap_eq f a ha]

/-- A gluing isomorphic to one that arises by coning the boundary arises in this way. -/
theorem of_isIso (h : IsConedGluing T g' v') (hg : g.IsIso g') : ∃ v, IsConedGluing T g v := by
  obtain ⟨e, p, hep⟩ := hg
  refine ⟨fun t a => v' (e t) (p t a), h.isTopologicalManifold, ?_, fun f f' hne hf => ?_,
    fun f a ha => ?_⟩
  · have hi (t : τ) : range (fun a => v' (e t) (p t a)) = range (v' (e t)) :=
      (p t).surjective.range_comp _
    simp only [hi]
    exact h.bijOn.comp e.bijective.bijOn_univ
  · rw [← image_rename (v' := v') (fun _ _ => rfl) f,
      ← image_rename (v' := v') (fun _ _ => rfl) f'] at hf
    refine rename_injective e p ((hep f).1.symm.trans
      (h.partner_eq (e f.1, p f.1 f.2) (e f'.1, p f'.1 f'.2) ?_ hf))
    exact fun e' => hne (rename_injective e p e')
  · have h1 := h.vertexMap_eq (e f.1, p f.1 f.2) (p f.1 a) fun e' => ha ((p f.1).injective e')
    rw [(hep f).1, (hep f).2] at h1
    simpa using h1

end Renaming

/-- The triangulations obtained by coning the boundary are **the coned gluing** of the proofs, up to
the names of the tetrahedra and of their vertices. -/
theorem exists_isConedGluing_iff (hT : IsOwn T Φ) {τ : Type*} {g : TetrahedralGluing τ} :
    (∃ v, IsConedGluing T g v) ↔ g.IsIso (conedGluing hK hX) := by
  obtain ⟨v, hv⟩ := exists_isConedGluing hK hX hT
  exact ⟨fun ⟨_, h⟩ => isIso h hv, of_isIso hv⟩

end Published3.Links.ConedGluing
