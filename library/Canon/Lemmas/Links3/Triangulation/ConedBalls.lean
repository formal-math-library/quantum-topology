/-
Two triangulated balls, and the gluing of tetrahedra that arises by coning their boundaries.
-/
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Two triangulated balls

A ball is triangulated by four tetrahedra around its centre.  Two such balls form a 3-manifold whose
boundary has two components.  Coning these gives a gluing of sixteen tetrahedra, eight for each
ball.

## Main definitions

* `Published3.Links.ConedBalls.twoBalls`: the triangulation of the two balls.
* `Published3.Links.ConedBalls.gluing`: the gluing of sixteen tetrahedra.
* `Published3.Links.ConedBalls.vertex`: its vertices.
-/

namespace Published3.Links.ConedBalls

open Metric Set TopManifold AbstractSimplicialComplex

noncomputable section

/-- The closed unit ball. -/
abbrev Ball : Type :=
  closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A simplex of a triangulation is not empty. -/
theorem simplex_nonempty {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) : (T.simplex s).Nonempty := by
  obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
  have h : (Pi.single i 1 : Fin T.numVertices → ℝ) ∈ closedFace s :=
    ⟨single_mem_stdSimplex ℝ i, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _⟩
  exact ⟨_, ⟨_, mem_iUnion₂.2 ⟨s, hs, h⟩⟩, h, rfl⟩

/-- The ball as one tetrahedron. -/
abbrev tetrahedron : TriangulationB Ball :=
  .ofHomeomorph ⊤ ((Homeomorph.setCongr NormalSurface.realization_top).trans
    (SimplexBall.nonempty_homeomorph_closedBall 3).some)

/-- A point of the tetrahedron lies on the boundary of the ball when a coordinate vanishes. -/
theorem toHomeomorph_tetrahedron_mem_iff
    (x : (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) :
    tetrahedron.toHomeomorph x ∈ boundary 3 Ball ↔ ∃ j, x.1 j = 0 := by
  have h := Set.ext_iff.1 (preimage_boundary (n := 3) tetrahedron.toHomeomorph) x
  exact h.trans (Set.ext_iff.1 NormalSurface.boundary_realization_top x)

/-- The ball as four tetrahedra around its centre. -/
abbrev ball : TriangulationB Ball :=
  tetrahedron.stellar Finset.univ Finset.univ_nonempty (by decide)
    fun _ _ h => Finset.univ_subset_iff.1 h

/-- The vertices of a simplex of the ball without the centre. -/
theorem exists_notMem_of_mem_faces {r : Finset (Fin 5)} (hr : r ∈ ball.faces)
    (h : Fin.last 4 ∉ r) : ∃ t : Finset (Fin 4), r = t.map Fin.castSuccEmb ∧ ∃ j, j ∉ t := by
  rcases hr with ⟨t, -, ht, rfl⟩ | ⟨t, -, rfl⟩
  · exact ⟨t, rfl, by simpa [Finset.subset_iff] using ht⟩
  · exact absurd (Finset.mem_insert_self _ _) h

/-- A point of the ball lies on the boundary when the centre and another vertex have weight zero. -/
theorem toHomeomorph_ball_mem_iff (x : Fin 5 → ℝ) (hx : x ∈ ⋃ s ∈ ball.faces, closedFace s) :
    ball.toHomeomorph ⟨x, hx⟩ ∈ boundary 3 Ball ↔
      ∃ j : Fin 4, x j.castSucc + x (Fin.last 4) / 4 = 0 := by
  refine (toHomeomorph_tetrahedron_mem_iff _).trans (exists_congr fun j => ?_)
  change stellarMap Finset.univ x j = 0 ↔ _
  rw [stellarMap, if_pos (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A simplex of the ball lies in the boundary when the centre is none of its vertices. -/
theorem simplex_ball_subset_iff {r : Finset (Fin 5)} (hr : r ∈ ball.faces) :
    ball.simplex r ⊆ boundary 3 Ball ↔ Fin.last 4 ∉ r := by
  constructor
  · intro h hl
    have hs : (Pi.single (Fin.last 4) 1 : Fin 5 → ℝ) ∈ closedFace r :=
      ⟨single_mem_stdSimplex ℝ _, fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hi hl) _⟩
    obtain ⟨j, hj⟩ := (toHomeomorph_ball_mem_iff _ (mem_iUnion₂.2 ⟨r, hr, hs⟩)).1 (h ⟨_, hs, rfl⟩)
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j), Pi.single_eq_same] at hj
    norm_num at hj
  · rintro h _ ⟨⟨x, hx'⟩, hx, rfl⟩
    obtain ⟨t, rfl, j, hj⟩ := exists_notMem_of_mem_faces hr h
    have h1 : x j.castSucc = 0 := hx.2 _ fun h' => hj ((Finset.mem_map' Fin.castSuccEmb).1 h')
    have h2 : x (Fin.last 4) = 0 := hx.2 _ h
    exact (toHomeomorph_ball_mem_iff x hx').2 ⟨j, by rw [h1, h2, zero_div, add_zero]⟩

/-- The two balls. -/
abbrev twoBalls : TriangulationB (Ball ⊕ Ball) :=
  ball.sum ball

/-- The inclusion of one of the balls. -/
def incl : Bool → Ball → Ball ⊕ Ball
  | false => Sum.inl
  | true => Sum.inr

/-- The vertices of one of the balls. -/
def emb : Bool → Fin 5 ↪ Fin twoBalls.numVertices
  | false => Fin.castAddEmb 5
  | true => Fin.natAddEmb 5

/-- The simplices of the two balls are those of the first and of the second. -/
theorem mem_faces_twoBalls {r : Finset (Fin twoBalls.numVertices)} :
    r ∈ twoBalls.faces ↔ ∃ s, ∃ q ∈ ball.faces, q.map (emb s) = r := by
  rw [Bool.exists_bool]
  rfl

/-- A simplex of one of the balls, as a simplex of both. -/
theorem simplex_twoBalls (s : Bool) {q : Finset (Fin 5)} (hq : q ∈ ball.faces) :
    twoBalls.simplex (q.map (emb s)) = incl s '' ball.simplex q := by
  ext p
  constructor
  · rintro ⟨⟨z, hz⟩, hzq, rfl⟩
    cases s
    · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_append_zero_of_mem_closedFace hzq
      exact ⟨_, ⟨⟨x, mem_iUnion₂.2 ⟨q, hq, hx⟩⟩, hx, rfl⟩, (ball.sum_toHomeomorph_inl ball _).symm⟩
    · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_zero_append_of_mem_closedFace hzq
      exact ⟨_, ⟨⟨x, mem_iUnion₂.2 ⟨q, hq, hx⟩⟩, hx, rfl⟩, (ball.sum_toHomeomorph_inr ball _).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    cases s
    · exact ⟨_, TriangulationB.append_zero_mem_closedFace hx, ball.sum_toHomeomorph_inl ball x⟩
    · exact ⟨_, TriangulationB.zero_append_mem_closedFace hx, ball.sum_toHomeomorph_inr ball x⟩

/-- The boundary of the two balls. -/
theorem incl_mem_boundary_iff (s : Bool) (x : Ball) :
    incl s x ∈ boundary 3 (Ball ⊕ Ball) ↔ x ∈ boundary 3 Ball := by
  cases s
  · exact mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inl x
  · exact mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inr x

/-- A point on the boundary of the ball. -/
def pole : Ball :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The pole is a boundary point. -/
theorem pole_mem_boundary : pole ∈ boundary 3 Ball := by
  rw [boundary_closedBall]
  simp [pole]

/-- The component of the boundary that belongs to one of the balls. -/
def component (s : Bool) : ConnectedComponents (boundary 3 (Ball ⊕ Ball)) :=
  .mk ⟨incl s pole, (incl_mem_boundary_iff s pole).2 pole_mem_boundary⟩

/-- The inclusions of the balls are continuous. -/
theorem continuous_incl : ∀ s, Continuous (incl s)
  | false => continuous_inl
  | true => continuous_inr

/-- The boundary points of one of the balls lie in one component. -/
theorem mk_incl (s : Bool) {x : Ball} (hx : x ∈ boundary 3 Ball) :
    ConnectedComponents.mk ⟨incl s x, (incl_mem_boundary_iff s x).2 hx⟩ = component s := by
  have hb (x : Ball) : x ∈ boundary 3 Ball ↔ x.1 ∈ sphere 0 1 := by
    rw [boundary_closedBall, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 1)
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ConnectedComponents.mk (⟨incl s ⟨y, sphere_subset_closedBall y.2⟩,
        (incl_mem_boundary_iff s _).2 ((hb _).2 y.2)⟩ : boundary 3 (Ball ⊕ Ball)) :=
    ConnectedComponents.continuous_coe.comp
      (((continuous_incl s).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  exact (isPreconnected_range hc).subsingleton ⟨⟨x, (hb x).1 hx⟩, rfl⟩
    ⟨⟨pole, (hb pole).1 pole_mem_boundary⟩, rfl⟩

/-- The two components are different. -/
theorem component_injective : Function.Injective component := by
  have hc : Continuous fun p : boundary 3 (Ball ⊕ Ball) => p.1.isRight :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isRight : Ball ⊕ Ball → Bool)).comp continuous_subtype_val
  have hs (s : Bool) : hc.connectedComponentsLift (component s) = s := by
    refine (hc.connectedComponentsLift_apply_coe _).trans ?_
    cases s <;> rfl
  exact Function.LeftInverse.injective hs

/-- The simplices in a component of the boundary are those of one ball without the centre. -/
theorem simplex_subset_component_iff (s : Bool) {q : Finset (Fin 5)} (hq : q ∈ ball.faces)
    (C : ConnectedComponents (boundary 3 (Ball ⊕ Ball))) :
    twoBalls.simplex (q.map (emb s)) ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) ↔
      Fin.last 4 ∉ q ∧ C = component s := by
  rw [← simplex_ball_subset_iff hq, simplex_twoBalls s hq, image_subset_iff]
  constructor
  · intro h
    have hb : ball.simplex q ⊆ boundary 3 Ball := fun x hx => by
      obtain ⟨y, -, hy⟩ := h hx
      exact (incl_mem_boundary_iff s x).1 (hy ▸ y.2)
    obtain ⟨x, hx⟩ := simplex_nonempty ball hq
    obtain ⟨y, rfl, hy⟩ := h hx
    exact ⟨hb, (congrArg ConnectedComponents.mk (Subtype.ext hy)).trans (mk_incl s (hb hx))⟩
  · rintro ⟨h, rfl⟩ x hx
    exact ⟨⟨incl s x, (incl_mem_boundary_iff s x).2 (h hx)⟩, mk_incl s (h hx), rfl⟩

/-- The tetrahedra of the coned balls: for each ball, each side of its boundary and each triangle of
the boundary, which is numbered by the vertex that it misses. -/
abbrev Tetrahedron : Type :=
  (Fin 4 × Bool) × Bool

/-- The gluing of sixteen tetrahedra. -/
def gluing : TetrahedralGluing Tetrahedron where
  partner f := ((if f.2 = f.1.1.1 then (f.1.1.1, !f.1.1.2) else (f.2, f.1.1.2), f.1.2), f.1.1.1)
  vertexMap f := Equiv.swap f.1.1.1 f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The names of the vertices of a tetrahedron: the vertex of a triangle, or the centre or cone
point to which it is joined, and the ball. -/
def name (t : Tetrahedron) (a : Fin 4) : (Fin 4 ⊕ Bool) × Bool :=
  (if a = t.1.1 then .inr t.1.2 else .inl a, t.2)

/-- The vertex with a given name. -/
def place : (Fin 4 ⊕ Bool) × Bool →
    Fin twoBalls.numVertices ⊕ ConnectedComponents (boundary 3 (Ball ⊕ Ball))
  | (.inl a, s) => .inl (emb s a.castSucc)
  | (.inr true, s) => .inl (emb s (Fin.last 4))
  | (.inr false, s) => .inr (component s)

/-- Different names belong to different vertices. -/
theorem place_injective : Function.Injective place := by
  have he : ∀ s i s' i', emb s i = emb s' i' → s = s' ∧ i = i' := by decide
  rintro ⟨a | _ | _, s⟩ ⟨a' | _ | _, s'⟩ h
  · obtain ⟨rfl, h1⟩ := he _ _ _ _ (Sum.inl.inj h)
    rw [Fin.castSucc_injective 4 h1]
  · exact absurd h Sum.inl_ne_inr
  · exact absurd (he _ _ _ _ (Sum.inl.inj h)).2 (Fin.castSucc_ne_last a)
  · exact absurd h Sum.inr_ne_inl
  · rw [component_injective (Sum.inr.inj h)]
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (he _ _ _ _ (Sum.inl.inj h)).2 (Fin.castSucc_ne_last a').symm
  · exact absurd h Sum.inl_ne_inr
  · rw [(he _ _ _ _ (Sum.inl.inj h)).1]

/-- The vertices of the tetrahedra. -/
def vertex (t : Tetrahedron) (a : Fin 4) :
    Fin twoBalls.numVertices ⊕ ConnectedComponents (boundary 3 (Ball ⊕ Ball)) :=
  place (name t a)

/-- The corner of a tetrahedron at the centre of a ball or at a cone point. -/
theorem vertex_self (i : Fin 4) (b s : Bool) : vertex ((i, b), s) i = place (.inr b, s) :=
  congrArg place (Prod.ext (if_pos rfl) rfl)

/-- The other corners of a tetrahedron. -/
theorem vertex_of_ne {i a : Fin 4} (h : a ≠ i) (b s : Bool) :
    vertex ((i, b), s) a = .inl (emb s a.castSucc) :=
  congrArg place (Prod.ext (if_neg h) rfl : name ((i, b), s) a = (.inl a, s))

/-- The vertices of a tetrahedron: a centre or cone point and a triangle. -/
theorem range_vertex (i : Fin 4) (b s : Bool) : range (vertex ((i, b), s)) =
    insert (place (.inr b, s)) (Sum.inl ''
      (((Finset.univ.erase i).map Fin.castSuccEmb).map (emb s) :
        Set (Fin twoBalls.numVertices))) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    by_cases h : a = i
    · exact Or.inl (h ▸ vertex_self a b s)
    · exact Or.inr ⟨_, Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _
        (Finset.mem_erase.2 ⟨h, Finset.mem_univ a⟩)), (vertex_of_ne h b s).symm⟩
  · rintro (rfl | ⟨_, hx, rfl⟩)
    · exact ⟨i, vertex_self i b s⟩
    · obtain ⟨_, hy, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨a, vertex_of_ne (Finset.ne_of_mem_erase ha) b s⟩

/-- The vertices of a tetrahedron around the centre of a ball. -/
theorem range_vertex_true (i : Fin 4) (s : Bool) : range (vertex ((i, true), s)) = Sum.inl ''
    ((insert (Fin.last 4) ((Finset.univ.erase i).map Fin.castSuccEmb)).map (emb s) :
      Set (Fin twoBalls.numVertices)) := by
  rw [range_vertex, Finset.map_insert, Finset.coe_insert, image_insert_eq]
  rfl

/-- Three vertices of a tetrahedron are all except one. -/
theorem exists_eq_erase : ∀ t : Finset (Fin 4), t.card = 3 → ∃ i, t = Finset.univ.erase i := by
  decide

/-- The tetrahedra are those of the two balls and the cones over their boundary triangles. -/
theorem bijOn_vertex : BijOn (fun t => range (vertex t)) univ
    ({s | ∃ q ∈ twoBalls.faces, q.card = 4 ∧ s = Sum.inl '' q} ∪
      {s | ∃ r ∈ twoBalls.faces, ∃ C, r.card = 3 ∧
        twoBalls.simplex r ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) ∧
        s = insert (Sum.inr C) (Sum.inl '' r)}) := by
  have hc (i : Fin 4) : (Finset.univ.erase i).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hl (t : Finset (Fin 4)) : Fin.last 4 ∉ t.map Fin.castSuccEmb := fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
    exact Fin.castSucc_ne_last a ha
  have ht (i : Fin 4) : (Finset.univ.erase i).map Fin.castSuccEmb ∈ ball.faces :=
    Or.inl ⟨_, Finset.card_pos.1 (by rw [hc]; norm_num), fun h =>
      Finset.notMem_erase i _ (h (Finset.mem_univ i)), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨i, _ | _⟩, s⟩ -
    · refine Or.inr ⟨_, mem_faces_twoBalls.2 ⟨s, _, ht i, rfl⟩, component s, ?_,
        (simplex_subset_component_iff s (ht i) _).2 ⟨hl _, rfl⟩, range_vertex i false s⟩
      rw [Finset.card_map, Finset.card_map, hc]
    · refine Or.inl ⟨_, mem_faces_twoBalls.2 ⟨s, _, Or.inr ⟨_, Finset.erase_ssubset
        (Finset.mem_univ i), rfl⟩, rfl⟩, ?_, range_vertex_true i s⟩
      rw [Finset.card_map, Finset.card_insert_of_notMem (hl _), Finset.card_map, hc]
  · rintro t - t' - h
    have key : ∀ t t', Finset.univ.image (name t) = Finset.univ.image (name t') → t = t' := by
      decide
    refine key t t' (Finset.coe_injective (place_injective.image_injective ?_))
    rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ, image_univ, ← range_comp,
      ← range_comp]
    exact h
  · rintro _ (⟨q', hq', h4, rfl⟩ | ⟨r, hr, C, h3, hC, rfl⟩)
    · obtain ⟨s, q, ⟨t, -, ht, rfl⟩ | ⟨t, -, rfl⟩, rfl⟩ := mem_faces_twoBalls.1 hq'
      · rw [Finset.card_map, Finset.card_map] at h4
        exact absurd ((Finset.card_eq_iff_eq_univ t).1 h4).ge ht
      · rw [Finset.card_map, Finset.card_insert_of_notMem (hl _), Finset.card_map] at h4
        obtain ⟨i, rfl⟩ := exists_eq_erase t (Nat.succ_injective h4)
        exact ⟨((i, true), s), trivial, range_vertex_true i s⟩
    · obtain ⟨s, q, hq, rfl⟩ := mem_faces_twoBalls.1 hr
      obtain ⟨h, rfl⟩ := (simplex_subset_component_iff s hq C).1 hC
      obtain ⟨t, rfl, -⟩ := exists_notMem_of_mem_faces hq h
      rw [Finset.card_map, Finset.card_map] at h3
      obtain ⟨i, rfl⟩ := exists_eq_erase t h3
      exact ⟨((i, false), s), trivial, range_vertex i false s⟩

/-- A triangle that a tetrahedron joins to a cone point lies in the component of this point. -/
theorem simplex_subset_of_range_eq {t : Tetrahedron} {r : Finset (Fin twoBalls.numVertices)}
    {C : ConnectedComponents (boundary 3 (Ball ⊕ Ball))}
    (h : range (vertex t) = insert (Sum.inr C) (Sum.inl '' r)) :
    twoBalls.simplex r ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) := by
  rcases bijOn_vertex.mapsTo (mem_univ t) with ⟨q, -, -, hq⟩ | ⟨r', -, C', -, hC', hr'⟩
  · simpa using (h.symm.trans hq).subset (mem_insert _ _)
  · replace hr' := Set.ext_iff.1 (h.symm.trans hr')
    obtain rfl : C = C' := by simpa using hr' (.inr C)
    obtain rfl : r = r' := Finset.ext fun i => by simpa using hr' (.inl i)
    exact hC'

/-- Two faces with the same vertices are glued. -/
theorem partner_eq (f f' : Tetrahedron × Fin 4) (hf : f ≠ f')
    (h : vertex f.1 '' {f.2}ᶜ = vertex f'.1 '' {f'.2}ᶜ) : gluing.partner f = f' := by
  have key : ∀ f f' : Tetrahedron × Fin 4, f ≠ f' ∧ (Finset.univ.erase f.2).image (name f.1) =
      (Finset.univ.erase f'.2).image (name f'.1) → gluing.partner f = f' := by
    decide +kernel
  refine key f f' ⟨hf, Finset.coe_injective (place_injective.image_injective ?_)⟩
  rw [Finset.coe_image, Finset.coe_image, Finset.coe_erase, Finset.coe_erase, Finset.coe_univ,
    ← compl_eq_univ_sdiff, ← compl_eq_univ_sdiff, image_image, image_image]
  exact h

/-- Each vertex of a face is glued to the same vertex. -/
theorem vertexMap_eq (f : Tetrahedron × Fin 4) (a : Fin 4) (ha : a ≠ f.2) :
    vertex (gluing.partner f).1 (gluing.vertexMap f a) = vertex f.1 a :=
  congrArg place ((by decide : ∀ (f : Tetrahedron × Fin 4) (a : Fin 4), a ≠ f.2 →
    name (gluing.partner f).1 (gluing.vertexMap f a) = name f.1 a) f a ha)

end

end Published3.Links.ConedBalls
