import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedTriangle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra

/-!
# The cells of a disc cut by a triangulation

In a subdivision of a triangulation take a part of the zero set of a map that is affine on its
faces and zero at no vertex. Its points on an edge of the triangulation are numbered along it, and
in each triangle its segments form a graph in which the points on the rim are ends and the others
have degree two, so the points on the rim are paired off.

## Main definitions

* `Canon.Triangulation.carrier`: the face whose open simplex holds that of a face of a subdivision.
* `Canon.Triangulation.IsDiscCut`: a part of such a zero set.
* `Canon.Triangulation.IsDiscCut.pointOf`: the numbered point of a cell on an edge.
* `Canon.Triangulation.IsDiscCut.Joined`: joined by segments in a triangle.

## Main results

* `Canon.Triangulation.IsDiscCut.existsUnique_end`: the other end of an arc.
-/

open Set Topology Geometry

noncomputable section

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

open scoped Classical in
/-- The face of the triangulation whose open simplex holds the given open simplex. -/
def carrier (a : Finset (Fin T.numVertices → ℝ)) : Finset (Fin T.numVertices) :=
  if h : ∃ t ∈ T.complex.faces, openFace a ⊆ openFace (t.map unitVertex) then h.choose else ∅

/-- The last coordinate on an edge. -/
def place (e : Finset (Fin T.numVertices)) (x : Fin T.numVertices → ℝ) : ℝ :=
  ∑ v ∈ e with ∀ c ∈ e, c ≤ v, x v

/-- A part of the zero set of a map affine on the faces of a subdivision of a polyhedral
triangulation. -/
structure IsDiscCut (K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ))
    (h : (Fin T.numVertices → ℝ) → ℝ) (D : Set (Fin T.numVertices → ℝ)) : Prop where
  manifold : IsPLManifoldSet 3 T.geometricComplex.space
  isSubdivision : IsSubdivision K' T.geometricComplex
  piece : IsZeroPiece K' h D

variable {T}

/-- On an edge the last coordinate is that of its greater end. -/
theorem place_eq {p q : Fin T.numVertices} (hpq : p < q) (x : Fin T.numVertices → ℝ) :
    T.place {p, q} x = x q := by
  rw [place, show ({p, q} : Finset _).filter (fun v ↦ ∀ c ∈ ({p, q} : Finset _), c ≤ v) = {q} by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq]
    constructor
    · rintro ⟨rfl | rfl, -, h⟩
      exacts [absurd h hpq.not_ge, rfl]
    · rintro rfl
      exact ⟨.inr rfl, hpq.le, le_rfl⟩,
    Finset.sum_singleton]

/-- The last coordinate tells apart the points of an edge. -/
theorem eq_of_place_eq {e : Finset (Fin T.numVertices)} (he : e.card = 2)
    {x y : Fin T.numVertices → ℝ} (hx : x ∈ closedSimplex e) (hy : y ∈ closedSimplex e)
    (h : T.place e x = T.place e y) : x = y := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  wlog hlt : a < b generalizing a b
  · rw [Finset.pair_comm] at he hx hy h
    exact this b a hab.symm he hx hy h (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  rw [place_eq hlt, place_eq hlt] at h
  funext v
  have hsum : ∀ z ∈ closedSimplex ({a, b} : Finset (Fin T.numVertices)), z a + z b = 1 :=
    fun z hz ↦ by
      rw [← Finset.sum_pair hab, Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ hz.2 v hv]
      exact hz.1.2
  by_cases hv : v ∈ ({a, b} : Finset (Fin T.numVertices))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · linarith [hsum x hx, hsum y hy]
    · exact h
  · rw [hx.2 v hv, hy.2 v hv]

namespace IsDiscCut

variable {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)
  {a b σ τ : Finset (Fin T.numVertices → ℝ)} {s t F e : Finset (Fin T.numVertices)}
  {x : Fin T.numVertices → ℝ}

include C

/-- The open simplex of a face lies in that of its carrier. -/
theorem carrier_spec (ha : a ∈ K'.faces) :
    T.carrier a ∈ T.complex.faces ∧ openFace a ⊆ openFace ((T.carrier a).map unitVertex) := by
  have hex : ∃ t ∈ T.complex.faces, openFace a ⊆ openFace (t.map unitVertex) := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := C.isSubdivision.exists_openFace_subset ha
    exact ⟨t, ht, hat⟩
  simp only [carrier, dif_pos hex]
  exact hex.choose_spec

/-- The carrier lies in each face whose closed simplex meets the open simplex. -/
theorem carrier_subset_of_mem (ha : a ∈ K'.faces) (hs : s ∈ T.complex.faces) (hx : x ∈ openFace a)
    (hxs : x ∈ closedSimplex s) : T.carrier a ⊆ s :=
  Finset.map_subset_map.1 (face_subset_of_mem
    (T.map_mem_faces_geometricComplex.2 (C.carrier_spec ha).1)
    (T.map_mem_faces_geometricComplex.2 hs) ((C.carrier_spec ha).2 hx)
    (convexHull_map_unitVertex s ▸ hxs))

/-- The carrier is the one face whose open simplex meets the open simplex. -/
theorem carrier_eq (ha : a ∈ K'.faces) (ht : t ∈ T.complex.faces) (hx : x ∈ openFace a)
    (hxt : x ∈ openFace (t.map unitVertex)) : T.carrier a = t :=
  Finset.map_injective unitVertex (face_eq_of_mem_openFace
    (T.map_mem_faces_geometricComplex.2 (C.carrier_spec ha).1)
    (T.map_mem_faces_geometricComplex.2 ht) ((C.carrier_spec ha).2 hx) hxt)

/-- A closed face lies in the closed simplex of its carrier. -/
theorem convexHull_subset (ha : a ∈ K'.faces) :
    convexHull ℝ (a : Set (Fin T.numVertices → ℝ)) ⊆ closedSimplex (T.carrier a) :=
  convexHull_map_unitVertex (T.carrier a) ▸
    convexHull_subset_of_openFace_subset (C.carrier_spec ha).2

/-- A closed face lies in every closed simplex around its carrier. -/
theorem convexHull_subset_of_carrier_subset (ha : a ∈ K'.faces) (hs : T.carrier a ⊆ s) :
    convexHull ℝ (a : Set (Fin T.numVertices → ℝ)) ⊆ closedSimplex s :=
  (C.convexHull_subset ha).trans (closedSimplex_mono hs)

/-- Carriers grow with the face. -/
theorem carrier_mono (ha : a ∈ K'.faces) (hb : b ∈ K'.faces) (hab : a ⊆ b) :
    T.carrier a ⊆ T.carrier b := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces ha)
  exact C.carrier_subset_of_mem ha (C.carrier_spec hb).1 hx (C.convexHull_subset hb
    (convexHull_mono (Finset.coe_subset.2 hab) (openFace_subset_convexHull a hx)))

/-- A carrier has as many vertices as its face or more, and at most four. -/
theorem card_carrier (ha : a ∈ K'.faces) :
    a.card ≤ (T.carrier a).card ∧ (T.carrier a).card ≤ 4 :=
  ⟨(card_le_of_openFace_subset (K'.indep ha) (C.carrier_spec ha).2).trans_eq (Finset.card_map _),
    card_le_four C.manifold (C.carrier_spec ha).1⟩

/-- A vertex of the triangulation is one of the subdivision and carries itself. -/
theorem carrier_singleton {v : Fin T.numVertices} (hv : {v} ∈ T.complex.faces) :
    {unitVertex v} ∈ K'.faces ∧ T.carrier {unitVertex v} = {v} := by
  have hself : unitVertex v ∈ openFace (({v} : Finset _).map unitVertex) := by
    rw [Finset.map_singleton, openFace_singleton]; rfl
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' (x := unitVertex v) (by
    rw [C.isSubdivision.space_eq]
    exact openFace_subset_space (T.map_mem_faces_geometricComplex.2 hv) hself)
  have hc := C.carrier_eq hs hv hxs hself
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 from le_antisymm
    (by simpa [hc] using (C.card_carrier hs).1) (K'.nonempty_of_mem_faces hs).card_pos)
  rw [openFace_singleton, mem_singleton_iff] at hxs
  exact hxs ▸ ⟨hs, hc⟩

/-- The open simplex of a face lies in that of a given face exactly when this is its carrier. -/
theorem openFace_subset_iff (ha : a ∈ K'.faces) (ht : t ∈ T.complex.faces) :
    openFace a ⊆ openFace (t.map unitVertex) ↔ T.carrier a = t := by
  refine ⟨fun hsub ↦ ?_, fun hat ↦ hat ▸ (C.carrier_spec ha).2⟩
  obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces ha)
  exact C.carrier_eq ha ht hx (hsub hx)

/-- The cells on the points of an edge. -/
def nodesOn (e : Finset (Fin T.numVertices)) : Finset (Finset (Fin T.numVertices → ℝ)) :=
  C.piece.faces.filter fun a ↦ a.card = 2 ∧ T.carrier a = e

/-- The cells on the points in a triangle. -/
def nodes (F : Finset (Fin T.numVertices)) : Finset (Finset (Fin T.numVertices → ℝ)) :=
  C.piece.faces.filter fun a ↦ a.card = 2 ∧ T.carrier a ⊆ F

/-- The cells on the segments in a triangle. -/
def links (F : Finset (Fin T.numVertices)) : Finset (Finset (Fin T.numVertices → ℝ)) :=
  C.piece.faces.filter fun τ ↦ τ.card = 3 ∧ T.carrier τ = F

/-- Membership of the points of an edge. -/
theorem mem_nodesOn :
    a ∈ C.nodesOn e ↔ a ∈ C.piece.faces ∧ a.card = 2 ∧ T.carrier a = e := by
  simp [nodesOn]

/-- Membership of the points in a triangle. -/
theorem mem_nodes :
    a ∈ C.nodes F ↔ a ∈ C.piece.faces ∧ a.card = 2 ∧ T.carrier a ⊆ F := by
  simp [nodes]

/-- Membership of the segments in a triangle. -/
theorem mem_links :
    τ ∈ C.links F ↔ τ ∈ C.piece.faces ∧ τ.card = 3 ∧ T.carrier τ = F := by
  simp [links]

/-- A crossed edge of a segment is a point in its triangle. -/
theorem mem_nodes_of_link (hτ : τ ∈ C.links F) (haτ : a ⊆ τ) (ha₂ : a.card = 2)
    (ha : IsCrossed h a) : a ∈ C.nodes F := by
  obtain ⟨hτP, -, rfl⟩ := C.mem_links.1 hτ
  have haf := C.piece.mem_faces_of_subset hτP haτ ha
  exact C.mem_nodes.2 ⟨haf, ha₂,
    C.carrier_mono (C.piece.mem_faces.1 haf).1 (C.piece.mem_faces.1 hτP).1 haτ⟩

/-- A point inside a triangle is in two of its segments, one on the rim in one. -/
theorem card_linksAt (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F) :
    ((C.links F).filter (a ⊆ ·)).card = if T.carrier a = F then 2 else 1 := by
  classical
  obtain ⟨haP, ha₂, haF⟩ := C.mem_nodes.1 ha
  obtain ⟨haK, hac, -⟩ := C.piece.mem_faces.1 haP
  obtain ⟨hFf, hF₃⟩ := (mem_triangles_iff C.manifold).1 hF
  have h := C.isSubdivision.card_trianglesIn C.piece.finite
    (T.map_mem_faces_geometricComplex.2 hFf) (by rw [Finset.card_map]; exact hF₃) haK ha₂
    (T.map_mem_faces_geometricComplex.2 (C.carrier_spec haK).1) (Finset.map_subset_map.2 haF)
    (C.carrier_spec haK).2
  rw [ite_congr (propext Finset.map_inj) (fun _ ↦ rfl) (fun _ ↦ rfl)] at h
  rw [← h]
  congr 1
  ext τ
  simp only [Finset.mem_filter, C.mem_links, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨hτ, hτ₃, hτF⟩, haτ⟩
    exact ⟨(C.piece.mem_faces.1 hτ).1, hτ₃, haτ,
      (C.openFace_subset_iff (C.piece.mem_faces.1 hτ).1 hFf).2 hτF⟩
  · rintro ⟨hτ, hτ₃, haτ, hτF⟩
    exact ⟨⟨(C.piece.mem_faces_iff_of_subset haK hac hτ haτ).1 haP, hτ₃,
      (C.openFace_subset_iff hτ hFf).1 hτF⟩, haτ⟩

/-- The zero on the edge of a point lies in its open simplex, its cell and the part. -/
theorem zeroPoint_spec (ha : a ∈ C.piece.faces) :
    zeroPoint K' h a ∈ openFace a ∧ zeroPoint K' h a ∈ zeroCell K' h a ∧ zeroPoint K' h a ∈ D := by
  obtain ⟨haK, hac, haD⟩ := C.piece.mem_faces.1 ha
  exact ⟨(hac.zeroPoint_mem haK).1, (hac.zeroPoint_mem haK).2, haD (hac.zeroPoint_mem haK).2⟩

/-- Different crossed edges have different zeros. -/
theorem eq_of_zeroPoint_eq (ha : a ∈ C.piece.faces) (hb : b ∈ C.piece.faces)
    (he : zeroPoint K' h a = zeroPoint K' h b) : a = b :=
  face_eq_of_mem_openFace (C.piece.mem_faces.1 ha).1 (C.piece.mem_faces.1 hb).1
    (C.zeroPoint_spec ha).1 (he ▸ (C.zeroPoint_spec hb).1)

/-- The number of a point along its edge. -/
def rank (a : Finset (Fin T.numVertices → ℝ)) : ℤ :=
  (((C.nodesOn (T.carrier a)).filter fun b ↦
    T.place (T.carrier a) (zeroPoint K' h b) < T.place (T.carrier a) (zeroPoint K' h a)).card : ℤ)

/-- The numbered point of a cell on an edge. -/
def pointOf (a : Finset (Fin T.numVertices → ℝ)) : Finset (Fin T.numVertices) × ℤ :=
  (T.carrier a, C.rank a)

/-- The numbers keep the order along the edge. -/
theorem rank_lt_iff (ha : a ∈ C.nodesOn e) (hb : b ∈ C.nodesOn e) :
    C.rank a < C.rank b ↔ T.place e (zeroPoint K' h a) < T.place e (zeroPoint K' h b) := by
  obtain ⟨haP, -, hae⟩ := C.mem_nodesOn.1 ha
  obtain ⟨hbP, -, hbe⟩ := C.mem_nodesOn.1 hb
  simp only [rank, hae, hbe, Nat.cast_lt]
  constructor
  · intro hlt
    by_contra! hle
    exact hlt.not_ge (Finset.card_le_card fun c hc ↦ by
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans_le hle⟩)
  · intro hlt
    refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans hlt⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨ha, hlt⟩))).2

/-- Numbering is injective on the points of the edges. -/
theorem eq_of_pointOf_eq (ha : a ∈ C.piece.faces) (hb : b ∈ C.piece.faces) (ha₂ : a.card = 2)
    (hb₂ : b.card = 2) (hae : (T.carrier a).card = 2) (he : C.pointOf a = C.pointOf b) :
    a = b := by
  obtain ⟨hc, hr⟩ := Prod.mk.inj he
  refine C.eq_of_zeroPoint_eq ha hb (eq_of_place_eq hae
    (C.convexHull_subset (C.piece.mem_faces.1 ha).1
      (openFace_subset_convexHull a (C.zeroPoint_spec ha).1))
    (hc ▸ C.convexHull_subset (C.piece.mem_faces.1 hb).1
      (openFace_subset_convexHull b (C.zeroPoint_spec hb).1)) ?_)
  have h₁ : a ∈ C.nodesOn (T.carrier a) := C.mem_nodesOn.2 ⟨ha, ha₂, rfl⟩
  have h₂ : b ∈ C.nodesOn (T.carrier a) := C.mem_nodesOn.2 ⟨hb, hb₂, hc.symm⟩
  rcases lt_trichotomy (T.place (T.carrier a) (zeroPoint K' h a))
    (T.place (T.carrier a) (zeroPoint K' h b)) with hlt | heq | hlt
  · exact absurd ((C.rank_lt_iff h₁ h₂).2 hlt) hr.not_lt
  · exact heq
  · exact absurd ((C.rank_lt_iff h₂ h₁).2 hlt) hr.symm.not_lt

/-- The graph of the segments in a triangle. -/
def faceGraph (F : Finset (Fin T.numVertices)) : SimpleGraph ↥(C.nodes F) where
  Adj a b := a ≠ b ∧ ∃ τ ∈ C.links F, a.1 ⊆ τ ∧ b.1 ⊆ τ
  symm := ⟨fun _ _ ⟨hne, τ, hτ, ha, hb⟩ ↦ ⟨hne.symm, τ, hτ, hb, ha⟩⟩
  loopless := ⟨fun _ hab ↦ hab.1 rfl⟩

/-- Two points of a triangle joined by segments there. -/
def Joined (F : Finset (Fin T.numVertices)) (a b : Finset (Fin T.numVertices → ℝ)) : Prop :=
  ∃ (ha : a ∈ C.nodes F) (hb : b ∈ C.nodes F), (C.faceGraph F).Reachable ⟨a, ha⟩ ⟨b, hb⟩

/-- Being joined is reflexive. -/
theorem joined_refl (ha : a ∈ C.nodes F) : C.Joined F a a := ⟨ha, ha, .refl _⟩

/-- Being joined is symmetric. -/
theorem joined_symm (hab : C.Joined F a b) : C.Joined F b a :=
  let ⟨ha, hb, hr⟩ := hab; ⟨hb, ha, hr.symm⟩

/-- Being joined is transitive. -/
theorem joined_trans {c : Finset (Fin T.numVertices → ℝ)} (hab : C.Joined F a b)
    (hbc : C.Joined F b c) : C.Joined F a c :=
  let ⟨ha, _, hr⟩ := hab; let ⟨_, hc, hr'⟩ := hbc; ⟨ha, hc, hr.trans hr'⟩

/-- The two points of a segment are joined. -/
theorem joined_of_link (hτ : τ ∈ C.links F) (ha : a ⊆ τ) (hb : b ⊆ τ) (haF : a ∈ C.nodes F)
    (hbF : b ∈ C.nodes F) : C.Joined F a b := by
  by_cases hab : a = b
  · exact hab ▸ C.joined_refl haF
  · exact ⟨haF, hbF, SimpleGraph.Adj.reachable
      ⟨fun e ↦ hab (congrArg Subtype.val e), τ, hτ, ha, hb⟩⟩

/-- What segments preserve is constant on joined points. -/
theorem eq_of_joined {α : Type*} {g : Finset (Fin T.numVertices → ℝ) → α}
    (hg : ∀ τ ∈ C.links F, ∀ a ∈ C.nodes F, ∀ b ∈ C.nodes F, a ⊆ τ → b ⊆ τ → g a = g b)
    (hab : C.Joined F a b) : g a = g b := by
  obtain ⟨ha, hb, hr⟩ := hab
  have key : ∀ u v : ↥(C.nodes F), (C.faceGraph F).Reachable u v → g u.1 = g v.1 := by
    rintro u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨-, τ, hτ, h₁, h₂⟩ := hadj
      exact (hg τ hτ _ (Subtype.prop _) _ (Subtype.prop _) h₁ h₂).trans ih
  exact key _ _ hr

open scoped Classical in
/-- A point inside has degree two, one on the rim degree one. -/
theorem degree_faceGraph (hF : F ∈ T.tetraComplex.triangles) (a : ↥(C.nodes F)) :
    (C.faceGraph F).degree a = if T.carrier a.1 = F then 2 else 1 := by
  obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 a.2
  have hac := (C.piece.mem_faces.1 haP).2.1
  rw [← C.card_linksAt hF a.2, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hother : ∀ τ ∈ (C.links F).filter (a.1 ⊆ ·), ∃ b : ↥(C.nodes F),
      (b ≠ a ∧ b.1 ⊆ τ) ∧ ∀ c : ↥(C.nodes F), c ≠ a ∧ c.1 ⊆ τ → c = b := by
    intro τ hτ
    obtain ⟨hτ, haτ⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hτP, hτ₃, -⟩ := C.mem_links.1 hτ
    obtain ⟨p, q, hpq, hp, hq, hp₂, hq₂, hpc, hqc, hall⟩ :=
      (C.piece.mem_faces.1 hτP).2.1.exists_pair C.piece.ne_zero hτ₃
    have hu : ∀ c : ↥(C.nodes F), c.1 ⊆ τ → c.1 = p ∨ c.1 = q := fun c hcτ ↦
      hall c.1 hcτ (C.mem_nodes.1 c.2).2.1
        (C.piece.mem_faces.1 (C.mem_nodes.1 c.2).1).2.1
    rcases hall a.1 haτ ha₂ hac with e | e
    · refine ⟨⟨q, C.mem_nodes_of_link hτ hq hq₂ hqc⟩, ⟨fun he ↦ hpq ?_, hq⟩, fun c hc ↦ ?_⟩
      · exact e.symm.trans (congrArg Subtype.val he).symm
      · exact Subtype.ext ((hu c hc.2).resolve_left fun he ↦ hc.1 (Subtype.ext (he.trans e.symm)))
    · refine ⟨⟨p, C.mem_nodes_of_link hτ hp hp₂ hpc⟩, ⟨fun he ↦ hpq ?_, hp⟩, fun c hc ↦ ?_⟩
      · exact (congrArg Subtype.val he).trans e
      · exact Subtype.ext ((hu c hc.2).resolve_right fun he ↦ hc.1 (Subtype.ext (he.trans e.symm)))
  choose o ho huniq using hother
  refine (Finset.card_bij o (fun τ hτ ↦ ?_) (fun τ hτ τ' hτ' he ↦ ?_) fun b hb ↦ ?_).symm
  · rw [SimpleGraph.mem_neighborFinset]
    exact ⟨(ho τ hτ).1.symm, τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2,
      (ho τ hτ).2⟩
  · have key : ∀ σ (hσ : σ ∈ (C.links F).filter (a.1 ⊆ ·)), a.1 ∪ (o σ hσ).1 = σ := by
      intro σ hσ
      refine Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.mem_filter.1 hσ).2 (ho σ hσ).2) ?_
      rw [(C.mem_links.1 (Finset.mem_filter.1 hσ).1).2.1]
      by_contra! hlt
      have hb₂ := (C.mem_nodes.1 (o σ hσ).2).2.1
      refine (ho σ hσ).1 (Subtype.ext ?_)
      have h₁ : a.1 = a.1 ∪ (o σ hσ).1 :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      exact Finset.eq_of_subset_of_card_le (Finset.union_eq_left.1 h₁.symm) (by omega)
    rw [← key τ hτ, he, key τ' hτ']
  · rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨hne, τ, hτ, haτ, hbτ⟩ := hb
    exact ⟨τ, Finset.mem_filter.2 ⟨hτ, haτ⟩,
      (huniq τ (Finset.mem_filter.2 ⟨hτ, haτ⟩) b ⟨hne.symm, hbτ⟩).symm⟩

/-- A point on the rim of a triangle is joined to one other. -/
theorem existsUnique_end (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) :
    ∃! b, b ≠ a ∧ T.carrier b ≠ F ∧ C.Joined F a b := by
  classical
  have hdeg : ∀ v, (C.faceGraph F).degree v = 1 ∨ (C.faceGraph F).degree v = 2 := fun v ↦ by
    rw [C.degree_faceGraph hF v]; split_ifs <;> simp
  obtain ⟨b, ⟨hba, hb, hr⟩, huniq⟩ := DiscPattern.existsUnique_reachable_degree_one hdeg
    (v := ⟨a, ha⟩) (by rw [C.degree_faceGraph hF]; simp [hne])
  have hiff : ∀ v : ↥(C.nodes F), (C.faceGraph F).degree v = 1 ↔ T.carrier v.1 ≠ F := fun v ↦ by
    rw [C.degree_faceGraph hF v]; split_ifs with h <;> simp [h]
  refine ⟨b.1, ⟨fun e ↦ hba (Subtype.ext e), (hiff b).1 hb, ha, b.2, hr⟩, ?_⟩
  rintro c ⟨hca, hcF, _, hc, hrc⟩
  exact congrArg Subtype.val (huniq ⟨c, hc⟩
    ⟨fun e ↦ hca (congrArg Subtype.val e), (hiff ⟨c, hc⟩).2 hcF, hrc⟩)

end IsDiscCut

end Triangulation

end Canon
