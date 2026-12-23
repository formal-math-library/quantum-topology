/-
The coned gluing of a triangulated manifold with boundary and its translations.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConeFamily
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConvexPieces
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing
import Canon.Lemmas.Port.Manifold.PL.BoundaryTriangles
import Mathlib.Analysis.Convex.Combination

/-!
# The coned gluing

A complex on a three-manifold with boundary gives a gluing: its tetrahedra and a cone over each
boundary triangle.  A tetrahedron stands for the hull of its real vertices, a cone for its base, so
each face has a translation in the fundamental group of the manifold.  The translations come from
positions of the edges, and every edge cocycle of the copies of the tetrahedra that they glue is
exact.

* `LowDimensionalTopology.Tower.conedGluing`: the gluing.
* `LowDimensionalTopology.Tower.conedTranslation`: the translations.
* `LowDimensionalTopology.Tower.isEdgePlaced_conedTranslation`: they come from positions of the edges.
* `LowDimensionalTopology.Tower.isExactCocycle_liftGluing_coned`: **cocycles of the copies are exact**.
-/

open Finset Port.TriangleSurface NormalSurfaces NormalSurfaces.Haken Function
open Port (IsPLManifoldSet topFaces mem_topFaces exists_topFace_superset
  isThreeManifoldComplex_topFaces hasVertexLinks_topFaces)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- The tetrahedra of the coned complex, as sets of vertices; the apexes are `none`. -/
abbrev conedTets : Finset (Finset (Option E)) :=
  coneFamily (topFaces hK 3)

include hX in
/-- The tetrahedra of a three-manifold complex can be coned. -/
theorem isConeBase_topFaces : IsConeBase (topFaces hK 3) := by
  obtain ⟨h1, h2⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hK hX)
    (hasVertexLinks_topFaces hK hX)
  exact ⟨isThreeManifoldComplex_topFaces hK hX, h1, h2⟩

include hX in
/-- The coned tetrahedra form a closed family. -/
theorem isClosedFamily_conedTets : IsClosedFamily (conedTets hK) :=
  isClosedFamily_coneFamily (isConeBase_topFaces hK hX)

/-- The coned gluing. -/
def conedGluing : TetrahedralGluing (Fin (conedTets hK).card) :=
  (isClosedFamily_conedTets hK hX).gluing

/-- The vertex of the coned gluing with a label: `none` is an apex. -/
def conedVertex (t : Fin (conedTets hK).card) (i : Fin 4) : Option E :=
  (isClosedFamily_conedTets hK hX).vtx t i

/-- The real vertices of a tetrahedron of the coned gluing. -/
def realVertices (t : Fin (conedTets hK).card) : Finset E :=
  eraseNone ((isClosedFamily_conedTets hK hX).member t)

/-- The part of the manifold for which a tetrahedron stands. -/
def conedPiece (t : Fin (conedTets hK).card) : Set E :=
  convexHull ℝ (realVertices hK hX t : Set E)

/-- The coned gluing has no reversed edge. -/
theorem hasNoReversedEdge_conedGluing : (conedGluing hK hX).HasNoReversedEdge :=
  (isClosedFamily_conedTets hK hX).hasNoReversedEdge_gluing

/-- Labels name different vertices. -/
theorem conedVertex_injective (t : Fin (conedTets hK).card) :
    Function.Injective (conedVertex hK hX t) :=
  (isClosedFamily_conedTets hK hX).vtx_injective t

/-- The vertices are kept across a face. -/
theorem conedVertex_vertexMap {f : Fin (conedTets hK).card × Fin 4} {i : Fin 4} (hi : i ≠ f.2) :
    conedVertex hK hX ((conedGluing hK hX).partner f).1 ((conedGluing hK hX).vertexMap f i) =
      conedVertex hK hX f.1 i :=
  (isClosedFamily_conedTets hK hX).vtx_vertexMap hi

/-- The real vertices are the labelled vertices other than the apex. -/
theorem mem_realVertices {t : Fin (conedTets hK).card} {a : E} :
    a ∈ realVertices hK hX t ↔ ∃ i, conedVertex hK hX t i = some a := by
  rw [realVertices, mem_eraseNone]
  exact ⟨fun h => (isClosedFamily_conedTets hK hX).exists_vtx_eq h,
    fun ⟨i, hi⟩ => hi ▸ (isClosedFamily_conedTets hK hX).vtx_mem t i⟩

/-- A face has a real vertex. -/
theorem exists_realVertex_face (f : Fin (conedTets hK).card × Fin 4) :
    ∃ i, i ≠ f.2 ∧ ∃ a, conedVertex hK hX f.1 i = some a := by
  have key : ∀ a : Fin 4, ∃ x y : Fin 4, x ≠ y ∧ x ≠ a ∧ y ≠ a := by decide
  obtain ⟨x, y, hxy, hx, hy⟩ := key f.2
  cases h : conedVertex hK hX f.1 x with
  | some a => exact ⟨x, hx, a, h⟩
  | none =>
    cases h' : conedVertex hK hX f.1 y with
    | some a => exact ⟨y, hy, a, h'⟩
    | none => exact absurd (conedVertex_injective hK hX f.1 (h.trans h'.symm)) hxy

/-- The real vertices span a face of the complex. -/
theorem realVertices_mem_faces (t : Fin (conedTets hK).card) :
    realVertices hK hX t ∈ K.faces := by
  obtain ⟨q, hq, hsub⟩ :=
    exists_superset_eraseNone ((isClosedFamily_conedTets hK hX).member_mem t)
  obtain ⟨i, -, a, ha⟩ := exists_realVertex_face hK hX (t, 0)
  exact K.down_closed ((mem_topFaces hK).1 hq).1 hsub ⟨a, (mem_realVertices hK hX).2 ⟨i, ha⟩⟩

/-- A real vertex lies in the piece. -/
theorem mem_conedPiece {t : Fin (conedTets hK).card} {i : Fin 4} {a : E}
    (h : conedVertex hK hX t i = some a) : a ∈ conedPiece hK hX t :=
  subset_convexHull ℝ _ ((mem_realVertices hK hX).2 ⟨i, h⟩)

/-- **The pieces of the coned gluing cover the manifold.** -/
theorem isConvexPieces_conedPiece : IsConvexPieces K.space (conedPiece hK hX) where
  finite := inferInstance
  isClosed t := ((realVertices hK hX t).finite_toSet.isCompact_convexHull ℝ).isClosed
  convex t := convex_convexHull ℝ _
  nonempty t :=
    (convexHull_nonempty_iff.2 (K.nonempty_of_mem_faces (realVertices_mem_faces hK hX t)))
  iUnion_eq := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun t =>
      K.convexHull_subset_space (realVertices_mem_faces hK hX t)) fun x hx => ?_
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨q, hq, hsq⟩ := exists_topFace_superset hK hX hs
    obtain ⟨t, ht⟩ := (isClosedFamily_conedTets hK hX).exists_member_eq
      (mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩))
    refine Set.mem_iUnion.2 ⟨t, convexHull_mono ?_ hxs⟩
    intro y hy
    simpa [realVertices, ht] using hsq hy

/-- Pieces with a common point have a common vertex, also three of them. -/
theorem exists_common_vertex {t t' t'' : Fin (conedTets hK).card}
    (h : (conedPiece hK hX t ∩ conedPiece hK hX t' ∩ conedPiece hK hX t'').Nonempty) :
    ∃ a, a ∈ realVertices hK hX t ∧ a ∈ realVertices hK hX t' ∧ a ∈ realVertices hK hX t'' := by
  obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := h
  have h1 := K.inter_subset_convexHull (realVertices_mem_faces hK hX t)
    (realVertices_mem_faces hK hX t') ⟨hx, hx'⟩
  rw [← coe_inter] at h1
  have hne : (realVertices hK hX t ∩ realVertices hK hX t').Nonempty :=
    coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, h1⟩)
  have h2 := K.inter_subset_convexHull
    (K.down_closed (realVertices_mem_faces hK hX t) inter_subset_left hne)
    (realVertices_mem_faces hK hX t'') ⟨h1, hx''⟩
  obtain ⟨a, ha, ha''⟩ := convexHull_nonempty_iff.1 ⟨x, h2⟩
  rw [mem_coe, mem_inter] at ha
  exact ⟨a, ha.1, ha.2, ha''⟩

/-- **The tetrahedra at a common edge are joined across faces at it.** -/
theorem reflTransGen_of_common {a b : E} {t t' : Fin (conedTets hK).card}
    (ha : a ∈ realVertices hK hX t) (hb : b ∈ realVertices hK hX t)
    (ha' : a ∈ realVertices hK hX t') (hb' : b ∈ realVertices hK hX t') :
    Relation.ReflTransGen (fun s s' => ∃ f : Fin (conedTets hK).card × Fin 4, f.1 = s ∧
      ((conedGluing hK hX).partner f).1 = s' ∧
        ∃ i j, i ≠ f.2 ∧ j ≠ f.2 ∧ conedVertex hK hX s i = some a ∧
          conedVertex hK hX s j = some b) t t' := by
  have hsub : ∀ s, a ∈ realVertices hK hX s → b ∈ realVertices hK hX s →
      ({a, b} : Finset E).map Embedding.some ⊆ (isClosedFamily_conedTets hK hX).member s :=
    fun s h1 h2 x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_eraseNone.1 h1
      · exact (mem_singleton.1 hy) ▸ mem_eraseNone.1 h2
  refine Relation.ReflTransGen.mono (fun s s' => ?_) _ _ (reflTransGen_faceStep_edge
    (isConeBase_topFaces hK hX) (insert_nonempty a {b}) card_le_two (hsub t ha hb)
    (hsub t' ha' hb'))
  rintro ⟨f, rfl, hs', hc⟩
  have key : ∀ y ∈ ({a, b} : Finset E), ∃ i, i ≠ f.2 ∧ conedVertex hK hX f.1 i = some y := by
    intro y hy
    have hy' := hc (mem_map_of_mem Embedding.some hy)
    obtain ⟨i, hi⟩ := (isClosedFamily_conedTets hK hX).exists_vtx_eq
      ((isClosedFamily_conedTets hK hX).faceSet_subset f hy')
    exact ⟨i, (isClosedFamily_conedTets hK hX).vtx_mem_faceSet.1 (hi ▸ hy'), hi⟩
  obtain ⟨i, hi, hia⟩ := key a (mem_insert_self _ _)
  obtain ⟨j, hj, hjb⟩ := key b (mem_insert_of_mem (mem_singleton_self _))
  exact ⟨f, rfl, hs', i, j, hi, hj, hia, hjb⟩

variable [PathConnectedSpace K.space] (x₀ : K.space)

/-- The translation of a face in the fundamental group of the manifold. -/
def conedTranslation (f : Fin (conedTets hK).card × Fin 4) : FundamentalGroup K.space x₀ :=
  (isConvexPieces_conedPiece hK hX).pieceShift x₀ f.1 ((conedGluing hK hX).partner f).1

/-- **The translations come from positions of the edges.** -/
theorem isEdgePlaced_conedTranslation :
    IsEdgePlaced (conedGluing hK hX) (conedTranslation hK hX x₀) := by
  classical
  let mid : Option E → Option E → E := fun u v =>
    (eraseNone ({u, v} : Finset (Option E))).centerMass (fun _ => (1 : ℝ)) id
  let U : Fin (conedTets hK).card → Fin 4 → Fin 4 → FundamentalGroup K.space x₀ := fun t x y =>
    if h : mid (conedVertex hK hX t x) (conedVertex hK hX t y) ∈ K.space then
      (isConvexPieces_conedPiece hK hX).place x₀ t
        ⟨mid (conedVertex hK hX t x) (conedVertex hK hX t y), h⟩
    else 1
  refine ⟨U, fun t x y => ?_, fun f x y hxy hx hy => ?_⟩
  · have : mid (conedVertex hK hX t y) (conedVertex hK hX t x) =
        mid (conedVertex hK hX t x) (conedVertex hK hX t y) := by
      simp only [mid, pair_comm]
    simp only [U, this]
  · set g := conedGluing hK hX
    set p := mid (conedVertex hK hX f.1 x) (conedVertex hK hX f.1 y) with hp
    have hp' : mid (conedVertex hK hX (g.partner f).1 (g.vertexMap f x))
        (conedVertex hK hX (g.partner f).1 (g.vertexMap f y)) = p := by
      rw [conedVertex_vertexMap hK hX hx.symm, conedVertex_vertexMap hK hX hy.symm]
    have hmem : ∀ (s : Fin (conedTets hK).card) (u v : Fin 4), u ≠ v →
        mid (conedVertex hK hX s u) (conedVertex hK hX s v) ∈ conedPiece hK hX s := by
      intro s u v huv
      have hsub : eraseNone {conedVertex hK hX s u, conedVertex hK hX s v} ⊆
          realVertices hK hX s := fun a ha => by
        rw [mem_eraseNone, mem_insert, mem_singleton] at ha
        exact (mem_realVertices hK hX).2 (ha.elim (fun h => ⟨u, h.symm⟩) fun h => ⟨v, h.symm⟩)
      have hne : (eraseNone {conedVertex hK hX s u, conedVertex hK hX s v}).Nonempty := by
        cases h : conedVertex hK hX s u with
        | some a => exact ⟨a, by simp⟩
        | none =>
          cases h' : conedVertex hK hX s v with
          | some a => exact ⟨a, by simp⟩
          | none => exact absurd (conedVertex_injective hK hX s (h.trans h'.symm)) huv
      exact centerMass_mem_convexHull _ (fun _ _ => zero_le_one) (by simpa using hne.card_pos)
        fun i hi => hsub hi
    have h1 : p ∈ conedPiece hK hX f.1 := hmem _ x y hxy
    have h2 : p ∈ conedPiece hK hX (g.partner f).1 :=
      hp' ▸ hmem _ _ _ ((g.vertexMap f).injective.ne hxy)
    have hP : p ∈ K.space := (isConvexPieces_conedPiece hK hX).subset f.1 h1
    have hU : U f.1 x y = (isConvexPieces_conedPiece hK hX).place x₀ f.1 ⟨p, hP⟩ := dif_pos hP
    have hU' : U (g.partner f).1 (g.vertexMap f x) (g.vertexMap f y) =
        (isConvexPieces_conedPiece hK hX).place x₀ (g.partner f).1 ⟨p, hP⟩ := by
      simp only [U, hp', dif_pos hP]
    rw [hU, hU']
    exact (isConvexPieces_conedPiece hK hX).pieceShift_eq x₀ (p := ⟨p, hP⟩) h1 h2

variable {A : Type*} [AddCommGroup A]
  {c : Fin (conedTets hK).card × FundamentalGroup K.space x₀ → Fin 4 → Fin 4 → A}
  (hc : IsEdgeCocycle (liftGluing (conedGluing hK hX) (conedTranslation hK hX x₀)
    (isEdgePlaced_conedTranslation hK hX x₀).mul_partner) c)

include hc in
/-- A cocycle of the copies has one value on a real edge of two tetrahedra with a common edge. -/
theorem cocycle_eq_of_common {t t' : Fin (conedTets hK).card}
    (k : FundamentalGroup K.space x₀) {i j i' j' : Fin 4} {a b : E}
    (hi : conedVertex hK hX t i = some a) (hj : conedVertex hK hX t j = some b)
    (hi' : conedVertex hK hX t' i' = some a) (hj' : conedVertex hK hX t' j' = some b) :
    c (t', k * (isConvexPieces_conedPiece hK hX).pieceShift x₀ t t') i' j' = c (t, k) i j := by
  set P := isConvexPieces_conedPiece hK hX
  have haP : a ∈ K.space := P.subset t (mem_conedPiece hK hX hi)
  suffices ∀ s, Relation.ReflTransGen (fun s s' => ∃ f : Fin (conedTets hK).card × Fin 4,
      f.1 = s ∧ ((conedGluing hK hX).partner f).1 = s' ∧
        ∃ i j, i ≠ f.2 ∧ j ≠ f.2 ∧ conedVertex hK hX s i = some a ∧
          conedVertex hK hX s j = some b) t s → a ∈ conedPiece hK hX s ∧
      ∀ i' j', conedVertex hK hX s i' = some a → conedVertex hK hX s j' = some b →
        c (s, k * P.pieceShift x₀ t s) i' j' = c (t, k) i j from
    (this t' (reflTransGen_of_common hK hX ((mem_realVertices hK hX).2 ⟨i, hi⟩)
      ((mem_realVertices hK hX).2 ⟨j, hj⟩) ((mem_realVertices hK hX).2 ⟨i', hi'⟩)
      ((mem_realVertices hK hX).2 ⟨j', hj'⟩))).2 i' j' hi' hj'
  intro s hs
  induction hs with
  | refl =>
    refine ⟨mem_conedPiece hK hX hi, fun i' j' h1 h2 => ?_⟩
    have hta : ((⟨a, haP⟩ : K.space) : E) ∈ conedPiece hK hX t := mem_conedPiece hK hX hi
    rw [conedVertex_injective hK hX t (h1.trans hi.symm),
      conedVertex_injective hK hX t (h2.trans hj.symm), P.pieceShift_eq x₀ hta hta,
      mul_inv_cancel, mul_one]
  | tail _ hstep ih =>
    obtain ⟨f, rfl, rfl, u, v, hu, hv, hua, hvb⟩ := hstep
    have hg1 := (conedVertex_vertexMap hK hX hu).trans hua
    have hg2 := (conedVertex_vertexMap hK hX hv).trans hvb
    refine ⟨mem_conedPiece hK hX hg1, fun i' j' h1 h2 => ?_⟩
    rw [conedVertex_injective hK hX _ (h1.trans hg1.symm),
      conedVertex_injective hK hX _ (h2.trans hg2.symm),
      ← P.pieceShift_mul x₀ (p := ⟨a, haP⟩) (mem_conedPiece hK hX hi) ih.1
        (mem_conedPiece hK hX hg1), ← mul_assoc]
    exact (hc.glued ((f.1, k * P.pieceShift x₀ t f.1), f.2) u v hu hv).trans (ih.2 u v hua hvb)

include hc in
/-- **Every edge cocycle of the copies is exact.** -/
theorem isExactCocycle_liftGluing_coned :
    IsExactCocycle (liftGluing (conedGluing hK hX) (conedTranslation hK hX x₀)
      (isEdgePlaced_conedTranslation hK hX x₀).mul_partner) c := by
  classical
  set P := isConvexPieces_conedPiece hK hX
  let idx : Fin (conedTets hK).card → E → Fin 4 := fun t a =>
    if h : ∃ i, conedVertex hK hX t i = some a then h.choose else 0
  have hidx : ∀ t a, a ∈ realVertices hK hX t → conedVertex hK hX t (idx t a) = some a :=
    fun t a ha => by
      simp only [idx, dif_pos ((mem_realVertices hK hX).1 ha)]
      exact ((mem_realVertices hK hX).1 ha).choose_spec
  let T : Fin (conedTets hK).card → Fin (conedTets hK).card →
      FundamentalGroup K.space x₀ → A := fun t t' k =>
    if h : ∃ a, a ∈ realVertices hK hX t ∧ a ∈ realVertices hK hX t' then
      c (t, k) 0 (idx t h.choose) - c (t', k * P.pieceShift x₀ t t') 0 (idx t' h.choose)
    else 0
  have hT0 : ∀ {t t' k a}, a ∈ realVertices hK hX t → a ∈ realVertices hK hX t' →
      T t t' k = c (t, k) 0 (idx t a) - c (t', k * P.pieceShift x₀ t t') 0 (idx t' a) := by
    intro t t' k a ha ha'
    have h : ∃ a, a ∈ realVertices hK hX t ∧ a ∈ realVertices hK hX t' := ⟨a, ha, ha'⟩
    obtain ⟨hb, hb'⟩ := h.choose_spec
    have e := cocycle_eq_of_common hK hX x₀ hc k (hidx t a ha) (hidx t _ hb)
      (hidx t' a ha') (hidx t' _ hb')
    simp only [T, dif_pos h]
    rw [← hc.add (t, k) 0 (idx t a) (idx t h.choose),
      ← hc.add (t', k * P.pieceShift x₀ t t') 0 (idx t' a) (idx t' h.choose), e]
    abel
  obtain ⟨off, hoff⟩ := P.exists_offsets x₀ (T := T) fun a b d k habd => by
    obtain ⟨v, hva, hvb, hvd⟩ := exists_common_vertex hK hX habd
    obtain ⟨i, hi⟩ := (mem_realVertices hK hX).1 hva
    have hv : v ∈ K.space := P.subset a (mem_conedPiece hK hX hi)
    rw [hT0 hva hvb, hT0 hvb hvd, hT0 hva hvd, mul_assoc,
      P.pieceShift_mul x₀ (p := ⟨v, hv⟩) (subset_convexHull ℝ _ hva) (subset_convexHull ℝ _ hvb)
        (subset_convexHull ℝ _ hvd)]
    abel
  refine ⟨fun T i => off T.1 T.2 + c T 0 i, fun F i hi => ?_, fun T i j => ?_⟩
  · obtain ⟨⟨t, k⟩, a⟩ := F
    obtain ⟨j, hj, v, hv⟩ := exists_realVertex_face hK hX (t, a)
    set g := conedGluing hK hX
    have hvr : v ∈ realVertices hK hX t := (mem_realVertices hK hX).2 ⟨j, hv⟩
    have hv' := (conedVertex_vertexMap hK hX (f := (t, a)) hj).trans hv
    have hvr' : v ∈ realVertices hK hX (g.partner (t, a)).1 :=
      (mem_realVertices hK hX).2 ⟨_, hv'⟩
    have e1 := hoff t (g.partner (t, a)).1 k
      ⟨v, mem_conedPiece hK hX hv, mem_conedPiece hK hX hv'⟩
    rw [hT0 hvr hvr', conedVertex_injective hK hX t ((hidx t v hvr).trans hv.symm),
      conedVertex_injective hK hX _ ((hidx _ v hvr').trans hv'.symm)] at e1
    have e2 := hc.glued ((t, k), a) j i hj hi
    show off (g.partner (t, a)).1 (k * conedTranslation hK hX x₀ (t, a)) +
      c ((g.partner (t, a)).1, k * conedTranslation hK hX x₀ (t, a)) 0 (g.vertexMap (t, a) i) =
        off t k + c (t, k) 0 i
    rw [← hc.add _ 0 (g.vertexMap (t, a) j) (g.vertexMap (t, a) i), ← hc.add (t, k) 0 j i,
      show c ((g.partner (t, a)).1, k * conedTranslation hK hX x₀ (t, a)) (g.vertexMap (t, a) j)
        (g.vertexMap (t, a) i) = c (t, k) j i from e2,
      show conedTranslation hK hX x₀ (t, a) = P.pieceShift x₀ t (g.partner (t, a)).1 from rfl, e1]
    abel
  · have := hc.add T 0 i j
    show c T i j = (off T.1 T.2 + c T 0 j) - (off T.1 T.2 + c T 0 i)
    rw [← this]
    abel

end LowDimensionalTopology.Tower
