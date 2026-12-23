import Canon.Other.Proofs.Lemmas.Manifold.Bistellar.Move
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Adjacent tetrahedra in a triangulated cylinder

In a triangulated three-manifold the tetrahedra at an edge are connected through triangles at it,
and a triangle with an inner point on the boundary lies in one tetrahedron, and the boundary
triangles at a vertex are connected across edges at it. In a triangulated
product of a surface with the interval every tetrahedron is connected through triangles to one
with a triangle on the bottom.

## Main results

* `Canon.Triangulation.reflTransGen_starAdj`.
* `Canon.Triangulation.card_tetsAt_eq_one_of_mem_boundary`.
* `Canon.Triangulation.exists_reachable_bottom`.
* `Canon.Triangulation.reflTransGen_boundaryTriangle`.
-/

open Set Function
open Canon.TriangleSurface (boundaryTriangles)

namespace Canon

/-- A point with positive coordinates on a simplex is in its open face. -/
theorem mem_openFace_map_unitVertex {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ closedSimplex s) (hpos : ∀ v ∈ s, 0 < x v) :
    x ∈ openFace (s.map unitVertex) := by
  refine ⟨fun y => ∑ v, x v * y v, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
    simpa [unitVertex_apply] using hpos v hv
  · simp only [Finset.sum_map, unitVertex_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hx.2 v hv).trans hx.1.2
  · funext u
    simp only [Finset.sum_map, unitVertex_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_ite_eq]
    split_ifs with hu
    · rfl
    · exact (hx.2 u hu).symm

namespace Triangulation

open Bistellar (StarAdj)

section

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- Membership in the triangles at a face. -/
theorem mem_trianglesAt_tetraComplex {e F : Finset (Fin T.numVertices)} :
    F ∈ T.tetraComplex.trianglesAt e ↔ F ∈ T.tetraComplex.triangles ∧ e ⊆ F :=
  Finset.mem_filter

/-- The tetrahedra at an edge are connected through triangles at it. -/
theorem reflTransGen_starAdj (hM : IsTopologicalManifoldWithBoundary 3 M)
    {e f g : Finset (Fin T.numVertices)} (he : e.card = 2) (hf : f ∈ T.tetraComplex.tets)
    (hg : g ∈ T.tetraComplex.tets) (hef : e ⊆ f) (heg : e ⊆ g) :
    Relation.ReflTransGen (StarAdj T.tetraComplex.tets e) f g := by
  classical
  let d : Finset (Fin T.numVertices) → ZMod 2 := fun t =>
    if Relation.ReflTransGen (StarAdj T.tetraComplex.tets e) f t then 1 else 0
  have hd := (T.isPseudoManifold_tetraComplex hM).star_connected e
    ((TetraComplex.mem_edges _).2 ⟨f, hf, hef, he⟩) d (fun F hF s hs t ht => ?_) f
    (Finset.mem_filter.2 ⟨hf, hef⟩) g (Finset.mem_filter.2 ⟨hg, heg⟩)
  · by_contra h
    simp only [d, if_pos Relation.ReflTransGen.refl, if_neg h] at hd
    exact one_ne_zero hd
  obtain ⟨hFt, heF⟩ := Finset.mem_filter.1 hF
  obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
  obtain ⟨ht, hFt'⟩ := Finset.mem_filter.1 ht
  obtain ⟨_, _, -, hF3⟩ := (TetraComplex.mem_triangles _).1 hFt
  rcases eq_or_ne s t with rfl | hst
  · rfl
  have hlt : (s ∩ t).card < 4 := by
    refine lt_of_le_of_ne ((T.mem_tets.1 hs).2 ▸ Finset.card_le_card Finset.inter_subset_left)
      fun h4 => hst ?_
    have h₁ : s ∩ t = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, (T.mem_tets.1 hs).2])
    have h₂ : s ∩ t = t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h4, (T.mem_tets.1 ht).2])
    exact h₁.symm.trans h₂
  have hadj : StarAdj T.tetraComplex.tets e s t := ⟨hs, ht, heF.trans hFs, heF.trans hFt',
    le_antisymm (Nat.lt_succ_iff.1 hlt) (hF3 ▸ Finset.card_le_card (Finset.subset_inter hFs hFt'))⟩
  exact if_congr ⟨fun h => h.tail hadj, fun h => h.tail hadj.symm⟩ rfl rfl

/-- A point of the realisation is in the space of the geometric complex. -/
theorem mem_space_geometricComplex (x : geometricRealization T.complex) :
    x.1 ∈ T.geometricComplex.space := by
  rw [T.space_geometricComplex]
  exact x.2

/-- The closed simplex of a face lies in the realisation. -/
theorem subset_geometricRealization {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    closedSimplex s ⊆ geometricRealization T.complex :=
  fun _ hx => mem_iUnion₂.2 ⟨s, hs, hx⟩

/-- A triangle with an inner point on the boundary lies in one tetrahedron. -/
theorem card_tetsAt_eq_one_of_mem_boundary (hM : IsTopologicalManifoldWithBoundary 3 M)
    {F : Finset (Fin T.numVertices)} (hF : F ∈ T.complex.faces) (hF3 : F.card = 3)
    (x : geometricRealization T.complex) (hx : x.1 ∈ closedSimplex F)
    (hpos : ∀ v ∈ F, 0 < x.1 v) (hb : T.homeo x ∈ manifoldBoundary 3 M) :
    (T.tetraComplex.tetsAt F).card = 1 := by
  have hb' : x.1 ∈ plBoundary 3 T.geometricComplex.space :=
    (T.mem_plBoundary_iff hM ⟨x.1, T.mem_space_geometricComplex x⟩).2 hb
  obtain ⟨G, hG, hFG⟩ := exists_isBoundaryTriangle_superset
    (T.isPLManifoldSet_geometricComplex hM) hF (mem_openFace_map_unitVertex hx hpos) hb'
  obtain ⟨_, _, -, hG3⟩ := (TetraComplex.mem_triangles _).1 hG.1
  rw [Finset.eq_of_subset_of_card_le hFG (by rw [hG3, hF3])]
  exact hG.2

/-- The points of a boundary triangle go to the boundary. -/
theorem homeo_mem_manifoldBoundary (hM : IsTopologicalManifoldWithBoundary 3 M)
    {F : Finset (Fin T.numVertices)} (hF : T.tetraComplex.IsBoundaryTriangle F)
    (x : geometricRealization T.complex) (hx : x.1 ∈ closedSimplex F) :
    T.homeo x ∈ manifoldBoundary 3 M :=
  (T.mem_plBoundary_iff hM ⟨x.1, T.mem_space_geometricComplex x⟩).1
    (closedSimplex_subset_plBoundary (T.isPLManifoldSet_geometricComplex hM) hF hx)

open scoped Classical in
/-- The boundary triangles at a vertex are connected across edges at it. -/
theorem reflTransGen_boundaryTriangle (hM : IsTopologicalManifoldWithBoundary 3 M)
    {v : Fin T.numVertices} {F F' : Finset (Fin T.numVertices)}
    (hF : T.tetraComplex.IsBoundaryTriangle F) (hF' : T.tetraComplex.IsBoundaryTriangle F')
    (hv : v ∈ F) (hv' : v ∈ F') :
    Relation.ReflTransGen (fun a b : Finset (Fin T.numVertices) =>
      T.tetraComplex.IsBoundaryTriangle a ∧ T.tetraComplex.IsBoundaryTriangle b ∧
        v ∈ a ∧ v ∈ b ∧ (a ∩ b).card = 2) F F' := by
  have hK := T.finite_faces_geometricComplex
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨hS, -⟩ := TriangleSurface.isSurface_boundaryTriangles
    (isThreeManifoldComplex_topFaces hK hX) (hasVertexLinks_topFaces hK hX)
  have hwalk := hS.star_connected (unitVertex v) _ (T.isBoundaryTriangle_iff.1 hF)
    (Finset.mem_map_of_mem _ hv) _ (T.isBoundaryTriangle_iff.1 hF') (Finset.mem_map_of_mem _ hv')
  suffices h : ∀ p, Relation.ReflTransGen (TriangleSurface.Adj
      (boundaryTriangles (topFaces hK 3)) (unitVertex v ∈ ·)) (F.map unitVertex) p →
      ∀ u, T.tetraComplex.IsBoundaryTriangle u → u.map unitVertex = p →
        Relation.ReflTransGen (fun a b : Finset (Fin T.numVertices) =>
          T.tetraComplex.IsBoundaryTriangle a ∧ T.tetraComplex.IsBoundaryTriangle b ∧
            v ∈ a ∧ v ∈ b ∧ (a ∩ b).card = 2) F u from
    h _ hwalk F' hF' rfl
  intro p hp
  induction hp with
  | refl => exact fun u _ hu => by rw [Finset.map_injective _ hu]
  | @tail p q _ hpq ih =>
    obtain ⟨hp, -, e, he, hve, hep, heq⟩ := hpq
    rintro u hu rfl
    obtain ⟨r, hr, rfl⟩ := T.exists_of_mem_boundaryTriangles hp
    rcases eq_or_ne r u with rfl | hne
    · exact ih r hr rfl
    have h₃ : ∀ {a}, T.tetraComplex.IsBoundaryTriangle a → a.card = 3 := fun ha =>
      TetraComplex.card_of_mem_triangles ha.1
    obtain ⟨w, hw, rfl⟩ := Finset.subset_map_iff.1 hep
    have hwu := Finset.map_subset_map.1 heq
    have hvw : v ∈ w := (Finset.mem_map' _).1 hve
    have hw2 : w.card = 2 := (Finset.card_map _).symm.trans (TriangleSurface.mem_edges.1 he).1
    refine (ih r hr rfl).tail ⟨hr, hu, hw hvw, hwu hvw, le_antisymm ?_
      (hw2 ▸ Finset.card_le_card (Finset.subset_inter hw hwu))⟩
    by_contra hlt
    have hsub : r ∩ u = r := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by have := h₃ hr; omega)
    exact hne (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right)
      (by have := h₃ hr; have := h₃ hu; omega))

end

section Cylinder

open scoped unitInterval

variable {A : Type*} [TopologicalSpace A] [T2Space A] (T : Triangulation (A × I))
  {f : Finset (Fin T.numVertices)}

/-- A tetrahedron does not lie over finitely many points of the surface. -/
theorem exists_mem_closedSimplex_fst_notMem (hf : f ∈ T.tetraComplex.tets) {D : Set A}
    (hD : D.Finite) :
    ∃ x : geometricRealization T.complex, x.1 ∈ closedSimplex f ∧ (T.homeo x).1 ∉ D := by
  classical
  obtain ⟨hfc, hf4⟩ := T.mem_tets.1 hf
  by_contra h
  push Not at h
  have hsub := T.subset_geometricRealization hfc
  set C := {x : geometricRealization T.complex | x.1 ∈ closedSimplex f}
  have hcon : Convex ℝ (closedSimplex f) := by
    rw [← convexHull_map_unitVertex]
    exact convex_convexHull ℝ _
  have hC : IsPreconnected C := Topology.IsInducing.subtypeVal.isPreconnected_image.1 <| by
    convert hcon.isPreconnected
    exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  have hconst : ∀ x ∈ C, ∀ y ∈ C, (T.homeo x).1 = (T.homeo y).1 := fun x hx y hy =>
    hC.constant_of_mapsTo hD.isDiscrete (f := fun x => (T.homeo x).1)
      (continuous_fst.comp T.homeo.continuous).continuousOn (fun z hz => h z hz) hx hy
  let P : ↥(closedSimplex f) → geometricRealization T.complex := fun x => ⟨x.1, hsub x.2⟩
  let ht : (Fin T.numVertices → ℝ) → ℝ := fun x =>
    if hx : x ∈ closedSimplex f then ((T.homeo (P ⟨x, hx⟩)).2 : ℝ) else 0
  have hcont : ContinuousOn ht (closedSimplex f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp (continuous_snd.comp T.homeo.continuous)).comp
      (continuous_subtype_val.subtype_mk fun x : closedSimplex f => hsub x.2)).congr fun x => ?_
    simp only [domRestrict_apply, comp_apply, ht, dif_pos x.2]
    rfl
  have hinj : InjOn ht (closedSimplex f) := fun x hx y hy e => by
    simp only [ht, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (T.homeo.injective
      (Prod.ext (hconst (P ⟨x, hx⟩) hx (P ⟨y, hy⟩) hy) (Subtype.ext e)))
  have hv : ∀ v ∈ f, unitVertex v ∈ closedSimplex f := fun v hv => by
    rw [← convexHull_map_unitVertex]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))
  have hne : f.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, hmin⟩ := f.exists_min_image (fun v => ht (unitVertex v)) hne
  obtain ⟨c, hc, hmax⟩ := f.exists_max_image (fun v => ht (unitVertex v)) hne
  obtain ⟨b, hb, hbac⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, c} : Finset _).card < f.card by
      have := Finset.card_le_two (a := a) (b := c)
      omega)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hbac
  have hseg : segment ℝ (unitVertex a) (unitVertex c) ⊆ closedSimplex f :=
    hcon.segment_subset (hv a ha) (hv c hc)
  obtain ⟨x, hx, hxe⟩ := (convex_segment (unitVertex a) (unitVertex c)).isPreconnected
    |>.intermediate_value (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (hcont.mono hseg)
      ⟨hmin b hb, hmax b hb⟩
  rw [hinj (hseg hx) (hv b hb) hxe] at hx
  obtain ⟨p, q, -, -, -, e⟩ := hx
  simpa [unitVertex_apply, hbac.1, hbac.2] using congrFun e b

/-- In a triangulated product of a surface with the interval every tetrahedron is connected
through triangles to one with a triangle on the bottom. -/
theorem exists_reachable_bottom [SecondCountableTopology A] (hA : manifoldInterior 2 A = univ)
    (hf : f ∈ T.tetraComplex.tets) :
    ∃ g ∈ T.tetraComplex.tets, Relation.ReflTransGen (StarAdj T.tetraComplex.tets ∅) f g ∧
      ∃ F, F ⊆ g ∧ F.card = 3 ∧ (T.tetraComplex.tetsAt F).card = 1 ∧
        ∀ x : geometricRealization T.complex, x.1 ∈ closedSimplex F → (T.homeo x).2 = 0 := by
  classical
  have hM := isTopologicalManifoldWithBoundary_prod_interval (A := A) hA
  have hX := T.isPLManifoldSet_geometricComplex hM
  set G := T.tetraComplex.tets
  let R : Finset (Fin T.numVertices) → Prop := Relation.ReflTransGen (StarAdj G ∅) f
  -- tetrahedra with a common edge are connected
  have hstep : ∀ {a b}, a ∈ G → b ∈ G → R a → 2 ≤ (a ∩ b).card → R b := by
    intro a b ha hb hRa h2
    obtain ⟨e, he, he2⟩ := Finset.exists_subset_card_eq h2
    exact hRa.trans (Relation.ReflTransGen.mono (fun u w h =>
        ⟨h.1, h.2.1, Finset.empty_subset u, Finset.empty_subset w, h.2.2.2.2⟩) _ _
      (T.reflTransGen_starAdj hM he2 ha hb (he.trans Finset.inter_subset_left)
        (he.trans Finset.inter_subset_right)))
  have hvert : ∀ v, unitVertex v ∈ geometricRealization T.complex := fun v =>
    T.subset_geometricRealization (T.complex.singleton_mem v)
      ⟨single_mem_stdSimplex ℝ v, fun u hu => by
        simp [unitVertex_apply, show u ≠ v by simpa using hu]⟩
  obtain ⟨x₁, hx₁, hx₁D⟩ := T.exists_mem_closedSimplex_fst_notMem hf
    (finite_range fun v => (T.homeo ⟨_, hvert v⟩).1)
  set p := (T.homeo x₁).1 with hp
  let φ : I → geometricRealization T.complex := fun z => T.homeo.symm (p, z)
  have hφp : ∀ z, (T.homeo (φ z)).1 = p := fun z => by simp [φ]
  have hcard : ∀ z, ∀ t : Finset (Fin T.numVertices), (φ z).1 ∈ closedSimplex t →
      2 ≤ t.card := by
    intro z t ht
    by_contra h
    obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((Finset.sum_subset (Finset.subset_univ t) fun v _ hv => ht.2 v hv).trans ht.1.2 ▸
        one_ne_zero : ∑ v ∈ t, (φ z).1 v ≠ 0)
    have ht1 : t = {v} := (Finset.eq_of_subset_of_card_le (by simpa using hv)
      (by simp only [Finset.card_singleton]; omega)).symm
    subst ht1
    have hxv : (φ z).1 = unitVertex v := funext fun u => by
      rcases eq_or_ne u v with rfl | hu
      · have := ht.1.2
        rw [Finset.sum_eq_single u (fun w _ hw => ht.2 w (by simpa using hw))
          (fun h => absurd (Finset.mem_univ u) h)] at this
        simpa [unitVertex_apply] using this
      · simp [unitVertex_apply, hu, ht.2 u (by simpa using hu)]
    exact hx₁D ⟨v, (congrArg (fun y => (T.homeo y).1) (Subtype.ext hxv.symm)).trans (hφp z)⟩
  let U : Set I := {z | ∃ a ∈ G, R a ∧ (φ z).1 ∈ closedSimplex a}
  let V : Set I := {z | ∃ a ∈ G, ¬R a ∧ (φ z).1 ∈ closedSimplex a}
  have hφ : Continuous fun z => (φ z).1 := continuous_subtype_val.comp
    (T.homeo.symm.continuous.comp (Continuous.prodMk_right p))
  have hclosed : ∀ P : Finset (Fin T.numVertices) → Prop,
      IsClosed {z | ∃ a ∈ G, P a ∧ (φ z).1 ∈ closedSimplex a} := fun P => by
    have : {z | ∃ a ∈ G, P a ∧ (φ z).1 ∈ closedSimplex a} =
        ⋃ a ∈ {a | a ∈ G ∧ P a}, (fun z => (φ z).1) ⁻¹' closedSimplex a := by
      ext z
      simp [and_assoc]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun a _ => (isClosed_closedSimplex a).preimage hφ
  have hcompl : Uᶜ = V := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (φ z).2
      obtain ⟨a, ha, hsa⟩ := exists_tet_superset hX hs
      exact ⟨a, ha, fun hR => hz ⟨a, ha, hR, closedSimplex_mono hsa hzs⟩,
        closedSimplex_mono hsa hzs⟩
    · rintro ⟨b, hb, hRb, hzb⟩ ⟨a, ha, hRa, hza⟩
      refine hRb (hstep ha hb hRa (hcard z _ ⟨hza.1, fun v hv => ?_⟩))
      by_cases hva : v ∈ a
      · exact hzb.2 v fun hvb => hv (Finset.mem_inter.2 ⟨hva, hvb⟩)
      · exact hza.2 v hva
  have hUV : IsClopen U := ⟨hclosed R, isClosed_compl_iff.1 (hcompl ▸ hclosed fun a => ¬R a)⟩
  have hU : U = univ := (isClopen_iff.1 hUV).resolve_left fun h =>
    eq_empty_iff_forall_notMem.1 h (T.homeo x₁).2
      ⟨f, hf, .refl, by simpa [φ, p] using hx₁⟩
  obtain ⟨a, ha, hRa, h0a⟩ : (0 : I) ∈ U := hU ▸ mem_univ _
  -- the carrier of the bottom point lies in a boundary triangle
  set x₀ := φ 0 with hx₀
  have hx₀h : (T.homeo x₀).2 = 0 := by simp [hx₀, φ]
  set t := Finset.univ.filter fun v => x₀.1 v ≠ 0 with ht
  have hxt : x₀.1 ∈ closedSimplex t := ⟨h0a.1, fun v hv => by simpa [t] using hv⟩
  have ht2 := hcard 0 t hxt
  have hta : t ⊆ a := fun v hv => by
    by_contra h
    exact (Finset.mem_filter.1 hv).2 (h0a.2 v h)
  have htF : t ∈ T.complex.faces :=
    mem_faces_of_subset_tet ha hta (Finset.card_pos.1 (by omega))
  obtain ⟨F, hF, htsub⟩ := exists_isBoundaryTriangle_superset hX htF
    (mem_openFace_map_unitVertex hxt fun v hv =>
      (h0a.1.1 v).lt_of_ne' (Finset.mem_filter.1 hv).2)
    ((T.mem_plBoundary_iff hM ⟨x₀.1, T.mem_space_geometricComplex x₀⟩).2
      ((mem_manifoldBoundary_prod_interval_iff hA _).2 (Or.inl hx₀h)))
  obtain ⟨g, hg, hFg, hF3⟩ := (TetraComplex.mem_triangles _).1 hF.1
  refine ⟨g, hg, hstep ha hg hRa (ht2.trans (Finset.card_le_card
    (Finset.subset_inter hta (htsub.trans hFg)))), F, hFg, hF3, hF.2, fun x hx => ?_⟩
  -- the height is zero or one on the triangle
  by_contra hne
  have hsub := T.subset_geometricRealization (mem_faces_of_subset_tet hg hFg
    (Finset.card_pos.1 (by omega)))
  have hC : IsPreconnected {y : geometricRealization T.complex | y.1 ∈ closedSimplex F} := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (convex_convexHull ℝ (↑(F.map unitVertex) : Set (Fin T.numVertices → ℝ))).isPreconnected
    rw [convexHull_map_unitVertex]
    exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
  have hb : ∀ y : geometricRealization T.complex, y.1 ∈ closedSimplex F →
      (T.homeo y).2 = 0 ∨ (T.homeo y).2 = 1 := fun y hy =>
    (mem_manifoldBoundary_prod_interval_iff hA _).1 (T.homeo_mem_manifoldBoundary hM hF y hy)
  obtain ⟨y, hy, hy2⟩ := hC.intermediate_value (closedSimplex_mono htsub hxt) hx
    (f := fun y => ((T.homeo y).2 : ℝ))
    (continuous_subtype_val.comp (continuous_snd.comp T.homeo.continuous)).continuousOn
    (show (1 / 2 : ℝ) ∈ Icc _ _ by
      rw [hx₀h, (hb x hx).resolve_left hne]
      norm_num)
  rcases hb y hy with h | h <;> norm_num [h] at hy2

end Cylinder

end Triangulation

end Canon
