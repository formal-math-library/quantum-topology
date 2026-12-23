import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold
import Canon.Other.Proofs.Lemmas.Manifold.RelabelledComplex
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.BoundarySphere
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.OrientationDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexLink
import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit

/-!
# The links of the vertices of an oriented combinatorial 4-manifold

The link of a vertex, with the order and the signs induced from the 4-simplices, is an oriented
singular manifold, and it is an oriented triangulation of the three-sphere.

## Main definitions

* `Canon.OrientedCombinatorialFourManifold.vertexLinkManifold`: the link, on numbered vertices.
* `Canon.OrientedCombinatorialFourManifold.sphereOfLink`: the points opposite a vertex, carried
  onto the sphere compatibly with the signs.

## Main results

* `Canon.OrientedCombinatorialFourManifold.exists_isOrientedTriangulation_sphereThree`
* `Canon.OrientedCombinatorialFourManifold.exists_bijOn_sphere_edgeLink`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

universe u u'

/-- A piecewise-linear homeomorphism as a homeomorphism of the realisations. -/
def PLHomeomorph.homeomorph {V : Type u} {W : Type u'} [Fintype V] [Fintype W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} (h : PLHomeomorph K L) :
    geometricRealization K ≃ₜ geometricRealization L where
  toFun x := ⟨h.toFun x, h.mapsTo x.2⟩
  invFun y := ⟨h.invFun y, h.mapsTo_inv y.2⟩
  left_inv x := Subtype.ext (h.leftInvOn x.2)
  right_inv y := Subtype.ext (h.rightInvOn y.2)
  continuous_toFun := (h.isPiecewiseAffineOn.1.domRestrict).subtype_mk _
  continuous_invFun := (h.isPiecewiseAffineOn_inv.1.domRestrict).subtype_mk _

namespace OrientedCombinatorialFourManifold

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V) (v : V)

open scoped Classical in
/-- The neighbours of a vertex. -/
def linkSet : Finset V :=
  Finset.univ.filter fun w => w ∈ SimplicialComplex.linkVertices W.toAbstractSimplicialComplex {v}

theorem mem_linkSet {w : V} :
    w ∈ W.linkSet v ↔ w ∈ SimplicialComplex.linkVertices W.toAbstractSimplicialComplex {v} := by
  simp [linkSet]

/-- The number of neighbours of a vertex. -/
abbrev linkSize : ℕ := (W.linkSet v).card

/-- An enumeration of the neighbours of a vertex. -/
def linkEmb : Fin (W.linkSize v) ↪ V :=
  (W.linkSet v).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem range_linkEmb :
    range (W.linkEmb v) = SimplicialComplex.linkVertices W.toAbstractSimplicialComplex {v} := by
  ext w
  rw [← mem_linkSet]
  refine ⟨?_, fun h => ⟨(W.linkSet v).equivFin ⟨w, h⟩, by simp [linkEmb]⟩⟩
  rintro ⟨i, rfl⟩
  exact ((W.linkSet v).equivFin.symm i).2

theorem linkEmb_ne (i : Fin (W.linkSize v)) : W.linkEmb v i ≠ v := fun h => by
  have := (W.range_linkEmb v).le ⟨i, rfl⟩
  exact this.1 (Finset.mem_singleton.2 h)

/-- The link of a vertex, with the order of the whole. -/
def linkComplex : OrderedSimplicialComplex (Fin (W.linkSize v)) where
  faces := {s | s.Nonempty ∧ insert v (s.map (W.linkEmb v)) ∈ W.faces}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts ht => ⟨ht, (W.isRelLowerSet_faces hs.2).2
    (Finset.insert_subset_insert _ (Finset.map_subset_map.2 hts)) (Finset.insert_nonempty _ _)⟩⟩
  singleton_mem a := ⟨Finset.singleton_nonempty a, by
    have h := ((W.range_linkEmb v).le ⟨a, rfl⟩).2
    rw [Finset.map_singleton]
    rwa [Finset.pair_comm] at h⟩
  rel a b := W.rel (W.linkEmb v a) (W.linkEmb v b) ∧
    insert v (({a, b} : Finset _).map (W.linkEmb v)) ∈ W.faces
  mem_of_rel h := ⟨Finset.insert_nonempty _ _, h.2⟩
  rel_irrefl a h := W.rel_irrefl _ h.1
  rel_trans {s} hs a ha b hb c hc hab hbc :=
    ⟨W.rel_trans hs.2 _ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha)) _
        (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hb)) _
        (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hc)) hab.1 hbc.1,
      (W.isRelLowerSet_faces hs.2).2 (Finset.insert_subset_insert _ (Finset.map_subset_map.2
        (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc)))) (Finset.insert_nonempty _ _)⟩
  rel_or_rel {s} hs a ha b hb hne := by
    have hsub : ∀ x ∈ s, ∀ y ∈ s, insert v (({x, y} : Finset _).map (W.linkEmb v)) ∈ W.faces :=
      fun x hx y hy => (W.isRelLowerSet_faces hs.2).2 (Finset.insert_subset_insert _
        (Finset.map_subset_map.2 (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))))
        (Finset.insert_nonempty _ _)
    exact (W.rel_or_rel hs.2 _ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha)) _
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hb))
      fun e => hne ((W.linkEmb v).injective e)).imp (⟨·, hsub a ha b hb⟩) (⟨·, hsub b hb a ha⟩)

theorem mem_faces_linkComplex {s : Finset (Fin (W.linkSize v))} :
    s ∈ (W.linkComplex v).faces ↔ s.Nonempty ∧ insert v (s.map (W.linkEmb v)) ∈ W.faces :=
  Iff.rfl

/-- A face of the whole that contains the vertex is the cone on a face of the link. -/
theorem exists_map_linkEmb_eq {t : Finset V} (ht : t ∈ W.faces) (hv : v ∈ t) :
    ∃ s : Finset (Fin (W.linkSize v)), s.map (W.linkEmb v) = t.erase v := by
  refine ⟨(t.erase v).preimage (W.linkEmb v) (W.linkEmb v).injective.injOn, ?_⟩
  ext w
  simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hw => ?_⟩
  obtain ⟨hne, hwt⟩ := Finset.mem_erase.1 hw
  obtain ⟨a, rfl⟩ : w ∈ range (W.linkEmb v) := by
    rw [W.range_linkEmb]
    exact ⟨by simp [hne], (W.isRelLowerSet_faces ht).2
      (Finset.insert_subset hwt (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)⟩
  exact ⟨a, hw, rfl⟩

/-- A simplex of the link as a simplex of the whole, without the vertex. -/
def linkSimplex {n : ℕ} (τ : (W.linkComplex v).Simplex n) : W.Simplex n :=
  ⟨W.linkEmb v ∘ τ.1, fun i j h => (τ.2.1 i j h).1, by
    rw [← OrderedSimplicialComplex.map_image]
    exact (W.isRelLowerSet_faces τ.2.2.2).2 (Finset.subset_insert _ _) τ.2.2.1.map⟩

theorem vertices_linkSimplex {n : ℕ} (τ : (W.linkComplex v).Simplex n) :
    (W.linkSimplex v τ).vertices = τ.vertices.map (W.linkEmb v) :=
  (OrderedSimplicialComplex.map_image _ _).symm

theorem notMem_vertices_linkSimplex {n : ℕ} (τ : (W.linkComplex v).Simplex n) :
    v ∉ (W.linkSimplex v τ).vertices := by
  rw [vertices_linkSimplex, Finset.mem_map]
  exact fun ⟨a, _, e⟩ => W.linkEmb_ne v a e

theorem linkSimplex_injective (n : ℕ) :
    Function.Injective (W.linkSimplex v : (W.linkComplex v).Simplex n → W.Simplex n) :=
  fun _ _ h => Subtype.ext ((W.linkEmb v).injective.comp_left (congrArg Subtype.val h))

/-- A tetrahedron of the link is the face opposite the vertex of exactly one 4-simplex. -/
theorem existsUnique_linkCoface (τ : (W.linkComplex v).Simplex 3) :
    ∃! p : W.Simplex 4 × Fin 5, p.1.1 p.2 = v ∧ p.1.face p.2 = W.linkSimplex v τ := by
  have hv := W.notMem_vertices_linkSimplex v τ
  have hf : insert v (W.linkSimplex v τ).vertices ∈ W.faces := by
    rw [vertices_linkSimplex]
    exact τ.2.2.2
  obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex (n := 4) hf
    (by rw [Finset.card_insert_of_notMem hv, OrderedSimplicialComplex.Simplex.card_vertices])
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1
    (show v ∈ t.vertices from ht ▸ Finset.mem_insert_self v _)
  refine ⟨(t, i), ⟨hi, OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    rw [OrderedSimplicialComplex.Simplex.vertices_face, hi, ht, Finset.erase_insert hv])⟩, ?_⟩
  rintro ⟨t', i'⟩ h
  obtain ⟨hi', ht'⟩ : t'.1 i' = v ∧ t'.face i' = W.linkSimplex v τ := h
  obtain rfl : t' = t := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    rw [ht, ← ht', OrderedSimplicialComplex.Simplex.vertices_face, hi',
      Finset.insert_erase (show v ∈ t'.vertices from
        Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'⟩)])
  exact Prod.ext rfl (t'.injective (hi'.trans hi.symm))

/-- The 4-simplex over a tetrahedron of the link, with the position of the vertex in it. -/
def linkCoface (τ : (W.linkComplex v).Simplex 3) : W.Simplex 4 × Fin 5 :=
  (W.existsUnique_linkCoface v τ).choose

theorem linkCoface_spec (τ : (W.linkComplex v).Simplex 3) :
    (W.linkCoface v τ).1.1 (W.linkCoface v τ).2 = v ∧
      (W.linkCoface v τ).1.face (W.linkCoface v τ).2 = W.linkSimplex v τ :=
  (W.existsUnique_linkCoface v τ).choose_spec.1

/-- The neighbours, as the vertices of the link. -/
def linkEquiv :
    Fin (W.linkSize v) ≃ SimplicialComplex.linkVertices W.toAbstractSimplicialComplex {v} :=
  (W.linkSet v).equivFin.symm.trans (Equiv.subtypeEquivRight fun _ => W.mem_linkSet v)

/-- The link is homeomorphic to the three-sphere. -/
theorem nonempty_homeomorph_linkComplex :
    Nonempty (geometricRealization (W.linkComplex v).toAbstractSimplicialComplex ≃ₜ
      SphereThree) := by
  classical
  obtain ⟨h⟩ := W.isCombinatorialFourManifold v
  have hmap : ∀ s : Finset (Fin (W.linkSize v)),
      (s.map (W.linkEquiv v).toEmbedding).map (Function.Embedding.subtype _) =
        s.map (W.linkEmb v) := fun s => by
    rw [Finset.map_map]
    rfl
  let g : PLHomeomorph (W.linkComplex v).toAbstractSimplicialComplex
      (SimplicialComplex.vertexLink W.toAbstractSimplicialComplex v) :=
    PLHomeomorph.ofVertexEquiv (W.linkEquiv v) fun s => by
      show (s.map _).Nonempty ∧ insert v ((s.map _).map _) ∈ W.faces ↔ _
      rw [hmap, Finset.map_nonempty]
      rfl
  exact ⟨(g.homeomorph.trans h.homeomorph).trans simplexBoundaryHomeo⟩

/-- The triangulation of the sphere by the link. -/
def linkTriangulation : Triangulation SphereThree :=
  ⟨W.linkSize v, (W.linkComplex v).toAbstractSimplicialComplex,
    (W.nonempty_homeomorph_linkComplex v).some⟩

/-- The link of a vertex as an oriented singular manifold: a tetrahedron has the sign induced on
it by the 4-simplex over it. -/
def vertexLinkManifold : OrientedSingularManifold (Fin (W.linkSize v)) where
  toOrderedSimplicialComplex := W.linkComplex v
  isSingularManifold := (W.linkTriangulation v).isSingularManifold
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  sign τ := W.sign (W.linkCoface v τ).1 * (-1) ^ ((W.linkCoface v τ).2 : ℕ)
  sign_coherent τ τ' a b hne he := by
    obtain ⟨hi, hτ⟩ := W.linkCoface_spec v τ
    obtain ⟨hi', hτ'⟩ := W.linkCoface_spec v τ'
    set t := (W.linkCoface v τ).1
    set i := (W.linkCoface v τ).2
    set t' := (W.linkCoface v τ').1
    set i' := (W.linkCoface v τ').2
    have htt : t ≠ t' := fun e => hne (W.linkSimplex_injective v 3 (by
      rw [← hτ, ← hτ', ← e, t.injective (hi.trans (e ▸ hi').symm)]))
    have hv : ∀ (s : W.Simplex 4) (k : Fin 5) (c : Fin 4), s.1 k = v →
        (s.face (k.succAbove c)).vertices = insert v ((s.face k).face c).vertices := by
      intro s k c hk
      simp only [OrderedSimplicialComplex.Simplex.vertices_face]
      rw [← hk, show (s.face k).1 c = s.1 (k.succAbove c) from rfl, Finset.erase_right_comm,
        Finset.insert_erase]
      exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne k c (s.injective e).symm,
        Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hface : t.face (i.succAbove a) = t'.face (i'.succAbove b) :=
      OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
        rw [hv t i a hi, hv t' i' b hi', hτ, hτ']
        exact congrArg (fun σ => insert v (W.linkSimplex v σ).vertices) he)
    have hpos : ∀ (k : Fin 5) (c : Fin 4), ∃ q, (k.succAbove c).succAbove q = k ∧
        (-1 : ℤˣ) ^ (k : ℕ) * (-1) ^ (c : ℕ) =
          -((-1) ^ ((k.succAbove c : Fin 5) : ℕ) * (-1) ^ (q : ℕ)) := by decide
    obtain ⟨q, hq, hsq⟩ := hpos i a
    obtain ⟨q', hq', hsq'⟩ := hpos i' b
    obtain rfl : q = q' := (t.face (i.succAbove a)).injective (by
      show t.1 _ = (t.face (i.succAbove a)).1 q'
      rw [hq, hface, hi, ← hi']
      exact congrArg t'.1 hq'.symm)
    show W.sign t' * (-1) ^ (i' : ℕ) * (-1) ^ (b : ℕ) =
      -(W.sign t * (-1) ^ (i : ℕ) * (-1) ^ (a : ℕ))
    rw [mul_assoc, hsq', mul_assoc, hsq, mul_neg, ← mul_assoc, mul_neg, neg_neg, ← mul_assoc,
      W.sign_coherent t t' _ _ htt hface, neg_mul, neg_neg]

/-- There is an oriented triangulation of the sphere by the link. -/
theorem exists_isOrientedTriangulation_sphereThree :
    ∃ h : geometricRealization (W.vertexLinkManifold v).toAbstractSimplicialComplex ≃ₜ SphereThree,
      (W.vertexLinkManifold v).IsOrientedTriangulation h (ManifoldOrientation.sphere 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)
  obtain ⟨g⟩ := W.nonempty_homeomorph_linkComplex v
  rcases OrientedSingularManifold.isOrientedTriangulation_or_neg (T := W.vertexLinkManifold v)
    (ManifoldOrientation.sphere 3) g with hg | hg
  · exact ⟨g, hg⟩
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let r := (ℝ ∙ u)ᗮ.reflection
  have hu : u ≠ 0 := fun h => by simpa [u] using congrArg (fun x => x 0) h
  have hdet : LinearMap.det r.toLinearEquiv.toLinearMap < 0 := by
    rw [show LinearMap.det r.toLinearEquiv.toLinearMap =
      (-1 : ℝ) ^ Module.finrank ℝ (ℝ ∙ u)ᗮᗮ from Submodule.det_reflection _,
      Submodule.orthogonal_orthogonal, finrank_span_singleton hu]
    norm_num
  have hr : IsTopologicallyOrientationPreserving (-ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) (sphereIsometryMap r) := by
    have h := (isTopologicallyOrientationPreserving_of_mdifferentiable
      ((contMDiff_sphereIsometryMap r).mdifferentiable (by simp))
      (isOrientationReversing_sphereIsometryMap r hdet)).neg_orientations
    rwa [neg_neg] at h
  exact ⟨g.trans (sphereIsometryMap r), hg.transport _ hr⟩

/-- The link, carried onto the sphere compatibly with the signs. -/
def linkHomeo :
    geometricRealization (W.vertexLinkManifold v).toAbstractSimplicialComplex ≃ₜ SphereThree :=
  (W.exists_isOrientedTriangulation_sphereThree v).choose

/-- Weights on the neighbours as weights on all vertices, none elsewhere. -/
def linkExtend (x : Fin (W.linkSize v) → ℝ) : V → ℝ :=
  FunOnFinite.linearMap ℝ ℝ (W.linkEmb v) x

theorem linkExtend_linkEmb (x : Fin (W.linkSize v) → ℝ) (i : Fin (W.linkSize v)) :
    W.linkExtend v x (W.linkEmb v i) = x i := by
  rw [linkExtend, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i
    (fun b hb hbi => absurd ((W.linkEmb v).injective (Finset.mem_filter.1 hb).2) hbi) (by simp)]

theorem linkExtend_eq_zero (x : Fin (W.linkSize v) → ℝ) {w : V} (hw : w ∉ range (W.linkEmb v)) :
    W.linkExtend v x w = 0 := by
  rw [linkExtend, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hw

theorem continuous_linkExtend : Continuous (W.linkExtend v) :=
  (FunOnFinite.linearMap ℝ ℝ (W.linkEmb v)).continuous_of_finiteDimensional

theorem positiveSupport_linkExtend (x : Fin (W.linkSize v) → ℝ) :
    PLSmoothing.positiveSupport (W.linkExtend v x) =
      (PLSmoothing.positiveSupport x).map (W.linkEmb v) := by
  ext w
  rw [PLSmoothing.mem_positiveSupport, Finset.mem_map]
  by_cases hw : w ∈ range (W.linkEmb v)
  · obtain ⟨i, rfl⟩ := hw
    simp [linkExtend_linkEmb, PLSmoothing.mem_positiveSupport]
  · rw [linkExtend_eq_zero _ _ _ hw]
    exact iff_of_false (lt_irrefl _) fun ⟨a, _, e⟩ => hw ⟨a, e⟩

theorem linkExtend_mem {x : Fin (W.linkSize v) → ℝ}
    (hx : x ∈ geometricRealization (W.linkComplex v).toAbstractSimplicialComplex) :
    W.linkExtend v x ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v := by
  have hs := PLSmoothing.positiveSupport_mem_faces hx
  refine ⟨PLSmoothing.mem_geometricRealization ((W.isRelLowerSet_faces hs.2).2
    (Finset.subset_insert _ _) hs.1.map) (fun w => ?_) ?_ fun w hw => ?_, ?_, ?_⟩
  · by_cases hw : w ∈ range (W.linkEmb v)
    · obtain ⟨i, rfl⟩ := hw
      rw [linkExtend_linkEmb]
      exact PLSmoothing.nonneg_of_mem hx i
    · rw [linkExtend_eq_zero _ _ _ hw]
  · rw [← PLSmoothing.sum_eq_one_of_mem hx,
      ← Finset.sum_subset ((Finset.univ : Finset _).map (W.linkEmb v)).subset_univ fun w _ hw =>
        W.linkExtend_eq_zero v x (by simpa using hw), Finset.sum_map]
    simp only [linkExtend_linkEmb]
  · by_cases hw' : w ∈ range (W.linkEmb v)
    · obtain ⟨i, rfl⟩ := hw'
      rw [linkExtend_linkEmb]
      exact PLSmoothing.eq_zero_of_notMem_positiveSupport hx fun h =>
        hw (Finset.mem_map_of_mem _ h)
    · exact linkExtend_eq_zero _ _ _ hw'
  · exact linkExtend_eq_zero _ _ _ fun ⟨i, e⟩ => W.linkEmb_ne v i e
  · rw [positiveSupport_linkExtend]
    exact hs.2

theorem mem_range_linkEmb_of_mem_vertexLink {y : V → ℝ}
    (hy : y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v) {w : V} (hw : y w ≠ 0) :
    w ∈ range (W.linkEmb v) := by
  rw [range_linkEmb]
  exact ⟨by simp only [Finset.mem_singleton]; rintro rfl; exact hw hy.2.1,
    (W.isRelLowerSet_faces hy.2.2).2 (Finset.insert_subset
      (Finset.mem_insert_of_mem (PLSmoothing.mem_positiveSupport.2
        (lt_of_le_of_ne (PLSmoothing.nonneg_of_mem hy.1 w) hw.symm)))
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))) (Finset.insert_nonempty _ _)⟩

theorem linkExtend_comp {y : V → ℝ}
    (hy : y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v) :
    W.linkExtend v (y ∘ W.linkEmb v) = y := funext fun w => by
  by_cases hw : w ∈ range (W.linkEmb v)
  · obtain ⟨i, rfl⟩ := hw
    exact linkExtend_linkEmb _ _ _ i
  · rw [linkExtend_eq_zero _ _ _ hw]
    by_contra h
    exact hw (W.mem_range_linkEmb_of_mem_vertexLink v hy fun h' => h h'.symm)

theorem comp_linkEmb_mem {y : V → ℝ}
    (hy : y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v) :
    y ∘ W.linkEmb v ∈ geometricRealization (W.linkComplex v).toAbstractSimplicialComplex := by
  have hs : insert v ((PLSmoothing.positiveSupport (y ∘ W.linkEmb v)).map (W.linkEmb v)) ∈
      W.faces := by
    rw [← positiveSupport_linkExtend, linkExtend_comp _ _ hy]
    exact hy.2.2
  have hsum : ∑ i, y (W.linkEmb v i) = 1 := by
    rw [← PLSmoothing.sum_eq_one_of_mem hy.1,
      ← Finset.sum_subset ((Finset.univ : Finset _).map (W.linkEmb v)).subset_univ fun w _ hw =>
        by_contra fun h => by simpa using hw (by
          simpa using W.mem_range_linkEmb_of_mem_vertexLink v hy h), Finset.sum_map]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, y (W.linkEmb v i) ≠ 0 by rw [hsum]; exact one_ne_zero)
  refine PLSmoothing.mem_geometricRealization (K := (W.linkComplex v).toAbstractSimplicialComplex)
    (s := PLSmoothing.positiveSupport (y ∘ W.linkEmb v))
    ⟨⟨i, PLSmoothing.mem_positiveSupport.2 (lt_of_le_of_ne (PLSmoothing.nonneg_of_mem hy.1 _)
      hi.symm)⟩, hs⟩ (fun j => PLSmoothing.nonneg_of_mem hy.1 _) hsum fun j hj => ?_
  by_contra h
  exact hj (PLSmoothing.mem_positiveSupport.2
    (lt_of_le_of_ne (PLSmoothing.nonneg_of_mem hy.1 _) (Ne.symm h)))

/-- The realisation of the link as the points of the whole opposite the vertex. -/
def linkPoints :
    geometricRealization (W.vertexLinkManifold v).toAbstractSimplicialComplex ≃ₜ
      PLSmoothing.vertexLink W.toAbstractSimplicialComplex v where
  toFun x := ⟨W.linkExtend v x.1, W.linkExtend_mem v x.2⟩
  invFun y := ⟨y.1 ∘ W.linkEmb v, W.comp_linkEmb_mem v y.2⟩
  left_inv x := Subtype.ext (funext fun i => W.linkExtend_linkEmb v x.1 i)
  right_inv y := Subtype.ext (W.linkExtend_comp v y.2)
  continuous_toFun := ((W.continuous_linkExtend v).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i : Fin (W.linkSize v) => ?_) _
    exact (continuous_apply (W.linkEmb v i)).comp continuous_subtype_val

theorem linkPoints_apply_linkEmb
    (x : geometricRealization (W.vertexLinkManifold v).toAbstractSimplicialComplex)
    (i : Fin (W.linkSize v)) : (W.linkPoints v x).1 (W.linkEmb v i) = x.1 i := by
  show W.linkExtend v x.1 (W.linkEmb v i) = _
  exact W.linkExtend_linkEmb v x.1 i

/-- The points opposite a vertex, carried onto the sphere compatibly with the signs. -/
def sphereOfLink : PLSmoothing.vertexLink W.toAbstractSimplicialComplex v ≃ₜ SphereThree :=
  (W.linkPoints v).symm.trans (W.linkHomeo v)

/-- The 4-simplices at a vertex, each with the position of the vertex in it. -/
abbrev Corner : Type := {p : W.Simplex 4 × Fin 5 // p.1.1 p.2 = v}

/-- The face opposite the vertex of a 4-simplex at it is a tetrahedron of the link. -/
theorem exists_linkSimplex_eq_face {v : V} (p : W.Corner v) :
    ∃ τ : (W.linkComplex v).Simplex 3, W.linkSimplex v τ = p.1.1.face p.1.2 := by
  set s := p.1.1.face p.1.2
  have hv : v ∈ p.1.1.vertices := Finset.mem_image.2 ⟨p.1.2, Finset.mem_univ _, p.2⟩
  have hs : p.1.1.vertices.erase v = s.vertices := by
    rw [OrderedSimplicialComplex.Simplex.vertices_face, p.2]
  have hin : insert v s.vertices ∈ W.faces := by
    rw [← hs, Finset.insert_erase hv]
    exact p.1.1.2.2
  have hr : ∀ k, s.1 k ∈ range (W.linkEmb v) := fun k => by
    obtain ⟨c, hc⟩ := W.exists_map_linkEmb_eq v (show p.1.1.vertices ∈ W.faces from p.1.1.2.2) hv
    have hk : s.1 k ∈ c.map (W.linkEmb v) := by
      rw [hc, hs]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hk
    exact ⟨a, ha⟩
  choose g hg using hr
  have he : W.linkEmb v ∘ g = s.1 := funext hg
  have hmap : (Finset.univ.image g).map (W.linkEmb v) = s.vertices := by
    rw [OrderedSimplicialComplex.map_image, he]
    rfl
  refine ⟨⟨g, fun i j hij => ⟨?_, ?_⟩, Finset.univ_nonempty.image _, ?_⟩, Subtype.ext he⟩
  · rw [hg, hg]
    exact s.2.1 i j hij
  · refine (W.isRelLowerSet_faces hin).2 (Finset.insert_subset_insert _ ?_)
      (Finset.insert_nonempty _ _)
    simp [Finset.map_insert, hg, Finset.insert_subset_iff,
      OrderedSimplicialComplex.Simplex.vertices]
  · rw [hmap]
    exact hin

theorem linkPoints_toRealization (τ : (W.vertexLinkManifold v).Simplex 3)
    (s : stdSimplex ℝ (Fin 4)) :
    (W.linkPoints v (τ.toRealization s)).1 = ⇑(stdSimplex.map (W.linkSimplex v τ).1 s) := by
  show W.linkExtend v ⇑(stdSimplex.map τ.1 s) = ⇑(stdSimplex.map (W.linkEmb v ∘ τ.1) s)
  rw [linkExtend, ← stdSimplex.map_coe]
  exact congrArg (fun z : stdSimplex ℝ V => (z : V → ℝ))
    (stdSimplex.map_comp_apply τ.1 (W.linkEmb v) s)

theorem facet_mem {v : V} (p : W.Corner v) (s : stdSimplex ℝ (Fin 4)) :
    ⇑(stdSimplex.map (p.1.1.face p.1.2).1 s) ∈
      PLSmoothing.vertexLink W.toAbstractSimplicialComplex v := by
  obtain ⟨τ, hτ⟩ := W.exists_linkSimplex_eq_face p
  rw [← hτ, ← W.linkPoints_toRealization v τ s]
  exact (W.linkPoints v (τ.toRealization s)).2

/-- The face opposite a vertex of a 4-simplex, as a singular simplex in the points opposite the
vertex. -/
def facet {v : V} (p : W.Corner v) :
    C(stdSimplex ℝ (Fin 4), PLSmoothing.vertexLink W.toAbstractSimplicialComplex v) where
  toFun s := ⟨stdSimplex.map (p.1.1.face p.1.2).1 s, W.facet_mem p s⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (stdSimplex.continuous_map _)).subtype_mk _

/-- The link of an edge is a two-sphere: its points are carried continuously and bijectively onto
the unit sphere. -/
theorem exists_bijOn_sphere_edgeLink {w : V} (hwv : w ≠ v) (he : {v, w} ∈ W.faces) :
    ∃ θ : (V → ℝ) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn θ {y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v |
          y w = 0 ∧ insert w (insert v (PLSmoothing.positiveSupport y)) ∈ W.faces} ∧
        BijOn θ {y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v |
          y w = 0 ∧ insert w (insert v (PLSmoothing.positiveSupport y)) ∈ W.faces}
              (sphere 0 1) := by
  obtain ⟨j, rfl⟩ : w ∈ range (W.linkEmb v) := by
    rw [W.range_linkEmb]
    refine ⟨by simpa using hwv, ?_⟩
    rwa [Finset.pair_comm] at he
  obtain ⟨θ, hθ, hb⟩ := (W.linkTriangulation v).exists_bijOn_sphere
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) j
  set E := {y ∈ PLSmoothing.vertexLink W.toAbstractSimplicialComplex v |
    y (W.linkEmb v j) = 0 ∧
      insert (W.linkEmb v j) (insert v (PLSmoothing.positiveSupport y)) ∈ W.faces}
  have hiff : ∀ x : Fin (W.linkSize v) → ℝ,
      insert (W.linkEmb v j) (insert v (PLSmoothing.positiveSupport (W.linkExtend v x))) ∈ W.faces ↔
        insert j (PLSmoothing.positiveSupport x) ∈ (W.linkComplex v).faces := fun x => by
    rw [positiveSupport_linkExtend, Finset.insert_comm, ← Finset.map_insert, mem_faces_linkComplex]
    exact ⟨fun h => ⟨Finset.insert_nonempty _ _, h⟩, And.right⟩
  have hto : MapsTo (fun y : V → ℝ => y ∘ W.linkEmb v) E
      (PLSmoothing.vertexLink (W.linkTriangulation v).complex j) := by
    rintro y ⟨hy, hy0, hyf⟩
    refine ⟨W.comp_linkEmb_mem v hy, hy0, (hiff (y ∘ W.linkEmb v)).1 ?_⟩
    rwa [linkExtend_comp _ _ hy]
  have hbij : BijOn (fun y : V → ℝ => y ∘ W.linkEmb v) E
      (PLSmoothing.vertexLink (W.linkTriangulation v).complex j) := by
    refine ⟨hto, fun y hy y' hy' h => ?_, fun x hx => ⟨W.linkExtend v x,
      ⟨W.linkExtend_mem v hx.1, (W.linkExtend_linkEmb v x j).trans hx.2.1, (hiff x).2 hx.2.2⟩,
      funext (W.linkExtend_linkEmb v x)⟩⟩
    rw [← W.linkExtend_comp v hy.1, ← W.linkExtend_comp v hy'.1]
    exact congrArg _ h
  exact ⟨θ ∘ fun y => y ∘ W.linkEmb v, hθ.comp
    (continuous_pi fun _ => continuous_apply _).continuousOn hto, hb.comp hbij⟩

end OrientedCombinatorialFourManifold

end Canon

end
