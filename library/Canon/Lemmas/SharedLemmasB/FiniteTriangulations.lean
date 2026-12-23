/-
Finite triangulations, in the two forms of the library.
-/
import Canon.Lemmas.Checks.GluedSimplices
import Canon.Lemmas.Checks.WhiteheadTriangulation
import Canon.Lemmas.Triangulation.SimplicialComplexLink

/-!
# Triangulations by abstract and by geometric complexes

`TriangulationB X` consists of an abstract complex on finitely many numbered vertices and a
homeomorphism from its standard realisation onto `X`, `SpaceTriangulation X E` of a geometric
complex of the normed space `E`, perhaps infinite, and a homeomorphism from its polyhedron.  The
first are the second with finitely many simplices, up to numbering and placing the vertices; on a
compact space these are all.

## Main definitions and results

* `SharedLemmasB.FiniteTriangulations.Agree`: the two are the same up to placing the vertices.
* `exists_spaceTriangulation`, `exists_triangulation`: both directions.
* `existsUnique_spaceTriangulation`: a placement of the vertices leaves no further choice.
* `finite_of_compactSpace`: on a compact space every triangulation is finite.
-/

open Set Topology Geometry Checks.GluedSimplices AbstractSimplicialComplex

namespace SharedLemmasB.FiniteTriangulations

variable {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- The barycentric coordinates of a point of a standard simplex of a complex, as a point of its
standard realisation. -/
noncomputable def coordsPoint (x : Simplices K) : K.stdRealization :=
  ⟨coords x.2, mem_iUnion₂.2 ⟨_, x.1.2, ⟨coords_nonneg _, by
    rw [← sum_coords x.2]
    exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
      by_contra h
      exact hv (mem_of_coords_ne_zero h)).symm⟩, fun v hv => by
    by_contra h
    exact hv (mem_of_coords_ne_zero h)⟩⟩

/-- The realisation glued from standard simplices is the standard one. -/
theorem exists_realization_homeomorph (K : AbstractSimplicialComplex ι) :
    ∃ e : Realization K ≃ₜ K.stdRealization, ∀ x, e (Quot.mk _ x) = coordsPoint x := by
  let f : Realization K → K.stdRealization :=
    Quot.lift coordsPoint fun x y ⟨h, _, e⟩ => Subtype.ext (by
      simp only [coordsPoint, e, coords_faceMap])
  have hc : Continuous f := by
    refine continuous_quot_lift _ (continuous_sigma fun s => Continuous.subtype_mk
      (continuous_pi fun v => ?_) _)
    by_cases hv : v ∈ (s : Finset ι)
    · simp only [coords, dif_pos hv]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [coords, dif_neg hv]
      exact continuous_const
  have hi : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact Quot.eqvGen_sound (eqvGen_of_coords_eq (congrArg Subtype.val hxy))
  have hs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨s, hs, hy, h0⟩ := mem_iUnion₂.1 hy
    have h1 : ∑ v ∈ s, y v = 1 := by
      rw [← hy.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h0 v hv
    exact ⟨Quot.mk _ ⟨⟨s, hs⟩, ofCoords s y (fun v _ => hy.1 v) h1⟩,
      Subtype.ext (coords_ofCoords (fun v _ => hy.1 v) h1 h0)⟩
  have : CompactSpace (Realization K) := inferInstanceAs (CompactSpace (Quot _))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩) hc, fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the vertices of the abstract complex `K` are placed so as to span the simplices of `L`, then
the standard realisation of `K` is the polyhedron of `L`: a point goes to the combination of the
vertices with its coordinates. -/
theorem exists_homeomorph_polyhedron {L : SimplicialComplex ℝ E} {Φ : ι → E}
    (h : IsPlacement K L Φ) :
    ∃ e : K.stdRealization ≃ₜ L.Polyhedron, ∀ y, (e y).1 = ∑ v, y.1 v • Φ v := by
  obtain ⟨e, he⟩ := exists_realization_homeomorph K
  obtain ⟨f, hf⟩ := h.exists_homeomorph
  have hs : ∀ y : K.stdRealization, ∃ x, coordsPoint x = y := fun y => by
    obtain ⟨x, hx⟩ := Quot.exists_rep (e.symm y)
    exact ⟨x, (he x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply y))⟩
  refine ⟨e.symm.trans f, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  refine (congrArg (fun w => (f w).1) (e.symm_apply_eq.2 (he x).symm)).trans
    ((congrArg Subtype.val (hf x)).trans ?_)
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
    rw [coords, dif_neg hv, zero_smul]

variable {X : Type*} [TopologicalSpace X]

/-- The triangulation `T` by an abstract complex and the triangulation `S` by a complex of the
normed space `E` are the same up to placing the vertex `i` at `Φ i`: the simplices correspond, and
so do the points with given barycentric coordinates. -/
structure Agree (T : TriangulationB X) (S : SpaceTriangulation X E) (Φ : Fin T.numVertices → E) :
    Prop where
  /-- The simplices correspond. -/
  isPlacement : IsPlacement T.complex S.complex Φ
  /-- The points correspond. -/
  homeo_eq : ∀ (y : T.complex.stdRealization) (z : S.complex.Polyhedron),
    z.1 = ∑ i, y.1 i • Φ i → S.homeo z = T.toHomeomorph y

/-- Wherever the vertices of a triangulation by an abstract complex are placed so as to span the
simplices of a geometric complex, there is exactly one triangulation by this complex that agrees
with it. -/
theorem existsUnique_spaceTriangulation (T : TriangulationB X) {L : SimplicialComplex ℝ E}
    {Φ : Fin T.numVertices → E} (h : IsPlacement T.complex L Φ) :
    ∃! S : SpaceTriangulation X E, S.complex = L ∧ Agree T S Φ := by
  obtain ⟨e, he⟩ := exists_homeomorph_polyhedron h
  refine ⟨⟨L, e.symm.trans T.toHomeomorph⟩, ⟨rfl, h, fun y z hz =>
    congrArg T.toHomeomorph (e.symm_apply_eq.2 (Subtype.ext (hz.trans (he y).symm)))⟩, ?_⟩
  rintro ⟨_, f⟩ ⟨rfl, -, hf⟩
  congr 1
  ext z
  exact hf (e.symm z) z (by rw [← he, e.apply_symm_apply])

/-- Every triangulation by an abstract complex is one by a geometric complex of a Euclidean space,
with the basis vectors as vertices. -/
theorem exists_spaceTriangulation (T : TriangulationB X) :
    ∃ S : SpaceTriangulation X (EuclideanSpace ℝ (Fin T.numVertices)),
      Agree T S fun i => EuclideanSpace.single i 1 := by
  obtain ⟨S, ⟨-, hS⟩, -⟩ := existsUnique_spaceTriangulation T
    (L := TriangulationB.euclideanComplex T.complex)
    (Φ := fun i => EuclideanSpace.single i (1 : ℝ))
    ⟨TriangulationB.linearIndependent_euclideanSpace_single.injective, fun t => by
      classical
      rw [TriangulationB.faces_euclideanComplex]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, Finset.coe_image⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans h.symm)⟩⟩
  exact ⟨S, hS⟩

/-- A triangulation by a geometric complex with finitely many simplices is one by an abstract
complex: number the vertices. -/
theorem exists_triangulation (S : SpaceTriangulation X E) (hS : S.complex.faces.Finite) :
    ∃ (T : TriangulationB X) (Φ : Fin T.numVertices → E), Agree T S Φ := by
  classical
  set L := S.complex with hL
  have : Finite L.vertices := (hS.preimage Finset.singleton_injective.injOn).to_subtype
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin L.vertices
  let emb : Fin n ↪ E := σ.symm.toEmbedding.trans (.subtype _)
  let K : AbstractSimplicialComplex (Fin n) :=
    { faces := {s | s.map emb ∈ L.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (L.nonempty_of_mem_faces hs), fun t hts ht =>
          L.down_closed hs (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
      singleton_mem := fun i => by
        change ({i} : Finset (Fin n)).map emb ∈ L.faces
        rw [Finset.map_singleton]
        exact (σ.symm i).2 }
  have h : IsPlacement K L emb := by
    refine ⟨emb.injective, fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have ht' : t ⊆ Finset.univ.map emb := fun v hv => Finset.mem_map.2
        ⟨σ ⟨v, L.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩,
          Finset.mem_univ _, by simp [emb]⟩
      obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.1 ht'
      exact ⟨s, ht, Finset.coe_map _ _⟩
    · rintro ⟨s, hs, hst⟩
      exact (Finset.coe_injective ((Finset.coe_map _ _).trans hst.symm) : s.map emb = t) ▸ hs
  obtain ⟨e, he⟩ := exists_homeomorph_polyhedron h
  refine ⟨TriangulationB.ofHomeomorph K (e.trans S.homeo), emb, h, fun y z hz => ?_⟩
  exact congrArg S.homeo (Subtype.ext (hz.trans (he y).symm))

/-- A triangulation by a geometric complex that is one by an abstract complex has finitely many
simplices. -/
theorem Agree.finite {T : TriangulationB X} {S : SpaceTriangulation X E}
    {Φ : Fin T.numVertices → E} (h : Agree T S Φ) : S.complex.faces.Finite := by
  classical
  refine (Set.finite_range fun s : Finset (Fin T.numVertices) => s.image Φ).subset fun t ht => ?_
  obtain ⟨s, -, hst⟩ := (h.isPlacement.2 t).1 ht
  exact ⟨s, Finset.coe_injective (Finset.coe_image.trans hst.symm)⟩

/-- A complex with compact polyhedron has finitely many simplices. -/
theorem finite_of_compactSpace [CompactSpace X] (S : SpaceTriangulation X E) :
    S.complex.faces.Finite := by
  have : CompactSpace S.complex.Polyhedron := S.homeo.symm.compactSpace
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover _
    (Checks.WhiteheadTriangulation.eventually_forall_mem (K := S.complex))
  refine (F.finite_toSet.biUnion fun x _ =>
    Checks.WhiteheadTriangulation.finite_faces_through S.isStarFinite x).subset fun t ht => ?_
  obtain ⟨v, hv⟩ := S.complex.nonempty_of_mem_faces ht
  have hvt : v ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ hv
  obtain ⟨x, hx, hxv⟩ := mem_iUnion₂.1 (hF.ge (mem_univ
    (⟨v, S.complex.convexHull_subset_space ht hvt⟩ : S.complex.Polyhedron)))
  exact mem_biUnion hx ⟨ht, hxv t ht hvt⟩

/-- **On a compact space the two notions of a triangulation agree.** -/
theorem exists_triangulation_of_compactSpace [CompactSpace X] (S : SpaceTriangulation X E) :
    ∃ (T : TriangulationB X) (Φ : Fin T.numVertices → E), Agree T S Φ :=
  exists_triangulation S (finite_of_compactSpace S)

end SharedLemmasB.FiniteTriangulations
