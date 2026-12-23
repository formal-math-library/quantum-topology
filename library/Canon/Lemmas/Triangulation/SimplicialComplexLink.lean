/-
Geometric simplicial complexes with finitely many faces and triangulations.
-/
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Lemmas.Triangulation.SimplexBoundary
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Geometric simplicial complexes and triangulations

Mathlib's geometric simplicial complexes (`Geometry.SimplicialComplex`) with finitely many faces
and the triangulations of `TriangulationB` describe the same spaces.

## Main results

* `TriangulationB.injOn_linearCombination_closedFace`: barycentric coordinates in a simplex with
  affinely independent vertices are unique.
* `TriangulationB.nonempty_of_simplicialComplex`: the underlying space of a geometric simplicial
  complex with finitely many faces, in a Hausdorff topological vector space, is triangulated.
* `TriangulationB.euclideanComplex`: the geometric simplicial complex in the Euclidean space
  `ℝⁿ` of an abstract simplicial complex on `n` vertices; its faces are the sets of basis vectors
  indexed by the faces of the abstract complex, and there are finitely many.
* `TriangulationB.nonempty_homeomorph_space_euclideanComplex`: its underlying space is
  homeomorphic to the realisation of the abstract complex.
* `TriangulationB.nonempty_homeomorph_space_euclideanComplex_simplexBoundaryB`: for the boundary
  of the simplex with `n + 2` vertices this space is homeomorphic to the unit sphere `Sⁿ`.
-/

open Set

namespace TriangulationB

open AbstractSimplicialComplex

section Coordinates

variable {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric coordinates in a simplex with affinely independent vertices are unique: the map
taking coordinates to the combination of the points `p i` is injective on the closed face spanned
by `s` when the points `p i` with `i` in `s` are affinely independent. -/
theorem injOn_linearCombination_closedFace (p : ι → E) (s : Finset ι)
    (hs : AffineIndependent ℝ fun i : s => p i) :
    InjOn (Fintype.linearCombination ℝ p) (closedFace s) := by
  classical
  have hsum : ∀ z ∈ closedFace s, (∑ i : s, z i = 1) ∧
      Fintype.linearCombination ℝ p z = ∑ i : s, z i • p i := fun z hz => by
    obtain ⟨⟨-, h1⟩, hz0⟩ := hz
    constructor
    · rw [← h1, Finset.sum_coe_sort s fun i => z i]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz0 i hi
    · rw [Fintype.linearCombination_apply, Finset.sum_coe_sort s fun i => z i • p i]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [hz0 i hi, zero_smul]).symm
  intro x hx y hy hxy
  obtain ⟨hx1, hxL⟩ := hsum x hx
  obtain ⟨hy1, hyL⟩ := hsum y hy
  have hcomb : Finset.univ.affineCombination ℝ (fun i : s => p i) (fun i => x i) =
      Finset.univ.affineCombination ℝ (fun i : s => p i) (fun i => y i) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx1,
      Finset.affineCombination_eq_linear_combination _ _ _ hy1, ← hxL, ← hyL, hxy]
  have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 hs _ _ hx1 hy1 hcomb
  funext i
  by_cases hi : i ∈ s
  · exact congrFun hw ⟨i, hi⟩
  · rw [hx.2 i hi, hy.2 i hi]

end Coordinates

section Geometric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- The underlying space of a geometric simplicial complex with finitely many faces is
triangulated: by the abstract complex on its vertices whose faces are the faces of the complex. -/
theorem nonempty_of_simplicialComplex (C : Geometry.SimplicialComplex ℝ E)
    (hC : C.faces.Finite) : Nonempty (TriangulationB C.space) := by
  classical
  let V : Finset E := hC.toFinset.biUnion (id : Finset E → Finset E)
  have hV : ∀ s ∈ C.faces, s ⊆ V := fun s hs =>
    Finset.subset_biUnion_of_mem (id : Finset E → Finset E) (hC.mem_toFinset.2 hs)
  let emb : V ↪ E := Function.Embedding.subtype _
  let K : PreAbstractSimplicialComplex V :=
    { faces := {s | s.map emb ∈ C.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (C.nonempty_of_mem_faces hs), fun t hts ht =>
          C.down_closed hs (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩ }
  have hface : ∀ t ∈ C.faces, ∃ s ∈ K.faces, s.map emb = t := fun t ht => by
    have h : (t.subtype (· ∈ V)).map emb = t := Finset.subtype_map_of_mem (hV t ht)
    exact ⟨t.subtype (· ∈ V), show _ ∈ C.faces from h.symm ▸ ht, h⟩
  have hcoe : ∀ s : Finset V,
      (fun i : V => (i : E)) '' (s : Set V) = ((s.map emb : Finset E) : Set E) := fun s => by
    rw [Finset.coe_map]
    rfl
  have hind : ∀ u ∈ K.faces, AffineIndependent ℝ fun i : u => ((i : V) : E) := fun u hu =>
    (C.indep hu).comp_embedding
      ⟨fun i : u => (⟨((i : V) : E), Finset.mem_map_of_mem emb i.2⟩ : ↥(u.map emb)),
        fun a b hab => Subtype.ext (Subtype.ext
          (congrArg (fun z : ↥(u.map emb) => (z : E)) hab))⟩
  have hinj : InjOn (Fintype.linearCombination ℝ fun i : V => (i : E))
      (⋃ s ∈ K.faces, closedFace s) := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hxz : Fintype.linearCombination ℝ (fun i : V => (i : E)) x ∈
        convexHull ℝ ((s.map emb : Finset E) : Set E) := by
      rw [← hcoe, ← linearCombination_image_closedFace]
      exact mem_image_of_mem _ hxs
    have hyz : Fintype.linearCombination ℝ (fun i : V => (i : E)) x ∈
        convexHull ℝ ((t.map emb : Finset E) : Set E) := by
      rw [hxy, ← hcoe, ← linearCombination_image_closedFace]
      exact mem_image_of_mem _ hyt
    have hz := C.inter_subset_convexHull hs ht ⟨hxz, hyz⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, ← hcoe, ← linearCombination_image_closedFace] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hxw : x = w := injOn_linearCombination_closedFace _ s (hind s hs) hxs
      (closedFace_mono Finset.inter_subset_left hw) hwz.symm
    have hyw : y = w := injOn_linearCombination_closedFace _ t (hind t ht) hyt
      (closedFace_mono Finset.inter_subset_right hw) (hxy ▸ hwz.symm)
    rw [hxw, hyw]
  obtain ⟨T⟩ := nonempty_of_injOn_linearCombination K (fun i : V => (i : E)) hinj
  have hspace : (⋃ s ∈ K.faces, convexHull ℝ ((fun i : V => (i : E)) '' (s : Set V))) =
      C.space := by
    ext z
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hz⟩
      exact ⟨s.map emb, hs, by rwa [← hcoe]⟩
    · rintro ⟨t, ht, hz⟩
      obtain ⟨s, hs, rfl⟩ := hface t ht
      exact ⟨s, hs, by rwa [hcoe]⟩
  exact ⟨⟨T.numVertices, T.faces, T.nonempty_of_mem, T.down_closed, T.singleton_mem,
    T.toHomeomorph.trans (Homeomorph.setCongr hspace)⟩⟩

end Geometric

section Euclidean

variable {n : ℕ}

/-- The basis vectors of the Euclidean space `ℝⁿ` are linearly independent. -/
theorem linearIndependent_euclideanSpace_single :
    LinearIndependent ℝ fun i : Fin n => EuclideanSpace.single i (1 : ℝ) := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent
  have he : (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
    funext i
    simp
  rwa [he]

open Classical in
/-- The geometric simplicial complex in the Euclidean space `ℝⁿ` whose faces are the sets of
basis vectors indexed by the faces of an abstract simplicial complex on `n` vertices. -/
noncomputable def euclideanComplex (K : AbstractSimplicialComplex (Fin n)) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    (K.toPreAbstractSimplicialComplex.map fun i => EuclideanSpace.single i (1 : ℝ))
    (linearIndependent_euclideanSpace_single.affineIndependent.range.mono fun x hx => by
      obtain ⟨_, ⟨s, -, rfl⟩, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact mem_range_self i)

open Classical in
/-- The faces of the geometric complex of an abstract complex are the sets of basis vectors
indexed by its faces. -/
theorem faces_euclideanComplex (K : AbstractSimplicialComplex (Fin n)) :
    (euclideanComplex K).faces =
      (fun s : Finset (Fin n) => s.image fun i => EuclideanSpace.single i (1 : ℝ)) '' K.faces :=
  rfl

/-- The geometric complex of an abstract complex on `n` vertices has finitely many faces. -/
theorem finite_faces_euclideanComplex (K : AbstractSimplicialComplex (Fin n)) :
    (euclideanComplex K).faces.Finite :=
  (Set.toFinite K.faces).image _

/-- The number of faces of the geometric complex is the number of faces of the abstract
complex. -/
theorem ncard_faces_euclideanComplex (K : AbstractSimplicialComplex (Fin n)) :
    (euclideanComplex K).faces.ncard = K.faces.ncard := by
  classical
  rw [faces_euclideanComplex]
  exact Set.ncard_image_of_injective _
    (Finset.image_injective linearIndependent_euclideanSpace_single.injective)

/-- The underlying space of the geometric complex of an abstract complex is homeomorphic to the
realisation of the abstract complex. -/
theorem nonempty_homeomorph_space_euclideanComplex (K : AbstractSimplicialComplex (Fin n)) :
    Nonempty ((euclideanComplex K).space ≃ₜ K.stdRealization) := by
  classical
  let Φ : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have hΦ : (Fintype.linearCombination ℝ (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) :
      (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = Φ := by
    funext x
    ext j
    simp [Φ, Fintype.linearCombination_apply, Pi.single_apply]
  have hspace : (euclideanComplex K).space = Φ '' K.stdRealization := by
    rw [← hΦ, stdRealization, image_iUnion₂]
    simp only [linearCombination_image_closedFace]
    ext z
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion₂]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hz⟩
      exact ⟨s, hs, by rwa [Finset.coe_image] at hz⟩
    · rintro ⟨s, hs, hz⟩
      exact ⟨s.image fun i => EuclideanSpace.single i (1 : ℝ), ⟨s, hs, rfl⟩,
        by rwa [Finset.coe_image]⟩
  exact ⟨(Homeomorph.setCongr hspace).trans (Φ.image K.stdRealization).symm⟩

/-- The realisation of the complex of the proper faces of the simplex with `n + 2` vertices is
the set of the points of the standard simplex with a vanishing coordinate. -/
theorem stdRealization_simplexBoundaryB (n : ℕ) :
    (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization =
      {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} := by
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hy1, hy2⟩ := mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hcon
      exact hs.2 (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    exact ⟨hy1, i, hy2 i hi⟩
  · rintro ⟨hy, i, hi⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.erase i,
      AbstractSimplicialComplex.erase_univ_mem_faces_simplexBoundary i, hy, fun j hj => ?_⟩
    have hji : j = i := by simpa using hj
    rw [hji]
    exact hi

/-- The simplex with `n + 2` vertices has `2 ^ (n + 2) - 2` proper faces. -/
theorem ncard_faces_simplexBoundaryB (n : ℕ) :
    (AbstractSimplicialComplex.simplexBoundaryB n).faces.ncard = 2 ^ (n + 2) - 2 := by
  have hfaces : (AbstractSimplicialComplex.simplexBoundaryB n).faces =
      (univ : Set (Finset (Fin (n + 2)))) \ {∅, Finset.univ} := by
    ext s
    simp only [AbstractSimplicialComplex.mem_faces_simplexBoundary, mem_sdiff, mem_univ,
      mem_insert_iff, mem_singleton_iff, true_and, not_or, Finset.nonempty_iff_ne_empty]
  have hne : (∅ : Finset (Fin (n + 2))) ≠ Finset.univ := fun h =>
    Finset.notMem_empty (0 : Fin (n + 2)) (h ▸ Finset.mem_univ 0)
  rw [hfaces, Set.ncard_sdiff (subset_univ _), Set.ncard_univ, Set.ncard_pair hne,
    Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]

/-- The boundary of the standard simplex of `ℝⁿ⁺²`, as a geometric simplicial complex, has an
underlying space homeomorphic to the unit sphere `Sⁿ`. -/
theorem nonempty_homeomorph_space_euclideanComplex_simplexBoundaryB (n : ℕ) :
    Nonempty ((euclideanComplex (AbstractSimplicialComplex.simplexBoundaryB n)).space ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_space_euclideanComplex
    (AbstractSimplicialComplex.simplexBoundaryB n)
  obtain ⟨f⟩ := SimplexBall.nonempty_homeomorph_sphere n
  exact ⟨e.trans ((Homeomorph.setCongr (stdRealization_simplexBoundaryB n)).trans f)⟩

end Euclidean

end TriangulationB
