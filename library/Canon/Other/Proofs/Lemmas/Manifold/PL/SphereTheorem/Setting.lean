import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# A polyhedron in a 3-manifold and its preimage in a covering

The setting of the proof of the sphere theorem: a finite complex `K` which is a polyhedral
3-manifold lies, in a larger complex `K₂`, in a 3-manifold `M` such that what is outside its
interior has no compact component free of the boundary of `M`. In a covering of `M` the simplices
of `K` lift to finite sets of vertices; cuts are sets of lifted tetrahedra which are constant at
each component over the outside.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The part of `M` outside the interior of the polyhedron. -/
def outside (K : SimplicialComplex ℝ E) (ρ : E → M) : Set M :=
  (ρ '' (K.space \ plBoundary 3 K.space))ᶜ

/-- A polyhedral 3-manifold `K` inside a complex `K₂` carried into a 3-manifold by `ρ`, with
coordinates `coord` inverse to it, below a covering `p`: the complex `K₂` is a neighbourhood of
`K`, the interior of `K` is open and off the boundary, and the components of the outside are
non-compact or reach the boundary. -/
structure IsCoveredPolyhedron [ChartedSpace (EuclideanHalfSpace 3) M] (p : X → M)
    (K K₂ : SimplicialComplex ℝ E) (ρ : E → M) (coord : M → E) : Prop where
  isCoveringMap : IsCoveringMap p
  finite : K₂.faces.Finite
  subset : K.faces ⊆ K₂.faces
  manifold : IsPLManifoldSet 3 K.space
  isPLMapOn : IsPLMapOn (𝓡∂ 3) ρ K₂.space
  coord_apply : ∀ y ∈ K₂.space, coord (ρ y) = y
  continuous_coord : Continuous coord
  nhds : ∀ y ∈ K.space, ρ '' K₂.space ∈ 𝓝 (ρ y)
  isOpen_interior : IsOpen (ρ '' (K.space \ plBoundary 3 K.space))
  image_subset_range : ρ '' K.space ⊆ range p
  interior_off_boundary : Disjoint (ρ '' (K.space \ plBoundary 3 K.space)) ((𝓡∂ 3).boundary M)
  exists_outer_face : ∀ y ∈ K₂.space, ρ y ∈ outside K ρ → ∃ t ∈ K₂.faces,
    y ∈ convexHull ℝ (t : Set E) ∧ ρ '' convexHull ℝ (t : Set E) ⊆ outside K ρ
  inter_boundary_nonempty : ∀ x ∈ outside K ρ, x ∈ range p →
    IsCompact (connectedComponentIn (outside K ρ) x) →
    (connectedComponentIn (outside K ρ) x ∩ (𝓡∂ 3).boundary M).Nonempty

/-- A continuous lift of the map on a closed simplex. -/
def IsSimplexLift (p : X → M) (ρ : E → M) (s : Finset E) (σ : E → X) : Prop :=
  ContinuousOn σ (convexHull ℝ (s : Set E)) ∧ ∀ y ∈ convexHull ℝ (s : Set E), p (σ y) = ρ y

/-- The vertex sets of the lifts of the faces of a complex. -/
def liftedFaces (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) : Set (Finset X) :=
  {a | ∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧ a = s.image σ}

/-- The lifted tetrahedra. -/
def tetrahedra (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) : Set (Finset X) :=
  {q ∈ liftedFaces p K ρ | q.card = 4}

/-- The triangles between a set of lifted tetrahedra and the others. -/
def cutTriangles (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) :
    Set (Finset X) :=
  {t | t.card = 3 ∧ ∃ q ∈ A, ∃ q' ∈ tetrahedra p K ρ \ A, t ⊆ q ∧ t ⊆ q'}

/-- A set of lifted tetrahedra which is finite and has no vertex over the outside. -/
def IsSmall (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) : Prop :=
  A.Finite ∧ ∀ q ∈ A, ∀ v ∈ q, p v ∉ outside K ρ

/-- A set of lifted tetrahedra with finitely many triangles to the others, which for each component
over the outside has all or none of the tetrahedra with a vertex there. -/
structure IsCut (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) :
    Prop where
  subset : A ⊆ tetrahedra p K ρ
  finite : (cutTriangles p K ρ A).Finite
  mem_iff : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, ∀ v ∈ q, ∀ v' ∈ q',
    p v ∈ outside K ρ → v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v → (q ∈ A ↔ q' ∈ A)

/-- A cut neither side of which is small. -/
def IsLargeCut (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) : Prop :=
  IsCut p K ρ A ∧ ¬ IsSmall p K ρ A ∧ ¬ IsSmall p K ρ (tetrahedra p K ρ \ A)

variable [ChartedSpace (EuclideanHalfSpace 3) M] {p : X → M} {K K₂ : SimplicialComplex ℝ E}
  {ρ : E → M} {coord : M → E}

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord) {s t : Finset E} {σ τ : E → X}

include h

/-- The space of `K` lies in that of `K₂`. -/
theorem space_subset : K.space ⊆ K₂.space := fun y hy ↦ by
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
  exact SimplicialComplex.mem_space_iff.2 ⟨s, h.subset hs, hys⟩

/-- The polyhedron is embedded. -/
theorem injOn : InjOn ρ K₂.space :=
  fun y hy z hz e ↦ by rw [← h.coord_apply y hy, e, h.coord_apply z hz]

/-- The complex `K` is finite. -/
theorem finite_K : K.faces.Finite := h.finite.subset h.subset

/-- A closed simplex of `K₂` lifts through any point over one of its points. -/
theorem exists_lift (hs : s ∈ K₂.faces) {y : E} (hy : y ∈ convexHull ℝ (s : Set E)) {z : X}
    (hz : p z = ρ y) : ∃ σ, IsSimplexLift p ρ s σ ∧ σ y = z := by
  have hsub : convexHull ℝ (s : Set E) ⊆ K₂.space :=
    SimplicialComplex.convexHull_subset_space hs
  have := (convex_convexHull ℝ (s : Set E)).contractibleSpace ⟨y, hy⟩
  have := (convex_convexHull ℝ (s : Set E)).locallyPathConnectedSpace
  obtain ⟨F, ⟨hFy, hF⟩, -⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun w : convexHull ℝ (s : Set E) ↦ ρ w,
      continuousOn_iff_continuous_domRestrict.1 (h.isPLMapOn.1.mono hsub)⟩ ⟨y, hy⟩ z hz
  refine ⟨fun w ↦ if hw : w ∈ convexHull ℝ (s : Set E) then F ⟨w, hw⟩ else z, ⟨?_, fun w hw ↦ ?_⟩,
    by simp [hy, hFy]⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun w ↦ by simp [Set.domRestrict_apply, w.2]
  · simp only [dif_pos hw]
    exact congrFun hF ⟨w, hw⟩

/-- Two lifts of a closed simplex which agree at one point agree. -/
theorem eqOn_lift (hσ : IsSimplexLift p ρ s σ) (hτ : IsSimplexLift p ρ s τ) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) (e : σ y = τ y) :
    EqOn σ τ (convexHull ℝ (s : Set E)) := by
  have := Subtype.preconnectedSpace (convex_convexHull ℝ (s : Set E)).isPreconnected
  have hFG := h.isCoveringMap.eq_of_comp_eq
    (g₁ := fun w : convexHull ℝ (s : Set E) ↦ σ w) (g₂ := fun w ↦ τ w)
    (continuousOn_iff_continuous_domRestrict.1 hσ.1)
      (continuousOn_iff_continuous_domRestrict.1 hτ.1)
    (funext fun w ↦ (hσ.2 w w.2).trans (hτ.2 w w.2).symm) ⟨y, hy⟩ e
  exact fun w hw ↦ congrFun hFG ⟨w, hw⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] h in
/-- A lift of a simplex restricts to its faces. -/
theorem _root_.Canon.SphereTheorem.IsSimplexLift.mono (hσ : IsSimplexLift p ρ s σ) (hts : t ⊆ s) :
    IsSimplexLift p ρ t σ :=
  ⟨hσ.1.mono (convexHull_mono (Finset.coe_subset.2 hts)),
    fun y hy ↦ hσ.2 y (convexHull_mono (Finset.coe_subset.2 hts) hy)⟩

/-- Over a vertex of the base lies the vertex of a lifted simplex. -/
theorem coord_lift (hs : s ∈ K₂.faces) (hσ : IsSimplexLift p ρ s σ) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) : coord (p (σ y)) = y := by
  rw [hσ.2 y hy, h.coord_apply y (SimplicialComplex.convexHull_subset_space hs hy)]

/-- A lifted simplex projects back to the simplex. -/
theorem image_coord (hs : s ∈ K₂.faces) (hσ : IsSimplexLift p ρ s σ) :
    (s.image σ).image (coord ∘ p) = s := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun y hy ↦ h.coord_lift hs hσ (subset_convexHull ℝ _ hy)).trans
    Finset.image_id

/-- The projection of a lifted face is a face. -/
theorem image_coord_mem {a : Finset X} (ha : a ∈ liftedFaces p K ρ) :
    a.image (coord ∘ p) ∈ K.faces := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  rwa [h.image_coord (h.subset hs) hσ]

/-- The projection is injective on a lifted face. -/
theorem injOn_coord {a : Finset X} (ha : a ∈ liftedFaces p K ρ) :
    InjOn (coord ∘ p) (a : Set X) := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  rw [Finset.coe_image]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
  rw [Function.comp_apply, Function.comp_apply, h.coord_lift (h.subset hs) hσ
    (subset_convexHull ℝ _ hy), h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hz)] at e
  rw [e]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] h in
/-- A non-empty part of a lifted face is one. -/
theorem down_closed {a b : Finset X} (ha : a ∈ liftedFaces p K ρ) (hba : b ⊆ a)
    (hb : b.Nonempty) : b ∈ liftedFaces p K ρ := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hba
  exact ⟨s', K.down_closed hs hs' hb.of_image, σ, hσ.mono hs', rfl⟩

/-- Over each larger face of the base a lifted face has exactly one larger lifted face. -/
theorem exists_unique_above {a : Finset X} (ha : a ∈ liftedFaces p K ρ) (ht : t ∈ K.faces)
    (hat : a.image (coord ∘ p) ⊆ t) :
    ∃! b, b ∈ liftedFaces p K ρ ∧ a ⊆ b ∧ b.image (coord ∘ p) = t := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  rw [h.image_coord (h.subset hs) hσ] at hat
  obtain ⟨y, hy⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  have hyt : y ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ (hat hy)
  obtain ⟨τ, hτ, hτy⟩ := h.exists_lift (h.subset ht) hyt (hσ.2 y (subset_convexHull ℝ _ hy))
  refine ⟨t.image τ, ⟨⟨t, ht, τ, hτ, rfl⟩, ?_, h.image_coord (h.subset ht) hτ⟩, ?_⟩
  · rw [Finset.image_congr fun w hw ↦ h.eqOn_lift hσ (hτ.mono hat) (subset_convexHull ℝ _ hy)
      hτy.symm (subset_convexHull ℝ _ hw)]
    exact Finset.image_subset_image hat
  · rintro _ ⟨⟨t', ht', τ', hτ', rfl⟩, hsub, himg⟩
    rw [h.image_coord (h.subset ht') hτ'] at himg
    subst himg
    obtain ⟨w, hw, hwy⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem σ hy))
    have hwy' : w = y := by
      rw [← h.coord_lift (h.subset ht') hτ' (subset_convexHull ℝ _ hw), hwy,
        h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hy)]
    subst hwy'
    exact Finset.image_congr fun z hz ↦ h.eqOn_lift hτ' hτ (subset_convexHull ℝ _ hw)
      (hwy.trans hτy.symm) (subset_convexHull ℝ _ hz)

/-- Every point over the polyhedron lies on a lifted simplex. -/
theorem exists_lift_through {z : X} (hz : p z ∈ ρ '' K.space) :
    ∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧ ∃ y ∈ openFace s, σ y = z := by
  obtain ⟨y, hy, hyz⟩ := hz
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy
  obtain ⟨σ, hσ, hσy⟩ := h.exists_lift (h.subset hs) (openFace_subset_convexHull s hys) hyz.symm
  exact ⟨s, hs, σ, hσ, y, hys, hσy⟩

end IsCoveredPolyhedron

end Canon.SphereTheorem
