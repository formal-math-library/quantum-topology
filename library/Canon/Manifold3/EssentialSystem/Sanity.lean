/-
Tests for essential systems of surfaces.
-/
import Canon.Manifold3.EssentialSurface
import Canon.Manifold3.EssentialSystem
import Canon.Manifold3.EssentialTorus
import Canon.Manifold3.Models.TorusBundles
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.InessentialDisc
import Canon.Lemmas.Manifold3.InnerTorus
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.Moebius
import Canon.Lemmas.Manifold3.ParallelLevels
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Manifold3.IsEssentialSystem`

* general facts: the empty set is not an essential system, the reading for a connected surface,
  the boundary meant for a manifold with boundary in Mathlib's sense, the fact that an essential
  system satisfies the loop condition as a whole, the relation with essential tori and with
  essential surfaces in the sense that asks for boundary-incompressibility, and invariance under
  homeomorphisms of the ambient space;
* discs: in a compact irreducible 3-manifold with incompressible boundary no component of an
  essential system is a disc;
* the slices `X × {u}` of `X × S¹` for a surface `X` without boundary: such a slice is an
  essential system exactly when no component of `X` is a 2-sphere or a projective plane, if
  the null-homotopic simple closed curves of `X` bound discs.  This gives the torus in the
  3-torus and a system of two tori as examples, the latter also incompressible as a whole, and
  the sphere of `S² × S¹` and a torus together with a sphere as non-examples;
* surfaces with boundary: the meridian disc of the solid torus and an annulus in the thickened
  torus are essential systems;
* non-examples of the other kinds: tori parallel to the boundary in the solid torus and in the
  thickened torus (the latter is essential in the sense with boundary-incompressibility), three
  parallel tori in the thickened torus, whose union is not parallel into the boundary although
  the middle one is, two one-sided surfaces: the Möbius band, and the torus swept out by a
  circle of fixed points in the torus bundle of a reflection, which has every other property of
  an essential system, and a compressible torus: the standard torus of the open solid torus,
  which fails through incompressibility alone.
-/

namespace Manifold3

open Set Topology
open scoped Manifold

section General

variable {M : Type*} [TopologicalSpace M]

/-- The empty set is not an essential system: an essential surface is not empty, so that the
existence of an essential surface in a manifold is a condition on the manifold. -/
theorem not_isEssentialSystem_empty : ¬ IsEssentialSystem (∅ : Set M) := fun h =>
  Set.not_nonempty_empty h.2.1

/-- For a connected surface the definition reads as usual: a properly embedded two-sided
surface that is incompressible, is not a 2-sphere and is not parallel into the boundary. -/
theorem isEssentialSystem_iff_of_isConnected {S : Set M} (hS : IsConnected S) :
    IsEssentialSystem S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
        IsIncompressible S ∧
        ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ IsBoundaryParallel S := by
  constructor
  · rintro ⟨h1, -, h2, h3⟩
    obtain ⟨s, hs⟩ := hS.nonempty
    have h := h3 s hs
    rw [hS.isPreconnected.connectedComponentIn hs] at h
    exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, hS.nonempty, h2, fun s hs => ?_⟩
    rw [hS.isPreconnected.connectedComponentIn hs]
    exact h3

/-- **Manifolds with boundary in Mathlib's sense.**  For a space charted over the closed
half-space of `ℝ³`, the boundary meant in the definition is the boundary `(𝓡∂ 3).boundary M` of
the manifold: an essential system is a nonempty properly embedded surface with a bicollar
neighbourhood compatible with `(𝓡∂ 3).boundary M`, no component of which is compressible, a
2-sphere, or parallel into `(𝓡∂ 3).boundary M`. -/
theorem isEssentialSystem_iff_modelBoundary [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} :
    IsEssentialSystem S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
        IsTwoSidedRel ((𝓡∂ 3).boundary M) S ∧
        ∀ s ∈ S, IsIncompressible (connectedComponentIn S s) ∧
          ¬ Nonempty
            (connectedComponentIn S s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
          ¬ IsBoundaryParallelRel ((𝓡∂ 3).boundary M) (connectedComponentIn S s) := by
  unfold IsEssentialSystem
  simp only [isBoundaryParallel_iff_of_boundary_eq
    (TopManifold.boundary_eq_modelBoundary (n := 3) (X := M)),
    isTwoSided_iff_of_boundary_eq (TopManifold.boundary_eq_modelBoundary (n := 3) (X := M))]

/-- The ambient space of an essential system is a 3-manifold: the system is not empty, and its
components are incompressible. -/
theorem IsEssentialSystem.isTopologicalManifold {S : Set M} (h : IsEssentialSystem S) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨s₀, hs₀⟩ := h.2.1
  exact (h.2.2.2 s₀ hs₀).1.isSurfaceIn.1

/-- An essential system satisfies the loop condition as a whole.  A compressing disc for the
surface has its boundary circle in one component and is a compressing disc for that component,
which is incompressible; so the circle bounds a disc in that component. -/
theorem IsEssentialSystem.isLoopIncompressible {S : Set M} (h : IsEssentialSystem S) :
    IsLoopIncompressible S := by
  intro d hd hS
  let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz₀ : z₀ ∈ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    change ‖(1 : ℂ)‖ = 1
    simp
  have hs₀ : d z₀ ∈ S := by
    have : z₀ ∈ d ⁻¹' S := by
      rw [hS]
      exact hz₀
    exact this
  have himage : d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ⊆
      connectedComponentIn S (d z₀) := by
    refine (isPreconnected_unitCircle_closedBall.image d
      hd.continuous.continuousOn).subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ d ⁻¹' S := by
      rw [hS]
      exact hz
    exact this
  have hpre : d ⁻¹' connectedComponentIn S (d z₀) =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    apply Subset.antisymm
    · intro z hz
      have : z ∈ d ⁻¹' S := connectedComponentIn_subset S (d z₀) hz
      rwa [hS] at this
    · intro z hz
      exact himage ⟨z, hz, rfl⟩
  have hdisc := ((h.2.2.2 (d z₀) hs₀).1.isLoopIncompressible d hd hpre).image
    (IsEmbedding.inclusion (connectedComponentIn_subset S (d z₀)))
  have hset : inclusion (connectedComponentIn_subset S (d z₀)) ''
      (Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1})) =
        Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.1, himage hx⟩, hx, rfl⟩
  rwa [hset] at hdisc

/-- **Discs.**  In a compact irreducible 3-manifold with incompressible boundary no component of an
essential system is a disc: there every properly embedded two-sided disc can be moved into the
boundary.  So the discs that are allowed occur only where the boundary is compressible, like the
meridian disc of the solid torus. -/
theorem IsEssentialSystem.not_nonempty_homeomorph_closedBall [CompactSpace M]
    (hirr : IsIrreducible M) (hb : IsLoopIncompressible (TopManifold.boundary 3 M)) {S : Set M}
    (h : IsEssentialSystem S) {s : M} (hs : s ∈ S) :
    ¬ Nonempty (connectedComponentIn S s ≃ₜ Metric.closedBall (0 : ℂ) 1) := fun ⟨e⟩ =>
  not_isIncompressible_of_disc_of_isIsotopicIntoBoundary ⟨e⟩
    (InessentialDisc.isIsotopicIntoBoundary_of_isTwoSided h.isTopologicalManifold hirr hb
      (h.2.2.1.connectedComponentIn h.1 s) e) (h.2.2.2 s hs).1

/-- **Essential tori.**  In a Hausdorff space the essential tori, in the sense of
`Manifold3.IsEssentialTorus`, are exactly the essential systems that are tori with a product
neighbourhood and are not parallel to an end: an incompressible torus that is not boundary
parallel is an essential system, and conversely.  The last condition, that no closed product
`T² × [0, ∞)` starts at the torus, is empty in the compact manifolds of the source. -/
theorem isEssentialTorus_iff_isEssentialSystem [T2Space M] {T : Set M} :
    IsEssentialTorus T ↔
      (∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
        IsEssentialSystem T ∧
        ¬ ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  have key : TopManifold.IsTopologicalManifold 3 M →
      ∀ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c → c '' {p | p.2 = 0} = T →
      (IsEssentialSystem T ↔ IsLoopIncompressible T ∧ ¬ IsBoundaryParallel T) := by
    rintro hM c hc rfl
    obtain ⟨h1, h2, hconn, he⟩ := collaredTorus hc
    rw [isEssentialSystem_iff_of_isConnected hconn]
    constructor
    · rintro ⟨-, -, h3, -, h4⟩
      exact ⟨h3.isLoopIncompressible, h4⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨e⟩ := he
      exact ⟨h1, h2, h3.isIncompressible_of_torus hM ⟨e⟩,
        not_nonempty_torus_homeomorph_sphere e, h4⟩
  constructor
  · rintro ⟨⟨c, hc, hT⟩, -, hi, hp, hend⟩
    exact ⟨⟨c, hc, hT⟩, (key hi.isSurfaceIn.1 c hc hT).2 ⟨hi.isLoopIncompressible, hp⟩, hend⟩
  · rintro ⟨⟨c, hc, hT⟩, h, hend⟩
    obtain ⟨s, hs⟩ := h.2.1
    have hM : TopManifold.IsTopologicalManifold 3 M := (h.2.2.2 s hs).1.isSurfaceIn.1
    obtain ⟨hl, hp⟩ := (key hM c hc hT).1 h
    have he := (collaredTorus hc).2.2.2
    rw [hT] at he
    exact ⟨⟨c, hc, hT⟩, TorusBoundary.disjoint_boundary_of_collar ⟨c, hc, hT⟩,
      hl.isIncompressible_of_torus hM he, hp, hend⟩

/-- **Essential surfaces in the sense with boundary-incompressibility.**  An essential system
that is boundary-incompressible is an essential surface in the sense of
`Manifold3.IsEssentialSurface`, which asks a nonempty two-sided surface to satisfy the loop
condition of incompressibility and to be boundary-incompressible: the system satisfies the loop
condition as a whole, since its components do. -/
theorem IsEssentialSystem.isEssentialSurface {S : Set M} (h : IsEssentialSystem S)
    (hb : IsBoundaryIncompressible S) : IsEssentialSurface S :=
  ⟨h.1, h.2.1, fun _ => ⟨h.isLoopIncompressible, hb⟩,
    fun h2 => (h2 h.2.2.1).elim, h.isTopologicalManifold⟩

/-- For a connected two-sided surface in a 3-manifold the two notions of an essential surface
compare as follows: the surface is an essential surface in the sense of
`Manifold3.IsEssentialSurface` that is not a 2-sphere, not a projective plane, not a disc that
is isotopic into the boundary and not parallel into the boundary exactly when it is an essential
system that is boundary-incompressible.  The two notions share the loop condition; the essential
surface adds boundary-incompressibility, and the essential system adds the exclusions. -/
theorem isEssentialSurface_and_not_isBoundaryParallel_iff
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (hS : IsConnected S)
    (h2 : IsTwoSided S) :
    (IsEssentialSurface S ∧
        ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
          IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
        ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsIsotopicIntoBoundary S) ∧
        ¬ IsBoundaryParallel S) ↔
      IsEssentialSystem S ∧ IsBoundaryIncompressible S := by
  rw [isEssentialSystem_iff_of_isConnected hS]
  constructor
  · rintro ⟨⟨h1, -, h3, -⟩, hsph, hproj, hdisc, hpar⟩
    exact ⟨⟨h1, h2, (isIncompressible_iff_of_isConnected hS).2
      ⟨IsSurfaceIn.of_isProperSubmanifold hM h1, hsph,
      hproj, hdisc, (h3 h2).1⟩, hsph, hpar⟩, (h3 h2).2⟩
  · rintro ⟨⟨h1, -, hi, hsph, hpar⟩, hb⟩
    exact ⟨⟨h1, hS.nonempty, fun _ => ⟨hi.isLoopIncompressible, hb⟩, fun h => (h h2).elim, hM⟩,
      hsph, ((isIncompressible_iff_of_isConnected hS).1 hi).2.2.1,
      ((isIncompressible_iff_of_isConnected hS).1 hi).2.2.2.1, hpar⟩

/-- Being an essential system is a property of the pair `(M, S)` up to homeomorphism: the image
of an essential system under a homeomorphism of the ambient space is an essential system. -/
theorem IsEssentialSystem.image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M}
    (h : IsEssentialSystem S) : IsEssentialSystem (e '' S) := by
  refine ⟨(TopManifold.isProperSubmanifold_image_homeomorph e).2 h.1, h.2.1.image e,
    h.2.2.1.image_homeomorph e, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [← e.image_connectedComponentIn hs]
  obtain ⟨h1, h2, h3⟩ := h.2.2.2 s hs
  refine ⟨h1.image e, ?_, ?_⟩
  · rintro ⟨f⟩
    exact h2 ⟨(e.image _).trans f⟩
  · exact fun hp => h3 ((isBoundaryParallel_image_iff e).1 hp)

/-- Homeomorphisms of the ambient space preserve and reflect essential systems. -/
theorem isEssentialSystem_image_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M} :
    IsEssentialSystem (e '' S) ↔ IsEssentialSystem S := by
  refine ⟨fun h => ?_, IsEssentialSystem.image e⟩
  have h' := h.image e.symm
  rwa [Transport.symm_image_image] at h'

end General

section Slices

variable {X : Type*} [TopologicalSpace X]

/-- **Slices of a product with the circle.**  Let `X` be a nonempty surface without boundary on
which null-homotopic simple closed curves bound discs: `X` is a second countable Hausdorff space
in which every point has a chart into the plane, and `hC` is the property of the curves, which
the sphere, the torus and their disjoint sums have.
Then the 3-manifold `X × S¹` has empty boundary, and its slice `X × {u}` is an essential system
exactly when no component of `X` is a 2-sphere or a projective plane, that is, a quotient of the
2-sphere whose fibres are the pairs of antipodal points. -/
theorem isEssentialSystem_univ_prod_singleton_iff [Nonempty X] [T2Space X]
    [SecondCountableTopology X]
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (hC : ∀ C : Set X, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (u : Circle) :
    IsEssentialSystem ((univ : Set X) ×ˢ ({u} : Set Circle)) ↔
      ∀ x : X,
        ¬ Nonempty
          (↥(connectedComponent x) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ↥(connectedComponent x),
          IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  constructor
  · rintro ⟨-, -, -, h⟩ x
    have hx := h (x, u) ⟨mem_univ _, rfl⟩
    rw [Slice.connectedComponentIn_univ_prod_singleton] at hx
    refine ⟨fun ⟨e⟩ =>
      hx.2.1 ⟨(Slice.prodSingletonHomeomorph X u (connectedComponent x)).trans e⟩, ?_⟩
    rintro ⟨q, hq, hfib⟩
    refine not_isIncompressible_of_antipodal_quotient
      ⟨(Slice.prodSingletonHomeomorph X u (connectedComponent x)).symm ∘ q,
        (Slice.prodSingletonHomeomorph X u (connectedComponent x)).symm.isQuotientMap.comp hq,
        fun v w => ?_⟩ hx.1
    rw [← hfib v w]
    exact (Slice.prodSingletonHomeomorph X u (connectedComponent x)).symm.injective.eq_iff
  · intro h
    have hX₂ : TopManifold.IsTopologicalManifold 2 X :=
      ⟨inferInstance, inferInstance, fun x => Or.inl (hX x)⟩
    have hM : TopManifold.IsTopologicalManifold 3 (X × Circle) :=
      hX₂.prod (k := 2) (m := 1) TopManifold.exists_chart_circle
    refine ⟨isProperSubmanifold_slice hX u, ⟨(Classical.arbitrary X, u), mem_univ _, rfl⟩,
      Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty
        (boundary_prod_circle_eq_empty hX) u, ?_⟩
    rintro ⟨x, w⟩ ⟨-, hw⟩
    obtain rfl : w = u := hw
    have hsub := (isProperSubmanifold_slice hX w).connectedComponentIn (x, w)
    rw [Slice.connectedComponentIn_univ_prod_singleton] at hsub ⊢
    have hpar : ¬ IsBoundaryParallel (connectedComponent x ×ˢ ({w} : Set Circle)) := by
      rw [isBoundaryParallel_iff_of_boundary_eq (boundary_prod_circle_eq_empty hX)]
      exact Slice.not_isBoundaryParallelRel_empty ⟨(x, w), mem_connectedComponent, rfl⟩
    have hsph : ¬ Nonempty (↥(connectedComponent x ×ˢ ({w} : Set Circle)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun ⟨e⟩ =>
      (h x).1 ⟨(Slice.prodSingletonHomeomorph X w (connectedComponent x)).symm.trans e⟩
    refine ⟨(isIncompressible_iff_of_isConnected
        (isConnected_connectedComponent.prod isConnected_singleton)).2
      ⟨IsSurfaceIn.of_isProperSubmanifold hM hsub, hsph, ?_,
      fun hd => (hd.2.nonempty_boundary ⟨(x, w), mem_connectedComponent, rfl⟩).ne_empty
        (boundary_prod_circle_eq_empty hX),
      Slice.isLoopIncompressible_connectedComponent_prod_singleton X w x fun _ h =>
        h.boundsDisk_connectedComponent hC x⟩, hsph, hpar⟩
    rintro ⟨q, hq, hfib⟩
    refine (h x).2 ⟨Slice.prodSingletonHomeomorph X w (connectedComponent x) ∘ q,
      (Slice.prodSingletonHomeomorph X w (connectedComponent x)).isQuotientMap.comp hq,
      fun v w' => ?_⟩
    rw [← hfib v w']
    exact (Slice.prodSingletonHomeomorph X w (connectedComponent x)).injective.eq_iff

/-- The torus `(S¹ × S¹) × {u}` in the 3-torus `(S¹ × S¹) × S¹`. -/
def torusSlice (u : Circle) : Set ((Circle × Circle) × Circle) :=
  (univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle)

/-- **Example.**  The torus `(S¹ × S¹) × {u}` is an essential system, indeed a connected essential
surface, in the 3-torus. -/
theorem isEssentialSystem_torusSlice (u : Circle) : IsEssentialSystem (torusSlice u) := by
  change IsEssentialSystem ((univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle))
  rw [isEssentialSystem_univ_prod_singleton_iff exists_chart_torus_plane
    fun _ h => h.boundsDisk_torus]
  intro x
  have e : ↥(connectedComponent x) ≃ₜ Circle × Circle := by
    rw [PreconnectedSpace.connectedComponent_eq_univ x]
    exact Homeomorph.Set.univ _
  exact ⟨not_nonempty_torus_homeomorph_sphere e,
    not_exists_antipodal_quotient_of_homeomorph_prod_circle e⟩

/-- Two tori: one torus `(S¹ × S¹) × {u}` in each of two disjoint copies of the 3-torus. -/
def twoToriSlice (u : Circle) : Set (((Circle × Circle) ⊕ (Circle × Circle)) × Circle) :=
  (univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({u} : Set Circle)

/-- **Example of a disconnected system.**  Two tori, one in each of two disjoint copies of the
3-torus, form an essential system. -/
theorem isEssentialSystem_twoToriSlice (u : Circle) : IsEssentialSystem (twoToriSlice u) := by
  change IsEssentialSystem
    ((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({u} : Set Circle))
  rw [isEssentialSystem_univ_prod_singleton_iff
    (exists_chart_sum exists_chart_torus_plane exists_chart_torus_plane)
    fun _ h => h.boundsDisk_sum (fun _ h => h.boundsDisk_torus) fun _ h => h.boundsDisk_torus]
  rintro (x | x)
  · have e : ↥(connectedComponent (Sum.inl x : (Circle × Circle) ⊕ (Circle × Circle))) ≃ₜ
        Circle × Circle := by
      rw [connectedComponent_inl]
      exact rangeInlHomeomorph
    exact ⟨not_nonempty_torus_homeomorph_sphere e,
      not_exists_antipodal_quotient_of_homeomorph_prod_circle e⟩
  · have e : ↥(connectedComponent (Sum.inr x : (Circle × Circle) ⊕ (Circle × Circle))) ≃ₜ
        Circle × Circle := by
      rw [connectedComponent_inr]
      exact rangeInrHomeomorph
    exact ⟨not_nonempty_torus_homeomorph_sphere e,
      not_exists_antipodal_quotient_of_homeomorph_prod_circle e⟩

/-- The system of two tori is also incompressible as a whole: the loop condition holds for the
union, and both components are tori. -/
theorem isIncompressible_twoToriSlice (u : Circle) : IsIncompressible (twoToriSlice u) :=
  Slice.isIncompressible_torus_sum_torus u

/-- The sphere `S² × {u}` in `S² × S¹`. -/
def sphereSlice (u : Circle) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({u} : Set Circle)

/-- **Non-example.**  The sphere `S² × {u}` of `S² × S¹` is not an essential system, although it
bounds no ball: every 2-sphere is excluded. -/
theorem not_isEssentialSystem_sphereSlice (u : Circle) : ¬ IsEssentialSystem (sphereSlice u) := by
  change ¬ IsEssentialSystem
    ((univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({u} : Set Circle))
  have := connectedSpace_sphere_two
  rw [isEssentialSystem_univ_prod_singleton_iff exists_chart_sphere_plane
    fun _ h => h.isSimpleClosedCurve.boundsDisk_sphere]
  intro h
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  refine (h x).1 ⟨?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ x]
  exact Homeomorph.Set.univ _

/-- A torus and a sphere: the torus `(S¹ × S¹) × {u}` of the 3-torus together with the sphere
`S² × {u}` of `S² × S¹`, in the disjoint union of these two 3-manifolds. -/
def torusSumSphereSlice (u : Circle) :
    Set (((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle) :=
  (univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
    ({u} : Set Circle)

/-- **Non-example with an essential component.**  A torus together with a 2-sphere is not an
essential system: the conditions are imposed on every component, and one component is a
sphere. -/
theorem not_isEssentialSystem_torusSumSphereSlice (u : Circle) :
    ¬ IsEssentialSystem (torusSumSphereSlice u) := by
  change ¬ IsEssentialSystem
    ((univ : Set ((Circle × Circle) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
      ({u} : Set Circle))
  rw [isEssentialSystem_univ_prod_singleton_iff
    (exists_chart_sum exists_chart_torus_plane exists_chart_sphere_plane)
    fun _ h => h.boundsDisk_sum (fun _ h => h.boundsDisk_torus)
      fun _ h => h.isSimpleClosedCurve.boundsDisk_sphere]
  intro h
  have := connectedSpace_sphere_two
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  refine (h (Sum.inr x)).1 ⟨?_⟩
  rw [connectedComponent_inr]
  exact rangeInrHomeomorph

end Slices

section SolidTorus

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹`. -/
def meridianDisc : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1}

/-- **Example with boundary.**  The meridian disc `D² × {1}` of the solid torus `D² × S¹` is an
essential system: it is a properly embedded two-sided disc, and it is not parallel into the
boundary torus, in which its boundary circle, the meridian, bounds no disc.  The solid torus is
the exterior of the unknot in the 3-sphere, and this disc is the spanning disc of the unknot. -/
theorem isEssentialSystem_meridianDisc : IsEssentialSystem meridianDisc := by
  have hconn : IsConnected meridianDisc := by
    have := SolidTorus.contractibleSpace_spanningDisc
    exact isConnected_iff_connectedSpace.2
      (inferInstanceAs (ConnectedSpace SolidTorus.spanningDisc))
  have hpar : ¬ IsBoundaryParallel meridianDisc := by
    rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus]
    exact SolidTorus.not_isBoundaryParallelRel_spanningDisc
  exact (isEssentialSystem_iff_of_isConnected hconn).2
    ⟨isProperSubmanifold_meridianDisc 1,
      SolidTorus.isTwoSidedRel_spanningDisc.isTwoSided TopManifold.boundary_solidTorus,
      SolidTorus.isLoopIncompressible_spanningDisc.isIncompressible_of_disc
        (IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_solidTorus
          (isProperSubmanifold_meridianDisc 1))
        ⟨SolidTorus.spanningDiscHomeomorph⟩ SolidTorus.not_isIsotopicIntoBoundary_spanningDisc,
      not_nonempty_closedBall_homeomorph_sphere SolidTorus.spanningDiscHomeomorph, hpar⟩

/-- The torus of radius `1 / 2` around the core of the solid torus `D² × S¹`. -/
def halfTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- **Non-example.**  In the solid torus `D² × S¹` the torus of radius `1 / 2` is not an essential
system: it is parallel to the boundary torus. -/
theorem not_isEssentialSystem_halfTorus : ¬ IsEssentialSystem halfTorus := by
  intro h
  have hconn : IsConnected halfTorus := by
    have : ConnectedSpace InnerTorus.innerTorus :=
      InnerTorus.homeomorphTorus.symm.surjective.connectedSpace
        InnerTorus.homeomorphTorus.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  refine ((isEssentialSystem_iff_of_isConnected hconn).1 h).2.2.2.2 ?_
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus]
  exact SolidTorus.isBoundaryParallelRel_torus_half

end SolidTorus

section Annulus

/-- The annulus `(S¹ × [0, 1]) × {u}` in the thickened torus `(S¹ × [0, 1]) × S¹`. -/
def annulusSlice (u : Circle) : Set ((Circle × unitInterval) × Circle) :=
  (univ : Set (Circle × unitInterval)) ×ˢ ({u} : Set Circle)

/-- **Example with boundary.**  In the thickened torus `(S¹ × [0, 1]) × S¹` the annulus
`(S¹ × [0, 1]) × {u}` is an essential system: it is incompressible, and it is not parallel into
the boundary, because its two boundary circles lie on different boundary tori.  The thickened
torus is the exterior of the Hopf link in the 3-sphere, and this annulus joins the two boundary
tori of the exterior. -/
theorem isEssentialSystem_annulusSlice (u : Circle) : IsEssentialSystem (annulusSlice u) := by
  have hconn : IsConnected (annulusSlice u) :=
    (isConnected_univ (α := Circle × unitInterval)).prod isConnected_singleton
  have hcomp : annulusSlice u =
      (connectedComponent ((1 : Circle), (0 : unitInterval))) ×ˢ ({u} : Set Circle) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    rfl
  have hM : TopManifold.IsTopologicalManifold 3 ((Circle × unitInterval) × Circle) :=
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval).prod (k := 2) (m := 1)
      TopManifold.exists_chart_circle
  have hsub : TopManifold.IsProperSubmanifold 3 2 (annulusSlice u) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      exists_chart_annulus_halfPlane (TopManifold.exists_chart_circle u)
  refine (isEssentialSystem_iff_of_isConnected hconn).2
    ⟨hsub,
      Slice.isTwoSided_univ_prod_singleton
        (B₀ := {x : Circle × unitInterval | x.2 = 0 ∨ x.2 = 1}) boundary_annulus_prod_circle u,
      ?_, ?_, ?_⟩
  · exact (Slice.isLoopContractible_univ_prod_singleton (Circle × unitInterval)
      u).isIncompressible_of_annulus (IsSurfaceIn.of_isProperSubmanifold hM hsub)
      ((Slice.prodSingletonHomeomorph (Circle × unitInterval) u univ).trans
        ((Homeomorph.Set.univ _).trans (Homeomorph.prodComm Circle unitInterval)))
  · refine not_nonempty_annulus_homeomorph_sphere ?_
    rw [hcomp, PreconnectedSpace.connectedComponent_eq_univ]
    exact (Slice.prodSingletonHomeomorph (Circle × unitInterval) u univ).trans
      (Homeomorph.Set.univ _)
  · intro h
    rw [isBoundaryParallel_iff_of_boundary_eq boundary_annulus_prod_circle] at h
    have hS : JoinedIn (annulusSlice u) (((1 : Circle), (0 : unitInterval)), u) ((1, 1), u) :=
      ⟨{ toFun := fun t => ((1, t), u)
         continuous_toFun := by fun_prop
         source' := rfl
         target' := rfl }, fun t => ⟨mem_univ _, rfl⟩⟩
    obtain ⟨γ, hγ⟩ := h.joinedIn hS (Or.inl rfl) (Or.inr rfl)
    have hc : Continuous fun t : unitInterval => ((γ t).1.2 : ℝ) := by fun_prop
    have hmem : (1 / 2 : ℝ) ∈
        Icc (((γ 0).1.2 : unitInterval) : ℝ) (((γ 1).1.2 : unitInterval) : ℝ) := by
      rw [γ.source, γ.target]
      constructor <;> norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc hmem
    have ht' : ((γ t).1.2 : ℝ) = 1 / 2 := ht
    rcases hγ t with h2 | h2
    · have h3 : ((γ t).1.2 : ℝ) = 0 := by rw [h2]; rfl
      linarith
    · have h3 : ((γ t).1.2 : ℝ) = 1 := by rw [h2]; rfl
      linarith

end Annulus

section NonExamples

/-- The middle level `T² × {1 / 2}` of the thickened torus `T² × [0, 1]`. -/
def middleTorus : Set ((Circle × Circle) × unitInterval) :=
  {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2}

/-- The middle level of the thickened torus is connected. -/
theorem isConnected_middleTorus : IsConnected middleTorus := by
  have hrange : middleTorus =
      range fun x : Circle × Circle =>
        (x, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) := by
    ext ⟨x, t⟩
    constructor
    · intro ht
      exact ⟨x, Prod.ext rfl (Subtype.ext (Eq.symm ht))⟩
    · rintro ⟨y, hy⟩
      have := congrArg (fun p : (Circle × Circle) × unitInterval => (p.2 : ℝ)) hy
      exact this.symm
  rw [hrange]
  exact isConnected_range (by fun_prop)

/-- The middle level of the thickened torus is parallel to the end `T² × {1}`, a component of
the boundary. -/
theorem isBoundaryParallel_middleTorus : IsBoundaryParallel middleTorus := by
  rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_torus_prod_unitInterval]
  refine isBoundaryParallelRel_slice _ (1 / 2) (by norm_num) (by norm_num) (fun _ => Or.inr rfl) ?_
  rintro x t - (h | h)
  · have h2 := congrArg Subtype.val h
    norm_num at h2
  · have h2 := congrArg Subtype.val h
    norm_num at h2

/-- **Non-example.**  The middle level of the thickened torus `T² × [0, 1]` is not an essential
system: it is parallel to the end `T² × {1}`, a component of the boundary. -/
theorem not_isEssentialSystem_middleTorus : ¬ IsEssentialSystem middleTorus := fun h =>
  ((isEssentialSystem_iff_of_isConnected isConnected_middleTorus).1 h).2.2.2.2
    isBoundaryParallel_middleTorus

/-- The same torus satisfies the loop condition, as a retract of the thickened torus, and is
boundary-incompressible, since it misses the boundary: it is an essential surface in the sense
of `Manifold3.IsEssentialSurface`.  The two notions differ on surfaces parallel to the
boundary. -/
theorem isEssentialSurface_middleTorus : IsEssentialSurface middleTorus := by
  obtain ⟨c, hc, hT⟩ := LevelTorus.exists_collar_level_half (F := Circle × Circle)
  have hT' : c '' {p | p.2 = 0} = middleTorus := hT
  obtain ⟨h1, h2, hconn, -⟩ := collaredTorus hc
  rw [hT'] at h1 h2 hconn
  exact ⟨h1, hconn.nonempty,
    fun _ => ⟨LevelTorus.isLoopIncompressible_level_half,
      isBoundaryIncompressible_of_disjoint
        (TorusBoundary.disjoint_boundary_of_collar ⟨c, hc, hT'⟩)⟩,
    fun h => (h h2).elim,
    TopManifold.isTopologicalManifold_torus.prod_one TopManifold.isTopologicalManifold_unitInterval⟩

/-- Three parallel tori: the levels `T² × {1 / 4}`, `T² × {1 / 2}` and `T² × {3 / 4}` of the
thickened torus `T² × [0, 1]`. -/
def threeTori : Set ((Circle × Circle) × unitInterval) :=
  {p : (Circle × Circle) × unitInterval |
    (p.2 : ℝ) = 1 / 4 ∨ (p.2 : ℝ) = 1 / 2 ∨ (p.2 : ℝ) = 3 / 4}

/-- The middle level is a component of the three parallel tori: the height is continuous, and
it takes only three values on them. -/
theorem connectedComponentIn_threeTori {s : (Circle × Circle) × unitInterval}
    (hs : s ∈ middleTorus) : connectedComponentIn threeTori s = middleTorus := by
  have hsub : middleTorus ⊆ threeTori := fun p hp => Or.inr (Or.inl hp)
  apply Subset.antisymm
  · intro p hp
    have hp' : p ∈ threeTori := connectedComponentIn_subset _ _ hp
    have himg : IsPreconnected ((fun q : (Circle × Circle) × unitInterval => (q.2 : ℝ)) ''
        connectedComponentIn threeTori s) :=
      isPreconnected_connectedComponentIn.image _ (by fun_prop : Continuous
        fun q : (Circle × Circle) × unitInterval => (q.2 : ℝ)).continuousOn
    have h1 : (1 / 2 : ℝ) ∈ (fun q : (Circle × Circle) × unitInterval => (q.2 : ℝ)) ''
        connectedComponentIn threeTori s :=
      ⟨s, mem_connectedComponentIn (hsub hs), hs⟩
    have h2 : (p.2 : ℝ) ∈ (fun q : (Circle × Circle) × unitInterval => (q.2 : ℝ)) ''
        connectedComponentIn threeTori s := ⟨p, hp, rfl⟩
    rcases hp' with h | h | h
    · obtain ⟨q, hq, hq'⟩ := himg.Icc_subset h2 h1
        (show (3 / 8 : ℝ) ∈ Icc ((p.2 : ℝ)) (1 / 2) by rw [h]; constructor <;> norm_num)
      have hq2 : (q.2 : ℝ) = 3 / 8 := hq'
      rcases connectedComponentIn_subset _ _ hq with h3 | h3 | h3 <;> rw [hq2] at h3 <;>
        norm_num at h3
    · exact h
    · obtain ⟨q, hq, hq'⟩ := himg.Icc_subset h1 h2
        (show (5 / 8 : ℝ) ∈ Icc (1 / 2) ((p.2 : ℝ)) by rw [h]; constructor <;> norm_num)
      have hq2 : (q.2 : ℝ) = 5 / 8 := hq'
      rcases connectedComponentIn_subset _ _ hq with h3 | h3 | h3 <;> rw [hq2] at h3 <;>
        norm_num at h3
  · exact isConnected_middleTorus.isPreconnected.subset_connectedComponentIn hs hsub

/-- **Non-example: the conditions are asked of each component.**  Three parallel tori in the
thickened torus `T² × [0, 1]` are not an essential system, because the middle one is parallel to
the boundary; yet their union is not parallel into the boundary, since a product region from the
middle torus to the boundary would cross one of the other two. -/
theorem not_isEssentialSystem_threeTori :
    ¬ IsEssentialSystem threeTori ∧ ¬ IsBoundaryParallel threeTori := by
  have hs₀ : (((1 : Circle), (1 : Circle)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈
      middleTorus := rfl
  refine ⟨fun h => ?_, fun hpar => ?_⟩
  · have h3 := (h.2.2.2 _ (Or.inr (Or.inl hs₀))).2.2
    rw [connectedComponentIn_threeTori hs₀] at h3
    exact h3 isBoundaryParallel_middleTorus
  · rw [isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_torus_prod_unitInterval]
      at hpar
    obtain ⟨h, hemb, h0, h1, -⟩ := hpar
    let s : threeTori := ⟨_, Or.inr (Or.inl hs₀)⟩
    have hc : Continuous fun t : unitInterval => ((h (s, t)).2 : ℝ) := by
      have := hemb.continuous
      fun_prop
    have hstart : ((h (s, 0)).2 : ℝ) = 1 / 2 := by rw [h0]
    obtain ⟨t, ht⟩ : ∃ t : unitInterval,
        ((h (s, t)).2 : ℝ) = 1 / 4 ∨ ((h (s, t)).2 : ℝ) = 3 / 4 := by
      rcases h1 s with h2 | h2
      · have hend : ((h (s, 1)).2 : ℝ) = 0 := by rw [h2]; rfl
        obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hc
          (show (1 / 4 : ℝ) ∈ Icc _ _ by rw [hstart, hend]; constructor <;> norm_num)
        exact ⟨t, Or.inl ht⟩
      · have hend : ((h (s, 1)).2 : ℝ) = 1 := by rw [h2]; rfl
        obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
          (show (3 / 4 : ℝ) ∈ Icc _ _ by rw [hstart, hend]; constructor <;> norm_num)
        exact ⟨t, Or.inr ht⟩
    have hmem : h (s, t) ∈ threeTori := by
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inr ht)
    have heq : (⟨h (s, t), hmem⟩ : threeTori) = s :=
      congrArg Prod.fst (hemb.injective (h0 ⟨h (s, t), hmem⟩))
    have h3 : ((h (s, t)).2 : ℝ) = 1 / 2 :=
      congrArg (fun q : threeTori => ((q.1.2 : unitInterval) : ℝ)) heq
    rcases ht with ht | ht <;> rw [h3] at ht <;> norm_num at ht

/-- **Non-example: every condition holds of the whole, one fails of a component.**  The three
parallel tori taken together are a properly embedded two-sided surface, incompressible, not a
2-sphere (they are not connected) and not parallel into the boundary; they are not an essential
system, because the middle one is parallel to the boundary. -/
theorem not_isEssentialSystem_threeTori_whole :
    TopManifold.IsProperSubmanifold 3 2 threeTori ∧ IsTwoSided threeTori ∧
      IsIncompressible threeTori ∧ ¬ IsConnected threeTori ∧ ¬ IsBoundaryParallel threeTori ∧
      ¬ IsEssentialSystem threeTori :=
  ⟨ParallelLevels.isProperSubmanifold, ParallelLevels.isTwoSided, ParallelLevels.isIncompressible,
    ParallelLevels.not_isConnected, not_isEssentialSystem_threeTori.2,
    not_isEssentialSystem_threeTori.1⟩

/-- The Möbius band `{(r u, u²)}` in the open solid torus `ℂ × S¹`, with core `{0} × S¹`. -/
def moebiusBandInOpenSolidTorus : Set (ℂ × Circle) :=
  range fun p : ℝ × Circle => (((p.1 : ℂ) * (p.2 : ℂ)), p.2 ^ 2)

/-- **Non-example.**  The Möbius band in the open solid torus `ℂ × S¹` is not an essential
system: it is one-sided. -/
theorem not_isEssentialSystem_moebiusBand : ¬ IsEssentialSystem moebiusBandInOpenSolidTorus :=
  fun h => moebiusBand_not_bicollared h.2.2.1.isBicollared

/-- The torus bundle over the circle whose monodromy is the reflection `(a, b) ↦ (a, b⁻¹)` of
the torus `S¹ × S¹`: the quotient of `S¹ × S¹ × ℝ` by `(a, b, t) ∼ (a, b⁻¹, t + 1)`, a closed
3-manifold, which is not orientable. -/
abbrev ReflectionBundle : Type :=
  MappingTorusB ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))

/-- The torus that the circle `b = 1` of fixed points of the reflection sweeps out in the torus
bundle of the reflection: the image of the points `(a, 1, t)` of `S¹ × S¹ × ℝ`. -/
def oneSidedTorus : Set ReflectionBundle :=
  MappingTorusB.mk ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) ''
    {p : (Circle × Circle) × ℝ | p.1.2 = 1}

/-- **Non-example: a one-sided incompressible torus.**  The torus swept out by the circle of
fixed points in the torus bundle of the reflection has every property of an essential system but
one.  It is a properly embedded connected torus in a closed 3-manifold, so that it is not a
2-sphere and not parallel into the boundary, and it is incompressible, being a retract of the
bundle; but it is one-sided, a neighbourhood of it being the product of a circle and a Möbius
band, and so it is not an essential system. -/
theorem not_isEssentialSystem_oneSidedTorus :
    TopManifold.IsProperSubmanifold 3 2 oneSidedTorus ∧ IsConnected oneSidedTorus ∧
      Nonempty (oneSidedTorus ≃ₜ Circle × Circle) ∧ IsIncompressible oneSidedTorus ∧
      ¬ IsBoundaryParallel oneSidedTorus ∧ ¬ IsTwoSided oneSidedTorus ∧
      ¬ IsEssentialSystem oneSidedTorus := by
  have hp := MappingTorusB.isPresentation_mk
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))
  have hφ : ∀ a b : Circle, (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
      (Homeomorph.refl (Circle × Circle) (a, b)) = Homeomorph.refl (Circle × Circle) (a, b⁻¹) :=
    fun _ _ => rfl
  have h : oneSidedTorus = OneSidedTorus.carrier (Homeomorph.refl (Circle × Circle))
      (MappingTorusB.mk ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))) := rfl
  have hb : TopManifold.boundary 3 ReflectionBundle = ∅ :=
    ReflectionTorusBundle.topBoundary_eq_empty
  have hM : TopManifold.IsTopologicalManifold 3 ReflectionBundle :=
    (TopManifold.IsTopologicalManifold.of_chartedSpace :
      TopManifold.IsTopologicalManifold 3 ReflectionTorusBundle)
  rw [h]
  refine ⟨OneSidedTorus.isProperSubmanifold_carrier hp hφ,
    OneSidedTorus.isConnected_carrier hp hφ, OneSidedTorus.nonempty_homeomorph_carrier hp hφ,
    OneSidedTorus.isIncompressible_carrier hp hφ hM, ?_,
    OneSidedTorus.not_isTwoSided_carrier hp hφ,
    fun hS => OneSidedTorus.not_isTwoSided_carrier hp hφ hS.2.2.1⟩
  rw [isBoundaryParallel_iff_of_boundary_eq hb]
  exact Slice.not_isBoundaryParallelRel_empty (OneSidedTorus.isConnected_carrier hp hφ).nonempty

/-- The standard torus `{‖z‖ = 1}` of the open solid torus `ℂ × S¹`, around the core
`{0} × S¹`. -/
def compressibleTorus : Set (ℂ × Circle) :=
  {p : ℂ × Circle | ‖p.1‖ = 1}

/-- **Non-example: a compressible torus that is not parallel into the boundary.**  The standard
torus of the open solid torus `ℂ × S¹` has every property of an essential system but one.  It is
a properly embedded connected two-sided torus in a 3-manifold without boundary, so that it is
not a 2-sphere and not parallel into the boundary; but it is compressible: the disc
`z ↦ (z, 1)`, `‖z‖ ≤ 1`, meets it exactly in its boundary circle, which bounds no disc in the
torus.  So it is not an essential system, and incompressibility is the only condition that
fails. -/
theorem not_isEssentialSystem_compressibleTorus :
    TopManifold.IsProperSubmanifold 3 2 compressibleTorus ∧ IsConnected compressibleTorus ∧
      Nonempty (compressibleTorus ≃ₜ Circle × Circle) ∧ IsTwoSided compressibleTorus ∧
      ¬ IsBoundaryParallel compressibleTorus ∧ ¬ IsIncompressible compressibleTorus ∧
      ¬ IsEssentialSystem compressibleTorus := by
  have hinc : ¬ IsIncompressible compressibleTorus := fun h =>
    StandardTorus.not_isLoopIncompressible h.isLoopIncompressible
  refine ⟨StandardTorus.isProperSubmanifold, StandardTorus.isConnected,
    StandardTorus.nonempty_homeomorph, StandardTorus.isTwoSided, ?_, hinc,
    fun hS => hinc ((isEssentialSystem_iff_of_isConnected StandardTorus.isConnected).1 hS).2.2.1⟩
  rw [isBoundaryParallel_iff_of_boundary_eq StandardTorus.boundary_eq_empty]
  exact Slice.not_isBoundaryParallelRel_empty StandardTorus.isConnected.nonempty

end NonExamples

end Manifold3
