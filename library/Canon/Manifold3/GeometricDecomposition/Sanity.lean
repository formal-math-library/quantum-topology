/-
Tests for geometric decompositions along tori.
-/
import Canon.Manifold3.GeometricDecomposition
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.BoundaryPlane
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Manifold3.GeometricPieces
import Canon.Lemmas.Manifold3.HorotorusDouble
import Canon.Lemmas.Manifold3.HorotorusPieces
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.InnerTorusCollar
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.VerticalAnnulus
import Canon.Manifold3.Models.SeifertSolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Order.Minimal

/-!
# Tests for `Manifold3.IsGeometricDecomposition`

Examples: the empty family in a connected Seifert fibred space, such as the 3-sphere, a product
`F × S¹` of a surface with the circle (the 3-torus, the solid torus, the thickened torus) or the
complement of a torus knot, and in a connected manifold whose interior is hyperbolic of finite
volume, such as the complement of a hyperbolic link or a cusped orbit space of finite volume;
every finite family of level tori `T² × {t}`, `0 < t < 1`, of the thickened torus `T² × [0, 1]`;
a coordinate torus of the 3-torus, which is essential; a horotorus of a cusp in a cusped hyperbolic
manifold of finite volume with a boundary plane, which cuts off the end of the cusp, a Seifert
fibred piece, and leaves next to it a hyperbolic piece that has no Seifert fibration; the
horotorus in the middle of the double of such a manifold along a cusp, a single torus between two
hyperbolic pieces of finite volume, neither of them Seifert fibred.

Volume: a hyperbolic piece has an interior with a complete hyperbolic structure of finite volume.
In a space that is not compact, or whose boundary components are all tori, this is what the
notion asks, as the first source does; on a compact space without boundary every complete
hyperbolic structure has finite volume. The closed half-space, whose interior is hyperbolic
3-space, of infinite volume, is not a hyperbolic piece. A cusped orbit space of finite volume
with a boundary plane attached is not compact and has no Seifert fibration: it is a hyperbolic
piece by its finite volume alone. In a compact space with a boundary component that is not a
torus, no finite volume is asked: the closed 3-ball, whose boundary is a sphere, is a hyperbolic
piece, although every complete hyperbolic structure on its interior has infinite volume.

Values: where the empty family is a geometric decomposition it is the only minimal one, so a
nonempty family of level tori is a geometric decomposition that is not minimal.

Non-examples: the compressible torus of radius `1 / 2` in the solid torus; two tori that touch;
the infinite family of all level tori between two levels; a boundary torus of the thickened
torus; a vertical annulus of the thickened torus, which is two-sided and incompressible and has
a Seifert fibred complement, but is not a torus; a family with an empty member; the 2-torus
inside itself; the empty family in the closed half-space; every family in a space with a
one-point component, such as a point or the disjoint union of the 3-torus and a point.

Properties: the members are nonempty, compact, proper subsets that miss the boundary, their union
is closed and the pieces are open; a space with a nonempty geometric decomposition is a
3-manifold; a homeomorphism carries geometric decompositions to geometric decompositions.
-/

namespace Manifold3

open Set Topology
open scoped Manifold

/-- The level torus `T² × {t}` of the thickened torus `T² × [0, 1]`, taken as
`(S¹ × [0, 1]) × S¹`. -/
def thickenedTorusLevel (t : ℝ) : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | (p.1.2 : ℝ) = t}

/-- A torus of the thickened torus `(S¹ × [0, 1]) × S¹` that touches the level torus at `1 / 2`
along a circle: it lies over the graph of `u ↦ 1 / 2 + (1 - Re u) / 8`. -/
def thickenedTorusBump : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | (p.1.2 : ℝ) = 1 / 2 + (1 - (p.1.1 : ℂ).re) / 8}

/-- The vertical annulus `{1} × [0, 1] × S¹` of the thickened torus `(S¹ × [0, 1]) × S¹`. -/
def thickenedTorusAnnulus : Set ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  {p | p.1.1 = 1}

/-- The torus of radius `1 / 2` in the solid torus `D² × S¹`, parallel to the boundary torus. -/
def solidTorusInnerTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  {p | ‖(p.1 : ℂ)‖ = 1 / 2}

/-- The coordinate torus `S¹ × {1} × S¹` of the 3-torus `(S¹ × S¹) × S¹`. -/
def torus3Coordinate : Set ((Circle × Circle) × Circle) :=
  {p | p.1.2 = 1}

/-- The 3-sphere, as the unit sphere of Euclidean 4-space. -/
def sphere3 : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.sphere 0 1

/-- The closed 3-ball, as the closed unit ball of Euclidean 3-space. -/
def closedBall3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 1

section General

variable {M : Type*} [TopologicalSpace M]

/-- The empty family is a geometric decomposition exactly when every connected component of the
space is Seifert fibred or hyperbolic: its part off the boundary carries a complete hyperbolic
structure, of finite volume unless the space is compact with a boundary component that is not a
torus. -/
theorem isGeometricDecomposition_empty_iff :
    IsGeometricDecomposition (∅ : Set (Set M)) ↔
      ∀ x : M, Nonempty (SeifertFibration (connectedComponent x)) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(connectedComponent x \ TopManifold.boundary 3 M),
          S.volume < ⊤ ∨ (CompactSpace M ∧ ∃ y ∈ TopManifold.boundary 3 M,
            IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) :=
  isGeometricDecomposition_empty_iff_forall_connectedComponent

/-- A connected Seifert fibred space needs no tori. -/
theorem isGeometricDecomposition_empty_of_seifertFibration [PreconnectedSpace M]
    (S : SeifertFibration M) : IsGeometricDecomposition (∅ : Set (Set M)) := by
  rw [isGeometricDecomposition_empty_iff]
  intro x
  left
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨S.map (Homeomorph.Set.univ M).symm⟩

/-- A space that carries a complete hyperbolic structure of finite volume needs no tori: it has
no boundary points, and it is a single hyperbolic piece. -/
theorem isGeometricDecomposition_empty_of_completeStructure (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) : IsGeometricDecomposition (∅ : Set (Set M)) :=
  isGeometricDecomposition_empty_of_hyperbolic S hS

/-- The link with Mathlib's manifolds with boundary: on a connected 3-manifold with boundary
whose manifold interior carries a complete hyperbolic structure of finite volume, the empty
family is a geometric decomposition. -/
theorem isGeometricDecomposition_empty_of_completeStructure_interior
    [ChartedSpace (EuclideanHalfSpace 3) M] [PreconnectedSpace M]
    (S : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hS : S.volume < ⊤) :
    IsGeometricDecomposition (∅ : Set (Set M)) := by
  rw [isGeometricDecomposition_empty_iff]
  intro x
  right
  have h1 : connectedComponent x \ TopManifold.boundary 3 M = (𝓡∂ 3).interior M := by
    rw [PreconnectedSpace.connectedComponent_eq_univ, TopManifold.boundary_eq_modelBoundary,
      ← compl_eq_univ_sdiff, ModelWithCorners.compl_boundary]
  refine ⟨S.transport (Homeomorph.setCongr h1), Or.inl ?_⟩
  rwa [Hyperbolic.CompleteStructure.transport_volume]

/-- The notion in a 3-manifold with boundary in Mathlib's sense: the interior of a piece is its
part in the manifold interior, so a family of disjoint two-sided incompressible tori is a
geometric decomposition exactly when every piece `P` is Seifert fibred or `P ∩ Int M` carries a
complete hyperbolic structure, of finite volume unless `M` is compact with a boundary component
that is not a torus. -/
theorem isGeometricDecomposition_iff_of_chartedSpace [ChartedSpace (EuclideanHalfSpace 3) M]
    {𝒯 : Set (Set M)} :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
        ∃ S : Hyperbolic.CompleteStructure
            ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x ∩ (𝓡∂ 3).interior M),
          S.volume < ⊤ ∨ (CompactSpace M ∧ ∃ y ∈ (𝓡∂ 3).boundary M,
            IsEmpty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) y) ≃ₜ Circle × Circle)) := by
  have h : ∀ C : Set M, C \ TopManifold.boundary 3 M = C ∩ (𝓡∂ 3).interior M := fun C => by
    rw [TopManifold.boundary_eq_modelBoundary, Set.sdiff_eq, ModelWithCorners.compl_boundary]
  unfold IsGeometricDecomposition
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x _ => or_congr_right ?_
  rw [h, TopManifold.boundary_eq_modelBoundary]

/-- The notion of the first source: in a space that is not compact, or all of whose boundary
components are tori, in particular in a space without boundary points, a family is a geometric
decomposition exactly when its members are finitely many disjoint two-sided incompressible tori
and every piece is Seifert fibred or has an interior with a complete hyperbolic structure of
finite volume. -/
theorem isGeometricDecomposition_iff_exists_volume_lt_top {𝒯 : Set (Set M)}
    (hM : CompactSpace M → ∀ y ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
        ∃ S : Hyperbolic.CompleteStructure
            ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M), S.volume < ⊤ := by
  unfold IsGeometricDecomposition
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x _ => or_congr_right (exists_congr fun S => ?_)
  refine or_iff_left ?_
  rintro ⟨hc, y, hy, hne⟩
  obtain ⟨e⟩ := hM hc y hy
  exact hne.false e

/-- Outside the first source's setting: in a compact space with a boundary component that is not
a torus, such as a ball or a handlebody, a family is a geometric decomposition exactly when its
members are finitely many disjoint two-sided incompressible tori and every piece is Seifert
fibred or has an interior with a complete hyperbolic structure, of any volume. -/
theorem isGeometricDecomposition_iff_nonempty_completeStructure [CompactSpace M]
    {𝒯 : Set (Set M)}
    (hM : ∃ y ∈ TopManifold.boundary 3 M,
      IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) :
    IsGeometricDecomposition 𝒯 ↔ 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
        Nonempty (Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M)) := by
  unfold IsGeometricDecomposition
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x _ => or_congr_right ?_
  exact ⟨fun ⟨S, _⟩ => ⟨S⟩, fun ⟨S⟩ => ⟨S, Or.inr ⟨inferInstance, hM⟩⟩⟩

/-- The finite volume of the hyperbolic pieces of the source, in the closed case: a compact
connected space without boundary points needs no tori exactly when it is Seifert fibred or
carries a complete hyperbolic structure of finite volume. A complete hyperbolic structure on a
compact space has finite volume. -/
theorem isGeometricDecomposition_empty_iff_of_compactSpace [CompactSpace M] [ConnectedSpace M]
    (hM : TopManifold.boundary 3 M = ∅) :
    IsGeometricDecomposition (∅ : Set (Set M)) ↔
      Nonempty (SeifertFibration M) ∨ ∃ S : Hyperbolic.CompleteStructure M, S.volume < ⊤ := by
  rw [isGeometricDecomposition_empty_iff]
  constructor
  · intro h
    obtain ⟨x⟩ : Nonempty M := inferInstance
    rcases h x with ⟨⟨S⟩⟩ | ⟨S, -⟩
    · left
      rw [PreconnectedSpace.connectedComponent_eq_univ] at S
      exact ⟨S.map (Homeomorph.Set.univ M)⟩
    · right
      rw [PreconnectedSpace.connectedComponent_eq_univ, hM, sdiff_empty] at S
      exact ⟨S.transport (Homeomorph.Set.univ M).symm,
        (S.transport (Homeomorph.Set.univ M).symm).volume_lt_top_of_compactSpace⟩
  · rintro (⟨⟨S⟩⟩ | ⟨S, hS⟩) x
    · left
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact ⟨S.map (Homeomorph.Set.univ M).symm⟩
    · right
      rw [PreconnectedSpace.connectedComponent_eq_univ, hM, sdiff_empty]
      refine ⟨S.transport (Homeomorph.Set.univ M), Or.inl ?_⟩
      rwa [Hyperbolic.CompleteStructure.transport_volume]

/-- The value of the decomposition where no torus is needed: if the empty family is a geometric
decomposition, then it is the only minimal one, the family of JSJ tori. -/
theorem minimal_isGeometricDecomposition_iff_of_empty
    (h : IsGeometricDecomposition (∅ : Set (Set M))) (𝒯 : Set (Set M)) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  constructor
  · intro h'
    exact subset_empty_iff.mp (h'.2 h (empty_subset 𝒯))
  · rintro rfl
    exact ⟨h, fun _ _ _ => empty_subset _⟩

/-- The family of JSJ tori of a connected Seifert fibred space is empty. -/
theorem minimal_isGeometricDecomposition_iff_of_seifertFibration [PreconnectedSpace M]
    (S : SeifertFibration M) (𝒯 : Set (Set M)) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  minimal_isGeometricDecomposition_iff_of_empty
    (isGeometricDecomposition_empty_of_seifertFibration S) 𝒯

/-- Every torus of a geometric decomposition is nonempty. -/
theorem IsGeometricDecomposition.nonempty_of_mem {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) {T : Set M} (hT : T ∈ 𝒯) : T.Nonempty := by
  obtain ⟨e⟩ := (h.2.2.1 T hT).1
  exact ⟨e.symm (1, 1), (e.symm (1, 1)).2⟩

/-- Every torus of a geometric decomposition is compact. -/
theorem IsGeometricDecomposition.isCompact_of_mem {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) {T : Set M} (hT : T ∈ 𝒯) : IsCompact T := by
  obtain ⟨e⟩ := (h.2.2.1 T hT).1
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

/-- In a Hausdorff space the union of the tori of a geometric decomposition is closed, so the
pieces are the components of an open set. -/
theorem IsGeometricDecomposition.isClosed_sUnion [T2Space M] {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) : IsClosed (⋃₀ 𝒯) := by
  rw [sUnion_eq_biUnion]
  exact h.1.isClosed_biUnion fun T hT => (h.isCompact_of_mem hT).isClosed

/-- In a locally connected Hausdorff space the pieces of a geometric decomposition are open. -/
theorem IsGeometricDecomposition.isOpen_connectedComponentIn [T2Space M]
    [LocallyConnectedSpace M] {𝒯 : Set (Set M)} (h : IsGeometricDecomposition 𝒯) (x : M) :
    IsOpen (connectedComponentIn (⋃₀ 𝒯)ᶜ x) :=
  h.isClosed_sUnion.isOpen_compl.connectedComponentIn

/-- A torus of a geometric decomposition is never the whole space: a bicollar neighbourhood
needs room on both sides. -/
theorem IsGeometricDecomposition.ne_univ_of_mem {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) {T : Set M} (hT : T ∈ 𝒯) : T ≠ univ := by
  rintro rfl
  obtain ⟨x, -⟩ := h.nonempty_of_mem hT
  obtain ⟨b, hb, hb0, -, -⟩ := (h.2.2.1 univ hT).2.1
  have h1 : b (⟨b (⟨x, mem_univ x⟩, ⟨1, by norm_num⟩), mem_univ _⟩, ⟨0, by norm_num⟩) =
      b (⟨x, mem_univ x⟩, ⟨1, by norm_num⟩) := hb0 _ _ rfl
  have h2 : (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) = ⟨1, by norm_num⟩ :=
    congrArg Prod.snd (hb.injective h1)
  have h3 : (0 : ℝ) = 1 := congrArg Subtype.val h2
  norm_num at h3

/-- The tori of a geometric decomposition lie in the interior of the manifold: a two-sided torus
contains no boundary point. -/
theorem IsGeometricDecomposition.disjoint_boundary {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) {T : Set M} (hT : T ∈ 𝒯) :
    Disjoint T (TopManifold.boundary 3 M) := by
  obtain ⟨⟨e⟩, h2, -⟩ := h.2.2.1 T hT
  refine h2.disjoint_boundary (h.isCompact_of_mem hT) fun x => ?_
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_circle_prod_circle (e x)
  exact ⟨e.toOpenPartialHomeomorph.trans φ, by simp [hφ]⟩

/-- The tori of a geometric decomposition are incompressible. -/
theorem IsGeometricDecomposition.isIncompressible {𝒯 : Set (Set M)} {T : Set M}
    (h : IsGeometricDecomposition 𝒯) (hT : T ∈ 𝒯) : IsIncompressible T :=
  (h.2.2.1 T hT).2.2

/-- The setting of the sources: a space with a nonempty geometric decomposition is a 3-manifold,
possibly with boundary. The incompressibility of a member carries this. -/
theorem IsGeometricDecomposition.isTopologicalManifold {𝒯 : Set (Set M)}
    (h : IsGeometricDecomposition 𝒯) (hne : 𝒯.Nonempty) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨T, hT⟩ := hne
  exact (h.isIncompressible hT).isSurfaceIn.isTopologicalManifold

/-- The tori of a geometric decomposition satisfy the loop condition: a family with a member
that has a compressing disc is not a geometric decomposition. -/
theorem not_isGeometricDecomposition_of_not_isLoopIncompressible {𝒯 : Set (Set M)} {T : Set M}
    (hT : T ∈ 𝒯) (h : ¬ IsLoopIncompressible T) : ¬ IsGeometricDecomposition 𝒯 :=
  fun h' => h (h'.isIncompressible hT).isLoopIncompressible

/-- A homeomorphism carries a geometric decomposition to a geometric decomposition. -/
theorem IsGeometricDecomposition.image_homeomorph {M' : Type*} [TopologicalSpace M']
    (e : M ≃ₜ M') {𝒯 : Set (Set M)} (h : IsGeometricDecomposition 𝒯) :
    IsGeometricDecomposition ((fun T => e '' T) '' 𝒯) := by
  refine ⟨h.1.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    have hTT : T ≠ T' := fun hTT => hne (by rw [hTT])
    exact (disjoint_image_iff e.injective).mpr (h.2.1 hT hT' hTT)
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨⟨f⟩, ht, hi⟩ := h.2.2.1 T hT
    exact ⟨⟨(e.image T).symm.trans f⟩, ht.image_homeomorph e, hi.image e⟩
  · intro y hy
    have hx : e.symm y ∉ ⋃₀ 𝒯 := by
      rintro ⟨T, hT, hxT⟩
      exact hy ⟨e '' T, ⟨T, hT, rfl⟩, e.symm y, hxT, e.apply_symm_apply y⟩
    have hcompl : e '' (⋃₀ 𝒯)ᶜ = (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ := by
      rw [image_compl_eq e.bijective, image_sUnion]
    have key : connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y =
        e '' connectedComponentIn (⋃₀ 𝒯)ᶜ (e.symm y) := by
      rw [e.image_connectedComponentIn hx, hcompl, e.apply_symm_apply]
    rw [key]
    rcases h.2.2.2 (e.symm y) hx with ⟨⟨S⟩⟩ | ⟨S, hS⟩
    · exact Or.inl ⟨S.map (e.image _)⟩
    · have hset : e '' (connectedComponentIn (⋃₀ 𝒯)ᶜ (e.symm y) \ TopManifold.boundary 3 M) =
          e '' connectedComponentIn (⋃₀ 𝒯)ᶜ (e.symm y) \ TopManifold.boundary 3 M' := by
        rw [image_sdiff e.injective, TopManifold.image_boundary]
      refine Or.inr ⟨S.transport ((e.image _).trans (Homeomorph.setCongr hset)).symm, ?_⟩
      rw [Hyperbolic.CompleteStructure.transport_volume]
      rcases hS with hS | ⟨hc, z, hz, hne⟩
      · exact Or.inl hS
      · have hz' : e z ∈ TopManifold.boundary 3 M' := by
          rw [← TopManifold.image_boundary e]
          exact mem_image_of_mem e hz
        have hcomp : e '' connectedComponentIn (TopManifold.boundary 3 M) z =
            connectedComponentIn (TopManifold.boundary 3 M') (e z) := by
          rw [e.image_connectedComponentIn hz, TopManifold.image_boundary]
        exact Or.inr ⟨e.compactSpace, e z, hz',
          ⟨fun f => hne.false (((e.image _).trans (Homeomorph.setCongr hcomp)).trans f)⟩⟩

/-- Every piece has to be geometric: a space with a one-point connected component has no
geometric decomposition at all. No torus passes through the point, so the point is a piece, and
a point is neither Seifert fibred nor hyperbolic. -/
theorem not_isGeometricDecomposition_of_subsingleton_connectedComponent {𝒯 : Set (Set M)}
    {x : M} (hx : (connectedComponent x).Subsingleton) : ¬ IsGeometricDecomposition 𝒯 := by
  intro h
  have hxT : x ∉ ⋃₀ 𝒯 := by
    rintro ⟨T, hT, hxT⟩
    obtain ⟨e⟩ := (h.2.2.1 T hT).1
    have hconn : ConnectedSpace T := e.symm.surjective.connectedSpace e.symm.continuous
    have hpre : IsPreconnected T := isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have hsub : T ⊆ connectedComponent x := hpre.subset_connectedComponent hxT
    have h1 : e.symm (1, 1) = e.symm (-1, 1) :=
      Subtype.ext (hx (hsub (e.symm (1, 1)).2) (hsub (e.symm (-1, 1)).2))
    have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) :=
      congrArg (fun q : Circle × Circle => (q.1 : ℂ)) (e.symm.injective h1)
    norm_num at h2
  have hP : (connectedComponentIn (⋃₀ 𝒯)ᶜ x).Subsingleton :=
    hx.anti (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hxT))
  rcases h.2.2.2 x hxT with ⟨⟨S⟩⟩ | ⟨S, -⟩
  · have h1 : Subsingleton ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x) := hP.coe_sort
    have h2 : Nonempty ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x) :=
      ⟨⟨x, mem_connectedComponentIn hxT⟩⟩
    exact (isEmpty_seifertFibration_of_subsingleton _).false S
  · have h1 : Subsingleton ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M) :=
      (hP.anti sdiff_subset).coe_sort
    exact (isEmpty_completeStructure_of_subsingleton _).false S

end General

section Products

/-- The product of a connected surface with the circle, when it is an orientable 3-manifold, is
Seifert fibred, so its family of JSJ tori is empty. A surface is a space in which every point has
a neighbourhood that is an embedded closed disc. -/
theorem minimal_isGeometricDecomposition_prod_circle_iff {F : Type*} [TopologicalSpace F]
    [PreconnectedSpace F]
    (hF : ∀ x : F, ∃ g : Metric.closedBall (0 : ℂ) 1 → F, IsEmbedding g ∧ range g ∈ 𝓝 x)
    (hM : IsOrientableManifold (F × Circle))
    (𝒯 : Set (Set (F × Circle))) : Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  minimal_isGeometricDecomposition_iff_of_seifertFibration (SeifertFibration.prodCircle hF hM) 𝒯

/-- The family of JSJ tori of the 3-torus is empty. -/
theorem minimal_isGeometricDecomposition_torus3_iff (𝒯 : Set (Set ((Circle × Circle) × Circle))) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  minimal_isGeometricDecomposition_prod_circle_iff hasDiscNhds_circle_prod_circle
    isOrientableManifold_torus3 𝒯

/-- The family of JSJ tori of the solid torus `D² × S¹` is empty. -/
theorem minimal_isGeometricDecomposition_solidTorus_iff
    (𝒯 : Set (Set (Metric.closedBall (0 : ℂ) 1 × Circle))) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) 1).isPreconnected
  exact minimal_isGeometricDecomposition_prod_circle_iff hasDiscNhds_closedBall
    isOrientableManifold_solidTorus 𝒯

/-- Seifert fibred or hyperbolic, not both: the 3-sphere is Seifert fibred, by the Hopf
fibration, so its family of JSJ tori is empty, although the 3-sphere, being compact and simply
connected, carries no complete hyperbolic structure. -/
theorem minimal_isGeometricDecomposition_sphere3_iff (𝒯 : Set (Set sphere3)) :
    (Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅) ∧
      IsEmpty (Hyperbolic.CompleteStructure sphere3) := by
  have : SimplyConnectedSpace sphere3 := EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  obtain ⟨S⟩ : Nonempty (SeifertFibration sphere3) := nonempty_seifertFibration_sphere
  exact ⟨minimal_isGeometricDecomposition_iff_of_seifertFibration S 𝒯,
    isEmpty_completeStructure_sphere3⟩

/-- The closed 3-ball is compact and its boundary, the 2-sphere, is a boundary component that is
not a torus. -/
theorem exists_mem_boundary_closedBall3_isEmpty_homeomorph :
    ∃ y ∈ TopManifold.boundary 3 closedBall3,
      IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 closedBall3) y) ≃ₜ
        Circle × Circle) := by
  have hb : TopManifold.boundary 3 closedBall3 =
      {x : closedBall3 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := TopManifold.boundary_closedBall
  have himage : Subtype.val '' {x : closedBall3 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr hx
    · intro hv
      have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
      exact ⟨⟨v, Metric.mem_closedBall.mpr (by rw [dist_zero_right, hv'])⟩, hv', rfl⟩
  have hpre : IsPreconnected {x : closedBall3 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himage]
    refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let y : closedBall3 := ⟨EuclideanSpace.single 0 1, by
    rw [closedBall3, Metric.mem_closedBall, dist_zero_right]
    simp⟩
  have hy : y ∈ {x : closedBall3 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1
    simp
  refine ⟨y, hb ▸ hy, ⟨fun e => ?_⟩⟩
  rw [hb, hpre.connectedComponentIn hy] at e
  have e' : ↥{x : closedBall3 | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himage)
  exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (e.symm.trans e')

/-- The interior of a piece, and the one case of infinite volume: the closed 3-ball is compact
and its boundary is a sphere, not a torus, so a complete hyperbolic structure of any volume on
its interior makes it a hyperbolic piece. The interior, the open ball, is homeomorphic to
hyperbolic 3-space, so the family of JSJ tori of the closed 3-ball is empty; every complete
hyperbolic structure on the interior has infinite volume, its group being trivial; and the
closed ball itself, being compact and simply connected, carries no complete hyperbolic
structure. -/
theorem minimal_isGeometricDecomposition_closedBall3_iff (𝒯 : Set (Set closedBall3)) :
    (Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅) ∧
      IsEmpty (Hyperbolic.CompleteStructure closedBall3) ∧
      ∀ S : Hyperbolic.CompleteStructure
          ↥((univ : Set closedBall3) \ TopManifold.boundary 3 closedBall3), S.volume = ⊤ := by
  have hc : Convex ℝ closedBall3 := convex_closedBall 0 1
  have : PreconnectedSpace closedBall3 :=
    isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have : ContractibleSpace closedBall3 :=
    hc.contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : CompactSpace closedBall3 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine ⟨minimal_isGeometricDecomposition_iff_of_empty ?_ 𝒯,
    Hyperbolic.CompleteStructure.isEmpty_of_compact_of_simplyConnected _, fun S => ?_⟩
  · rw [isGeometricDecomposition_empty_iff]
    intro x
    right
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    obtain ⟨S⟩ := nonempty_completeStructure_closedBall_diff_boundary
    exact ⟨S, Or.inr ⟨inferInstance, exists_mem_boundary_closedBall3_isEmpty_homeomorph⟩⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_closedBall_diff_boundary
    have : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
    have : ContractibleSpace
        ↥((univ : Set closedBall3) \ TopManifold.boundary 3 closedBall3) := e.contractibleSpace
    exact S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace

/-- The volume condition at work: the closed half-space of `ℝ³` is not compact and its boundary
is a plane, so it is not Seifert fibred; its interior is the upper half-space, which carries a
complete hyperbolic structure, but only of infinite volume. So the empty family is not a
geometric decomposition of the closed half-space, while it is one of the closed ball. -/
theorem not_isGeometricDecomposition_empty_halfSpace :
    ¬ IsGeometricDecomposition (∅ : Set (Set (EuclideanHalfSpace 3))) ∧
      Nonempty (Hyperbolic.CompleteStructure
        ↥((univ : Set (EuclideanHalfSpace 3)) \
          TopManifold.boundary 3 (EuclideanHalfSpace 3))) := by
  have e : Hyperbolic.UpperHalfSpace ≃ₜ
      ↥((univ : Set (EuclideanHalfSpace 3)) \ TopManifold.boundary 3 (EuclideanHalfSpace 3)) :=
    (Hyperbolic.UpperHalfSpace.isOpenEmbedding_toHalfSpace.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (by
        rw [Hyperbolic.UpperHalfSpace.range_toHalfSpace_eq_compl_boundary, compl_eq_univ_sdiff]))
  refine ⟨fun h => ?_, (nonempty_completeStructure_congr e).mp
    nonempty_completeStructure_upperHalfSpace⟩
  have h0 := isGeometricDecomposition_empty_iff.mp h 0
  rw [PreconnectedSpace.connectedComponent_eq_univ] at h0
  rcases h0 with ⟨⟨F⟩⟩ | ⟨S, hS | ⟨hc, -⟩⟩
  · obtain ⟨e₀⟩ := nonempty_homeomorph_boundary_halfSpace
    exact (isEmpty_seifertFibration_of_homeomorph_boundary e₀).false
      (F.map (Homeomorph.Set.univ _))
  · have : ContractibleSpace
        ↥((univ : Set (EuclideanHalfSpace 3)) \ TopManifold.boundary 3 (EuclideanHalfSpace 3)) :=
      e.symm.contractibleSpace
    exact hS.ne (S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace)
  · have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} :=
      isCompact_iff_compactSpace.mpr hc
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    have hmem : EuclideanSpace.single (0 : Fin 3) (|R| + 1) ∈
        {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} := by
      show (0 : ℝ) ≤ (EuclideanSpace.single (0 : Fin 3) (|R| + 1)) 0
      simp
      positivity
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R]

/-- A cusped hyperbolic piece of finite volume: the orbit space of hyperbolic 3-space under the
congruence subgroup of level `2 + i` of the Picard group carries a complete hyperbolic structure
of finite volume with a cusp, the image of the horoball `{(z, t) | 1 ≤ t}`, and its family of
JSJ tori is empty. -/
theorem minimal_isGeometricDecomposition_picard_iff
    (𝒯 : Set (Set (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
      Hyperbolic.UpperHalfSpace))) :
    (Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅) ∧
      ∃ S : Hyperbolic.CompleteStructure
          (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace),
        S.volume < ⊤ ∧
          S.IsCuspNeighbourhood (S.proj '' {p : Hyperbolic.UpperHalfSpace | 1 ≤ p.t}) := by
  have hvol : Hyperbolic.picardModel.volume < ⊤ :=
    lt_of_le_of_lt (Hyperbolic.picardModel.volume_le_of_covers
      Hyperbolic.Picard.measurableSet_coverSet Hyperbolic.Picard.exists_mem_isomGamma_mem_coverSet)
      Hyperbolic.Picard.volume_coverSet_lt_top
  exact ⟨minimal_isGeometricDecomposition_iff_of_empty
      (isGeometricDecomposition_empty_of_completeStructure Hyperbolic.picardModel hvol) 𝒯,
    Hyperbolic.picardModel, hvol,
    Hyperbolic.CuspSanity.isCuspNeighbourhood_of_isPicardCongruence
      fun γ => Hyperbolic.Picard.mem_isomGamma_iff γ⟩

/-- The complement of the torus knot `T(p, q)` in the 3-sphere is Seifert fibred, so its family
of JSJ tori is empty. -/
theorem minimal_isGeometricDecomposition_complement_torusKnot_iff (p q : ℤ)
    (h : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (𝒯 : Set (Set ↥(Knot.torusKnot p q h).complement)) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  have := Knot.locallyConnectedSpace_opens_sphere (Knot.torusKnot p q h).complement
  exact minimal_isGeometricDecomposition_iff_of_empty
    (isGeometricDecomposition_empty_of_nonempty_seifertFibration
      (Knot.nonempty_seifertFibration_complement_torusKnot p q h hp hq)) 𝒯

/-- The complement of a hyperbolic link in the 3-sphere, one whose complement carries a complete
hyperbolic structure of finite volume, is a single hyperbolic piece: its family of JSJ tori is
empty. -/
theorem minimal_isGeometricDecomposition_complement_iff_of_isHyperbolic {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : L.IsHyperbolic) (𝒯 : Set (Set ↥L.complement)) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  obtain ⟨S, -, hS⟩ := hL
  exact minimal_isGeometricDecomposition_iff_of_empty
    (isGeometricDecomposition_empty_of_completeStructure S hS) 𝒯

end Products

section Torus3

/-- An essential torus: the coordinate torus `S¹ × {1} × S¹` of the 3-torus is two-sided and
incompressible, and it is not parallel into the boundary, which is empty. It cuts the 3-torus
into `S¹ × (S¹ ∖ {1}) × S¹`, which is Seifert fibred, so it is a geometric decomposition by
itself. -/
theorem isGeometricDecomposition_singleton_torus3Coordinate :
    IsGeometricDecomposition {torus3Coordinate} ∧ ¬ IsBoundaryParallel torus3Coordinate := by
  let e : torus3Coordinate ≃ₜ Circle × Circle :=
    { toFun := fun p => (p.1.1.1, p.1.2)
      invFun := fun q => ⟨((q.1, 1), q.2), rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, c⟩, hp⟩
        change b = 1 at hp
        exact Subtype.ext (Prod.ext (Prod.ext rfl hp.symm) rfl)
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_fst).comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).subtype_mk _ }
  let σ : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle :=
    ((Homeomorph.prodAssoc Circle Circle Circle).trans
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm Circle Circle))).trans
      (Homeomorph.prodAssoc Circle Circle Circle).symm
  have hσ : torus3Coordinate = σ '' {p : (Circle × Circle) × Circle | p.2 = 1} := by
    ext ⟨⟨a, b⟩, c⟩
    constructor
    · intro h
      change b = 1 at h
      exact ⟨((a, c), 1), rfl, by rw [h]; rfl⟩
    · rintro ⟨⟨⟨a', c'⟩, b'⟩, hb, hp⟩
      change b' = 1 at hb
      have h2 : ((a', b'), c') = ((a, b), c) := hp
      have h3 : b' = b := congrArg (fun p : (Circle × Circle) × Circle => p.1.2) h2
      change b = 1
      rw [← h3, hb]
  have hr : Continuous fun p : (Circle × Circle) × Circle =>
      (((p.1.1, 1), p.2) : (Circle × Circle) × Circle) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  have hloop : IsLoopContractible torus3Coordinate := by
    intro d hd hdS
    refine ⟨_, hr.comp hd.continuous, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      rfl
    · have hz' : z ∈ d ⁻¹' torus3Coordinate := by
        rw [hdS]
        exact hz
      have h1 : (d z).1.2 = 1 := hz'
      exact Prod.ext (Prod.ext rfl h1.symm) rfl
  refine ⟨⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, fun x _ => Or.inl ?_⟩, ?_⟩
  · rintro T rfl
    refine ⟨⟨e⟩, ?_,
      hloop.isIncompressible_of_torus TopManifold.isTopologicalManifold_threeTorus ⟨e⟩⟩
    rw [hσ]
    exact (isTwoSided_slice_circle (Circle × Circle) 1).image_homeomorph σ
  · rw [sUnion_singleton]
    exact nonempty_seifertFibration_connectedComponentIn_compl_preimage_fst
      hasDiscNhds_circle_prod_circle isOrientableManifold_torus3
      (isClosed_eq continuous_snd continuous_const : IsClosed {y : Circle × Circle | y.2 = 1}) x
  · rw [isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty
      TopManifold.boundary_torus_prod_circle]
    exact Set.Nonempty.ne_empty ⟨((1, 1), 1), rfl⟩

/-- The coordinate torus of the 3-torus is a geometric decomposition that is not minimal: the
3-torus is Seifert fibred, so the torus can be left out. -/
theorem not_minimal_singleton_torus3Coordinate :
    ¬ Minimal IsGeometricDecomposition {torus3Coordinate} := fun h =>
  singleton_ne_empty _ ((minimal_isGeometricDecomposition_torus3_iff _).1 h)

end Torus3

section ThickenedTorus

/-- Every finite family of level tori `T² × {t}`, `0 < t < 1`, is a geometric decomposition of
the thickened torus `T² × [0, 1]`: the pieces are the slabs between consecutive levels. -/
theorem isGeometricDecomposition_levelTori {s : Set ℝ} (hs : s.Finite) (h : s ⊆ Ioo 0 1) :
    IsGeometricDecomposition (thickenedTorusLevel '' s) := by
  refine ⟨hs.image _, ?_, ?_, fun x _ => Or.inl ?_⟩
  · rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ hne
    exact ThickenedTorus.disjoint_graphTorus fun _ htt => hne (congrArg thickenedTorusLevel htt)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ThickenedTorus.graphTorusHomeomorph continuous_const
        fun _ => ⟨(h ht).1.le, (h ht).2.le⟩⟩,
      ThickenedTorus.isTwoSided_graphTorus continuous_const fun _ => h ht,
      (ThickenedTorus.isLoopIncompressible_graphTorus continuous_const
        fun _ => ⟨(h ht).1.le, (h ht).2.le⟩).isIncompressible_of_torus
        ThickenedTorus.isTopologicalManifold_annulus_prod_circle
        ⟨ThickenedTorus.graphTorusHomeomorph continuous_const
          fun _ => ⟨(h ht).1.le, (h ht).2.le⟩⟩⟩
  · have h1 := ThickenedTorus.sUnion_image_levelTorus s
    have h2 := ThickenedTorus.nonempty_seifertFibration_piece
      (ThickenedTorus.isClosed_levels hs.isClosed) x
    rw [← h1] at h2
    exact h2

/-- The middle level torus `T² × {1 / 2}` alone is a geometric decomposition of the thickened
torus: it cuts it into two thickened tori. -/
theorem isGeometricDecomposition_singleton_levelTorus_half :
    IsGeometricDecomposition {thickenedTorusLevel (1 / 2)} := by
  have h := isGeometricDecomposition_levelTori (finite_singleton (1 / 2 : ℝ)) (by
    rintro t rfl
    constructor <;> norm_num)
  rwa [image_singleton] at h

/-- The family of JSJ tori of the thickened torus is empty. -/
theorem minimal_isGeometricDecomposition_thickenedTorus_iff
    (𝒯 : Set (Set ((Circle × Icc (0 : ℝ) 1) × Circle))) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  minimal_isGeometricDecomposition_prod_circle_iff ThickenedTorus.hasDiscNhds_annulus
    ThickenedTorus.isOrientableManifold 𝒯

/-- The middle level torus is a geometric decomposition of the thickened torus that is not
minimal: the torus can be left out. -/
theorem not_minimal_singleton_levelTorus_half :
    ¬ Minimal IsGeometricDecomposition {thickenedTorusLevel (1 / 2)} := by
  rw [minimal_isGeometricDecomposition_thickenedTorus_iff]
  exact singleton_ne_empty _

/-- An infinite family is not a geometric decomposition: the level tori at all levels between
`1 / 3` and `2 / 3` are disjoint incompressible two-sided tori, but there are infinitely many of
them. -/
theorem not_isGeometricDecomposition_middleLevels :
    ¬ IsGeometricDecomposition (thickenedTorusLevel '' Icc (1 / 3) (2 / 3)) := by
  intro h
  have h1 : InjOn thickenedTorusLevel (Icc (1 / 3 : ℝ) (2 / 3)) :=
    ThickenedTorus.injOn_levelTorus.mono
      (Icc_subset_Icc (by norm_num) (by norm_num))
  exact Icc_infinite (by norm_num : (1 / 3 : ℝ) < 2 / 3) (h.1.of_finite_image h1)

/-- Tori that meet do not form a geometric decomposition: the middle level torus and the torus
over the graph of `u ↦ 1 / 2 + (1 - Re u) / 8` touch along a circle. -/
theorem not_isGeometricDecomposition_levelTorus_bump :
    ¬ IsGeometricDecomposition {thickenedTorusLevel (1 / 2), thickenedTorusBump} := by
  intro h
  have h1 : Disjoint (thickenedTorusLevel (1 / 2)) thickenedTorusBump :=
    h.2.1 (mem_insert _ _) (mem_insert_of_mem _ rfl)
      ThickenedTorus.levelTorus_half_ne_graphTorus_bump
  exact ThickenedTorus.levelTorus_half_inter_graphTorus_bump_nonempty.ne_empty
    (disjoint_iff_inter_eq_empty.mp h1)

/-- The tori of a geometric decomposition lie in the interior: the boundary torus `T² × {0}` of
the thickened torus is an incompressible torus with Seifert fibred complement, but it is not
two-sided, so it is not a geometric decomposition. -/
theorem not_isGeometricDecomposition_singleton_levelTorus_zero :
    ¬ IsGeometricDecomposition {thickenedTorusLevel 0} := fun h =>
  ThickenedTorus.not_isTwoSided_levelTorus_zero (h.2.2.1 _ rfl).2.1

/-- The members have to be tori: the vertical annulus `{1} × [0, 1] × S¹` of the thickened torus
is two-sided and incompressible, and it cuts the thickened torus into a Seifert fibred piece, but
it is an annulus, not a torus, so it is not a geometric decomposition. -/
theorem not_isGeometricDecomposition_singleton_annulus :
    ¬ IsGeometricDecomposition {thickenedTorusAnnulus} ∧ IsTwoSided thickenedTorusAnnulus ∧
      IsIncompressible thickenedTorusAnnulus ∧
      ∀ x, Nonempty (SeifertFibration (connectedComponentIn thickenedTorusAnnulusᶜ x)) :=
  ⟨fun h => ThickenedTorus.isEmpty_homeomorph_verticalAnnulus.false (h.2.2.1 _ rfl).1.some,
    ThickenedTorus.isTwoSided_verticalAnnulus, ThickenedTorus.isIncompressible_verticalAnnulus,
    ThickenedTorus.nonempty_seifertFibration_compl_verticalAnnulus⟩

end ThickenedTorus

section NonExamples

/-- The torus of radius `1 / 2` in the solid torus cuts it into two Seifert fibred pieces and is
two-sided, but it is compressible, so it is not a geometric decomposition of the solid torus. -/
theorem not_isGeometricDecomposition_innerTorus :
    ¬ IsGeometricDecomposition {solidTorusInnerTorus} :=
  not_isGeometricDecomposition_of_not_isLoopIncompressible rfl InnerTorus.not_isLoopIncompressible

/-- A family of subsets of the 3-torus with an empty member is not a geometric decomposition:
the empty set is not a torus. -/
theorem not_isGeometricDecomposition_torus3_of_empty_mem
    (𝒯 : Set (Set ((Circle × Circle) × Circle))) (h : ∅ ∈ 𝒯) : ¬ IsGeometricDecomposition 𝒯 :=
  fun h' => (h'.nonempty_of_mem h).ne_empty rfl

/-- The 2-torus is not a torus of a geometric decomposition of itself: it has no bicollar
neighbourhood there. -/
theorem not_isGeometricDecomposition_torus2_of_univ_mem (𝒯 : Set (Set (Circle × Circle)))
    (h : univ ∈ 𝒯) : ¬ IsGeometricDecomposition 𝒯 := fun h' =>
  h'.ne_univ_of_mem h rfl

/-- A one-point space has no geometric decomposition: a point is neither Seifert fibred nor
hyperbolic. -/
theorem not_isGeometricDecomposition_unit (𝒯 : Set (Set Unit)) : ¬ IsGeometricDecomposition 𝒯 :=
  not_isGeometricDecomposition_of_subsingleton_connectedComponent
    (x := ()) (subsingleton_of_subsingleton)

/-- The disjoint union of the 3-torus and a point has no geometric decomposition, although one
of its two components, the 3-torus, is Seifert fibred: every piece has to be geometric. -/
theorem not_isGeometricDecomposition_torus3_sum_unit
    (𝒯 : Set (Set (((Circle × Circle) × Circle) ⊕ Unit))) : ¬ IsGeometricDecomposition 𝒯 := by
  refine not_isGeometricDecomposition_of_subsingleton_connectedComponent (x := Sum.inr ()) ?_
  intro a ha b hb
  obtain ⟨u, rfl⟩ := isClopen_range_inr.connectedComponent_subset (mem_range_self ()) ha
  obtain ⟨v, rfl⟩ := isClopen_range_inr.connectedComponent_subset (mem_range_self ()) hb
  rfl

end NonExamples

section Horotorus

open Hyperbolic Hyperbolic.UpperHalfSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A hyperbolic piece next to a cut torus. Let `X` carry a complete hyperbolic structure of
finite volume with two disjoint cusps: a closed embedding `G` of `S¹ × S¹ × [1, ∞)`, and a closed
horoball with coordinate `g` that covers a rank two cusp whose image is disjoint from that of `G`.
Let `M` be `X` with a boundary plane attached inside the first cusp: the closed half-space is
glued to `X` along the copy `cuspChart G` of the upper half-space in that cusp. Then the
horotorus of height two of the second cusp, the image of the horosphere `t = 2` of the
coordinate `g`, is by itself a geometric decomposition of `M`. The piece of a point of the
boundary plane has no Seifert fibration, and its closure contains the horotorus: it is a
hyperbolic piece, its interior being homeomorphic to `X`. The other piece is the end of the
second cusp, the product of a torus and a line. -/
theorem isGeometricDecomposition_singleton_horotorus (S : CompleteStructure X)
    (hS : S.volume < ⊤) {G : Circle × Circle × Ici (1 : ℝ) → X}
    (hG : Topology.IsClosedEmbedding G) {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    IsGeometricDecomposition ({GluedSpace.inl (cuspChart G) toHalfSpace ''
        (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))} :
          Set (Set (GluedSpace (cuspChart G) toHalfSpace))) ∧
      ∀ x ∈ TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace),
        IsEmpty (SeifertFibration (connectedComponentIn (GluedSpace.inl (cuspChart G)
          toHalfSpace '' (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x)) ∧
        GluedSpace.inl (cuspChart G) toHalfSpace ''
            (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})) ⊆
          closure (connectedComponentIn (GluedSpace.inl (cuspChart G) toHalfSpace ''
            (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x) := by
  have := S.t2Space
  refine ⟨⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, fun x hx => ?_⟩,
    fun x hx => ⟨isEmpty_seifertFibration_connectedComponentIn_compl_horotorus S hG hg hdisj hx,
      horotorus_subset_closure_connectedComponentIn S hG hg hdisj hx⟩⟩
  · rintro T rfl
    exact ⟨nonempty_homeomorph_horotorus S hG hg, isTwoSided_horotorus S hG hg,
      isIncompressible_horotorus S hG hg hdisj⟩
  · rw [sUnion_singleton] at hx ⊢
    refine (nonempty_seifertFibration_or_exists_completeStructure_horotorus S hG hg hdisj
      hx).imp id ?_
    rintro ⟨S', hS'⟩
    exact ⟨S', Or.inl (hS' ▸ hS)⟩

/-- A cusped hyperbolic manifold of finite volume with a boundary plane attached in a cusp is
geometric: the empty family is a geometric decomposition, and it is the only minimal one, so the
horotorus of another cusp is a geometric decomposition that is not minimal. -/
theorem minimal_isGeometricDecomposition_glued_halfSpace_iff (S : CompleteStructure X)
    (hS : S.volume < ⊤) {G : Circle × Circle × Ici (1 : ℝ) → X}
    (hG : Topology.IsClosedEmbedding G)
    (𝒯 : Set (Set (GluedSpace (cuspChart G) toHalfSpace))) :
    Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  have := S.t2Space
  have ha := isOpenEmbedding_cuspChart S hG
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha isOpenEmbedding_toHalfSpace
  have : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have : ConnectedSpace (GluedSpace (cuspChart G) toHalfSpace) :=
    GluedSpace.connectedSpace_of_nonempty
  have e : ↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace))ᶜ ≃ₜ X :=
    (hinl.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (compl_boundary_glued_halfSpace ha S.boundary_eq_empty).symm)).symm
  exact minimal_iff_eq_empty (isGeometricDecomposition_empty_of_hyperbolic_compl
    (S.transport e) (by rw [S.transport_volume]; exact hS))

/-- There is a geometric decomposition with a hyperbolic piece next to a cut torus: a connected
Hausdorff space `M` and a torus `T` in `M` such that `T` alone is a geometric decomposition of
`M`, not a minimal one, and a component of the complement of `T` whose closure contains `T` has
no Seifert fibration. The space is the orbit space of the congruence subgroup of level `2 + i` of
the Picard group with a boundary plane attached in one cusp, and `T` is a horotorus of another
cusp. -/
theorem exists_isGeometricDecomposition_singleton_not_seifertFibration :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : Set M), T2Space M ∧ ConnectedSpace M ∧
      IsGeometricDecomposition {T} ∧ ¬ Minimal IsGeometricDecomposition {T} ∧
      ∃ x ∉ T, IsEmpty (SeifertFibration (connectedComponentIn Tᶜ x)) ∧
        T ⊆ closure (connectedComponentIn Tᶜ x) := by
  obtain ⟨G, g, hG, hg, hdisj⟩ := Picard.exists_isClosedEmbedding_isCuspHoroball_disjoint
  have hS : picardModel.volume < ⊤ :=
    lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top
  have := picardModel.t2Space
  have ha := isOpenEmbedding_cuspChart picardModel hG
  have : ConnectedSpace (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) :=
    picardModel.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  obtain ⟨h1, h2⟩ := isGeometricDecomposition_singleton_horotorus picardModel hS hG hg hdisj
  obtain ⟨x, hx⟩ := boundary_glued_halfSpace_nonempty picardModel hG
  refine ⟨GluedSpace (cuspChart G) toHalfSpace, inferInstance, _,
    t2Space_glued_halfSpace ha (exists_nhds_forall_cuspChart_notMem hG),
    GluedSpace.connectedSpace_of_nonempty, h1, fun hmin => ?_, x, fun hxT => ?_, h2 x hx⟩
  · exact singleton_ne_empty _
      ((minimal_isGeometricDecomposition_glued_halfSpace_iff picardModel hS hG _).1 hmin)
  · obtain ⟨y, -, hy⟩ := hxT
    have h3 : x ∈ range (GluedSpace.inl (cuspChart G) toHalfSpace) := ⟨y, hy⟩
    rw [← compl_boundary_glued_halfSpace ha picardModel.boundary_eq_empty] at h3
    exact h3 hx

/-- The finite volume of a hyperbolic piece at work: there is a connected Hausdorff space that is
not compact and has no Seifert fibration in which the empty family is a geometric decomposition.
The whole space is a hyperbolic piece, and it is one only because the complete hyperbolic
structure of its interior has finite volume. The space is the orbit space of the congruence
subgroup of level `2 + i` of the Picard group with a boundary plane attached in one cusp. -/
theorem exists_isGeometricDecomposition_empty_not_compactSpace :
    ∃ (M : Type) (_ : TopologicalSpace M), T2Space M ∧ ConnectedSpace M ∧ ¬ CompactSpace M ∧
      IsEmpty (SeifertFibration M) ∧ IsGeometricDecomposition (∅ : Set (Set M)) := by
  obtain ⟨G, -, hG, -, -⟩ := Picard.exists_isClosedEmbedding_isCuspHoroball_disjoint
  have hS : picardModel.volume < ⊤ :=
    lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top
  have := picardModel.t2Space
  have ha := isOpenEmbedding_cuspChart picardModel hG
  have hX := picardModel.boundary_eq_empty
  have : ConnectedSpace (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) :=
    picardModel.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  obtain ⟨e₀⟩ := nonempty_homeomorph_boundary_halfSpace
  have e : ↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) ≃ₜ ℂ :=
    (Homeomorph.setCongr (boundary_glued_halfSpace ha hX)).trans
      (((GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha
        isOpenEmbedding_toHalfSpace).isEmbedding.homeomorphImage _).symm.trans e₀)
  exact ⟨GluedSpace (cuspChart G) toHalfSpace, inferInstance,
    t2Space_glued_halfSpace ha (exists_nhds_forall_cuspChart_notMem hG),
    GluedSpace.connectedSpace_of_nonempty, not_compactSpace_glued_halfSpace ha hX,
    isEmpty_seifertFibration_of_homeomorph_boundary e,
    ((minimal_isGeometricDecomposition_glued_halfSpace_iff picardModel hS hG ∅).2 rfl).prop⟩

/-- A torus between two hyperbolic pieces. There is a connected Hausdorff space with a torus `T`
in it such that `{T}` is a geometric decomposition, the complement of `T` has exactly two
components, neither of the two has a Seifert fibration, and the part of each off the boundary
carries a complete hyperbolic structure of finite volume. The space is the double of a cusped
orbit space with a boundary plane: two copies of the orbit space of the congruence subgroup of
level `2 + i` of the Picard group, each with a boundary plane attached in one cusp, are glued
along the end of another cusp with the heights reversed, and `T` is the horotorus in the middle
of the tube that joins them. -/
theorem exists_isGeometricDecomposition_singleton_two_hyperbolic_pieces :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : Set M), T2Space M ∧ ConnectedSpace M ∧
      IsGeometricDecomposition {T} ∧
      (∀ x ∉ T, IsEmpty (SeifertFibration (connectedComponentIn Tᶜ x))) ∧
      (∀ x ∉ T, ∃ S : CompleteStructure
          ↥(connectedComponentIn Tᶜ x \ TopManifold.boundary 3 M), S.volume < ⊤) ∧
      ∃ x y, x ∉ T ∧ y ∉ T ∧
        Disjoint (connectedComponentIn Tᶜ x) (connectedComponentIn Tᶜ y) ∧
        Tᶜ = connectedComponentIn Tᶜ x ∪ connectedComponentIn Tᶜ y := by
  obtain ⟨G, g, hG, hg, hdisj⟩ := Picard.exists_isClosedEmbedding_isCuspHoroball_disjoint
  have hS : picardModel.volume < ⊤ :=
    lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top
  have := picardModel.t2Space
  obtain ⟨M, _, T, hT2, hc, hT, hts, hinc, hSF, hhyp, hxy⟩ :=
    exists_torus_double_horotorus picardModel hG hg hdisj hS
  refine ⟨M, inferInstance, T, hT2, hc, ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_,
    fun x hx => Or.inr ?_⟩, hSF, hhyp, hxy⟩
  · rintro _ rfl
    exact ⟨hT, hts, hinc⟩
  · rw [sUnion_singleton] at hx ⊢
    obtain ⟨S', hS'⟩ := hhyp x hx
    exact ⟨S', Or.inl hS'⟩

end Horotorus

end Manifold3
