/-
The collapse map of a two-sided boundary-incompressible surface.
-/
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.BoundaryPush
import Canon.Lemmas.Manifold3.CollapseMap
import Canon.Lemmas.TopManifold.SubmanifoldPathConnected

/-!
# The collapse map of a two-sided surface

Let `M` be a compact 3-manifold in which every path between two points of the boundary is
homotopic, with fixed end points, to a path in the boundary, and let `S` be a properly embedded
two-sided boundary-incompressible surface of `M`.  The component `S₀` of `S` through a boundary
point `x₀` meets the boundary of `M` in a single component `C` of the boundary of `S`
(`Manifold3.image_pathComponent_inter_boundary`).  If `C` does not separate the boundary of `M`,
the map `M → S¹` that wraps a bicollar of `S₀` once around the circle and collapses its
complement to a point has no continuous logarithm, although it is constant on `C`
(`Manifold3.exists_map_circle_of_isTwoSided`).

In a solid torus such a map cannot exist when `C` is not null-homologous; this is how the
boundary slopes of the unknot are found.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **Boundary circles of a boundary-incompressible surface.**  Let `S` be a properly embedded
boundary-incompressible surface of the Hausdorff space `M`, and suppose that every path of `M`
between points of the boundary can be pushed into the boundary.  Then the part in the boundary of
`M` of the component of `S` through a boundary point `x₀` is the component of `x₀` in the
boundary of `S`: that component of `S` has a single boundary circle. -/
theorem image_pathComponent_inter_boundary [T2Space M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSb : IsBoundaryIncompressible S)
    (hP : ∀ x y : M, x ∈ TopManifold.boundary 3 M → y ∈ TopManifold.boundary 3 M →
      ∀ α : Path x y, ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 M ∧ α.Homotopic β)
    (x₀ : S) (hx₀ : (x₀ : M) ∈ TopManifold.boundary 3 M) :
    Subtype.val '' pathComponent x₀ ∩ TopManifold.boundary 3 M =
      connectedComponentIn (S ∩ TopManifold.boundary 3 M) x₀ := by
  have : LocallyPathConnectedSpace ↥S := hS.locallyPathConnectedSpace
  have hx₀m : (x₀ : M) ∈ S ∩ TopManifold.boundary 3 M := ⟨x₀.2, hx₀⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨y, hy, rfl⟩, hyB⟩
    exact mem_connectedComponentIn_boundary_of_joined hS hSb hP hx₀ hyB hy
  · intro y hy
    have hyS : y ∈ S ∩ TopManifold.boundary 3 M := connectedComponentIn_subset _ _ hy
    refine ⟨?_, hyS.2⟩
    have hCS : connectedComponentIn (S ∩ TopManifold.boundary 3 M) (x₀ : M) ⊆ S :=
      (connectedComponentIn_subset _ _).trans inter_subset_left
    have hpre : IsPreconnected (Subtype.val ⁻¹'
        connectedComponentIn (S ∩ TopManifold.boundary 3 M) (x₀ : M) : Set ↥S) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hCS]
      exact isPreconnected_connectedComponentIn
    have hmem : x₀ ∈ (Subtype.val ⁻¹'
        connectedComponentIn (S ∩ TopManifold.boundary 3 M) (x₀ : M) : Set ↥S) :=
      mem_connectedComponentIn hx₀m
    have hsub := hpre.subset_connectedComponent hmem
    rw [← pathComponent_eq_connectedComponent] at hsub
    exact ⟨⟨y, hyS.1⟩, hsub hy, rfl⟩

/-- **The collapse map of a two-sided surface with connected boundary complement.**  Let `S` be a
properly embedded two-sided boundary-incompressible surface of a compact 3-manifold `M` in which
every path between points of the boundary can be pushed into the boundary, and let `C` be a
component of the boundary of `S` whose complement in the boundary of `M` is connected.  Then
there is a map from `M` to the circle that is constant on `C` and has no continuous logarithm:
the map that collapses the complement of a bicollar of the component of `S` through `C`. -/
theorem exists_map_circle_of_isTwoSided [T2Space M] [CompactSpace M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h2 : IsTwoSided S)
    (hSb : IsBoundaryIncompressible S)
    (hP : ∀ x y : M, x ∈ TopManifold.boundary 3 M → y ∈ TopManifold.boundary 3 M →
      ∀ α : Path x y, ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 M ∧ α.Homotopic β)
    (x₀ : M) (hx₀ : x₀ ∈ S ∩ TopManifold.boundary 3 M)
    (hpre : IsPreconnected (TopManifold.boundary 3 M \
      connectedComponentIn (S ∩ TopManifold.boundary 3 M) x₀)) :
    ∃ f : C(M, Circle),
      (∀ x ∈ connectedComponentIn (S ∩ TopManifold.boundary 3 M) x₀, f x = Circle.exp Real.pi) ∧
      ¬ ∃ F : C(M, ℝ), ∀ y, f y = Circle.exp (F y) := by
  have : LocallyPathConnectedSpace ↥S := hS.locallyPathConnectedSpace
  obtain ⟨h, hh, h0, hn, hB⟩ := h2
  set x₀' : S := ⟨x₀, hx₀.1⟩ with hx₀'
  -- the component of `S` through `x₀`
  set S₀ : Set M := Subtype.val '' pathComponent x₀' with hS₀
  have hS₀S : S₀ ⊆ S := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hkey : S₀ ∩ TopManifold.boundary 3 M =
      connectedComponentIn (S ∩ TopManifold.boundary 3 M) x₀ :=
    image_pathComponent_inter_boundary hS hSb hP x₀' hx₀.2
  have hclosed : IsClosed S₀ := by
    refine hS.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
    rw [pathComponent_eq_connectedComponent]
    exact isClosed_connectedComponent
  have hopen : IsOpen (pathComponent x₀') := IsOpen.pathComponent x₀'
  -- the bicollar of `S`, restricted to the component
  have hemb : IsEmbedding (fun p : ↥S₀ × Icc (-1 : ℝ) 1 => h (Set.inclusion hS₀S p.1, p.2)) :=
    hh.comp ((IsEmbedding.inclusion hS₀S).prodMap IsEmbedding.id)
  have hnhds : range (fun p : ↥S₀ × Icc (-1 : ℝ) 1 => h (Set.inclusion hS₀S p.1, p.2)) ∈
      𝓝ˢ S₀ := by
    obtain ⟨U, hU, hUeq⟩ := hh.isInducing.isOpen_iff.1
      (hopen.prod (isOpen_univ : IsOpen (univ : Set (Icc (-1 : ℝ) 1))))
    rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨y, hy, rfl⟩
    have hyU : (y : M) ∈ U := by
      have h1 : (y, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈ h ⁻¹' U := by
        rw [hUeq]
        exact ⟨hy, mem_univ _⟩
      have h2 : h (y, ⟨0, by norm_num⟩) = y := h0 y _ rfl
      rw [← h2]
      exact h1
    have hrange : range h ∈ 𝓝 (y : M) := mem_nhdsSet_iff_forall.1 hn y y.2
    refine Filter.mem_of_superset (Filter.inter_mem hrange (hU.mem_nhds hyU)) ?_
    rintro _ ⟨⟨p, rfl⟩, hpU⟩
    have hp : p ∈ h ⁻¹' U := hpU
    rw [hUeq] at hp
    exact ⟨(⟨(p.1 : M), p.1, hp.1, rfl⟩, p.2), rfl⟩
  have hx₀S₀ : x₀ ∈ S₀ := ⟨x₀', mem_pathComponent_self x₀', rfl⟩
  -- the fibre of the bicollar over a boundary point lies in the boundary
  have hends : ∀ t : Icc (-1 : ℝ) 1, h (x₀', t) ∈ TopManifold.boundary 3 M := by
    intro t
    have h1 : h (x₀', t) ∈ h '' {p | (p.1 : M) ∈ TopManifold.boundary 3 M} :=
      ⟨(x₀', t), hx₀.2, rfl⟩
    rw [hB] at h1
    exact h1.2
  have hdiff : TopManifold.boundary 3 M \ S₀ = TopManifold.boundary 3 M \
      connectedComponentIn (S ∩ TopManifold.boundary 3 M) x₀ := by
    rw [← hkey]
    ext z
    simp only [mem_sdiff, mem_inter_iff, not_and]
    exact ⟨fun hz => ⟨hz.1, fun hzS _ => hz.2 hzS⟩, fun hz => ⟨hz.1, fun hzS => hz.2 hzS hz.1⟩⟩
  obtain ⟨f, hf, hno⟩ := exists_map_circle_of_bicollar (B := TopManifold.boundary 3 M)
    hclosed.isCompact (fun p : ↥S₀ × Icc (-1 : ℝ) 1 => h (Set.inclusion hS₀S p.1, p.2)) hemb
    (fun x t ht => h0 _ t ht) hnhds (by rw [hdiff]; exact hpre) ⟨x₀, hx₀S₀⟩ (hends _) (hends _)
  refine ⟨f, fun x hx => hf x ?_, hno⟩
  rw [← hkey] at hx
  exact hx.1

end Manifold3
