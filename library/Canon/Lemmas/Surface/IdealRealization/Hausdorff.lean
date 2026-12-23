/-
A surface with an ideal triangulation is a Hausdorff space, and second countable.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Surfaces with an ideal triangulation are Hausdorff and second countable

A space with an ideal triangulation is the image of the disjoint union of finitely many ideal
triangles under the characteristic maps of the faces.  These are closed maps with finite fibres
(`Surface.IdealTriangulation.isClosedMap_faceMap`), so the space is a Hausdorff space; and a
continuous image of a second countable space which has charts in the half-plane is second
countable.

## Main results

* `Surface.IdealTriangulation.isClosedMap_sigma_faceMap`: the characteristic maps of the faces,
  taken together on the disjoint union of the triangles, form a closed map.
* `Surface.IdealTriangulation.t2Space`: a space with an ideal triangulation is a Hausdorff space.
* `Surface.IdealTriangulation.secondCountableTopology`: it is second countable when it is charted
  over the half-plane.
-/

open Topology Set

namespace Surface

variable {F E : Type*}

/-- A closed surjection with finite fibres from a Hausdorff space has a Hausdorff image. -/
theorem t2Space_of_isClosedMap_of_finite_fibre {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space X] {q : X → M} (hs : Function.Surjective q)
    (hc : IsClosedMap q) (hf : ∀ z, (q ⁻¹' {z}).Finite) : T2Space M := by
  refine ⟨fun z z' hzz' => ?_⟩
  have hd : Disjoint (q ⁻¹' {z}) (q ⁻¹' {z'}) :=
    Set.disjoint_left.2 fun x hx hx' => hzz' (hx.symm.trans hx')
  obtain ⟨U, U', hU, hU', hzU, hzU', hUU'⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hf z).isCompact (hf z').isCompact hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' U'ᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hU'.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (hzU rfl)
  · rintro ⟨x, hx, rfl⟩
    exact hx (hzU' rfl)
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, rfl⟩ := hs y
    have h1 : x ∈ U := by
      by_contra h
      exact hy ⟨x, h, rfl⟩
    have h2 : x ∈ U' := by
      by_contra h
      exact hy' ⟨x, h, rfl⟩
    exact Set.disjoint_left.1 hUU' h1 h2

/-- A space with charts in a second countable model which is a continuous image of a second
countable space is second countable. -/
theorem secondCountableTopology_of_surjective {X H M : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace H] [SecondCountableTopology H]
    [TopologicalSpace M] [ChartedSpace H M] {q : X → M} (hq : Continuous q)
    (hs : Function.Surjective q) : SecondCountableTopology M := by
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : M => q ⁻¹' (chartAt H y).source) fun y => (chartAt H y).open_source.preimage hq
  refine ChartedSpace.secondCountable_of_countable_cover H (s := T) ?_ hT
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := hs y
  have hx : x ∈ ⋃ y : M, q ⁻¹' (chartAt H y).source :=
    Set.mem_iUnion.2 ⟨q x, mem_chart_source H (q x)⟩
  rw [← hTU] at hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
  exact Set.mem_iUnion₂.2 ⟨y, hy, hxy⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic maps of the faces, taken together, map the disjoint union of the
triangles continuously to the space. -/
theorem continuous_sigma_faceMap :
    Continuous fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2 :=
  T.toHomeomorph.continuous.comp (IdealRealization.isQuotientMap_mk (side := T.side)).continuous

/-- Every point of a space with an ideal triangulation lies in a face. -/
theorem surjective_sigma_faceMap :
    Function.Surjective fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2 :=
  T.toHomeomorph.surjective.comp (IdealRealization.isQuotientMap_mk (side := T.side)).surjective

/-- The characteristic maps of the faces, taken together on the disjoint union of the triangles,
form a closed map. -/
theorem isClosedMap_sigma_faceMap :
    IsClosedMap fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2 := by
  have := T.finite_faces
  intro C hC
  have e : (fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2) '' C =
      ⋃ f : F, T.faceMap f ''
        ((fun x : idealTriangle => (⟨f, x⟩ : (_ : F) × idealTriangle)) ⁻¹' C) := by
    ext s
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨f, x⟩, hp, rfl⟩
      exact ⟨f, x, hp, rfl⟩
    · rintro ⟨f, x, hp, rfl⟩
      exact ⟨⟨f, x⟩, hp, rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun f =>
    T.isClosedMap_faceMap f _ (hC.preimage (continuous_sigmaMk (i := f)))

/-- Every point of a space with an ideal triangulation has finitely many preimages in the
disjoint union of the triangles. -/
theorem finite_preimage_sigma_faceMap (s : S) :
    ((fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2) ⁻¹' {s}).Finite := by
  have := T.finite_faces
  refine (Set.finite_iUnion fun f : F =>
    (T.finite_preimage_faceMap f s).image (Sigma.mk f)).subset ?_
  rintro ⟨f, x⟩ hp
  exact Set.mem_iUnion.2 ⟨f, x, hp, rfl⟩

/-- A space with an ideal triangulation is a Hausdorff space. -/
theorem t2Space (T : IdealTriangulation S F E) : T2Space S :=
  t2Space_of_isClosedMap_of_finite_fibre T.surjective_sigma_faceMap T.isClosedMap_sigma_faceMap
    T.finite_preimage_sigma_faceMap

/-- A space charted over the half-plane which has an ideal triangulation is second countable. -/
theorem secondCountableTopology [ChartedSpace (EuclideanHalfSpace 2) S]
    (T : IdealTriangulation S F E) : SecondCountableTopology S := by
  have := T.finite_faces
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact secondCountableTopology_of_surjective (H := EuclideanHalfSpace 2)
    T.continuous_sigma_faceMap T.surjective_sigma_faceMap

end IdealTriangulation

end Surface
