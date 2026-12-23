/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SummandFamily
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces

/-!
# The cut of a disjoint union of triangles into its faces

Let `Δ` be a smooth ideal triangulation of the oriented surface `S` in which no two sides of the
faces carry the same label: every edge is a boundary edge and `S` is the disjoint union of its
faces.  Read on a smooth triangle `D`, every face is a summand of `S` (`Skein.IsSummand`): its
characteristic map has a smooth left inverse, the map `S → D` that folds all the faces onto the
triangle.  So the stated skein module of `S` maps to the tensor power, over the faces, of the
stated skein module of the triangle, by taking the part of a stated tangle in each face; no
tangle has to be moved, and the family of the parts is the only lift of the tangle to the faces.

## Main statements

* `Surface.IdealTriangulation.exists_forall_faceMap_eq_of_injective`: the fold map.
* `Surface.IdealTriangulation.IsFaceMapFamily.isSummand_of_injective`: the faces are summands.
* `Skein.exists_linearMap_faceCut_of_injective`: the linear map that sends the class of every
  stated tangle to the sum over its lifts to the faces, which has one term.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u

noncomputable section

namespace Surface.IdealTriangulation

variable {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] {F E : Type*}
  {T : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S}

/-- **The fold map.**  When no two sides of the faces carry the same label, there is a map from
the surface to a triangle which sends every point of every face to the point of the triangle
with the same barycentric coordinates. -/
theorem exists_forall_faceMap_eq_of_injective (T : IdealTriangulation S F E)
    (τ : IdealTriangulation D Unit (Fin 3))
    (hinj : Injective fun p : F × Fin 3 => T.side p.1 p.2) :
    ∃ c : S → D, ∀ (f : F) (x : idealTriangle), c (T.faceMap f x) = τ.faceMap () x := by
  choose g y hy using T.exists_faceMap_eq
  refine ⟨fun s => τ.faceMap () (y s), fun f x => ?_⟩
  change τ.faceMap () (y (T.faceMap f x)) = τ.faceMap () x
  rw [((faceMap_eq_faceMap_iff_of_injective hinj).1 (hy (T.faceMap f x))).2]

/-- The range of the characteristic map of a face, read on a triangle, is the face. -/
theorem IsFaceMapFamily.range_eq (hχ : T.IsFaceMapFamily τ χ) (f : F) :
    range (χ f) = T.faceSet f := by
  ext s
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
    exact ⟨x, (hχ f x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨τ.faceMap () x, hχ f x⟩

/-- When no two sides of the faces carry the same label, the characteristic maps of two
different faces, read on a triangle, have disjoint ranges. -/
theorem IsFaceMapFamily.disjoint_range_of_injective (hχ : T.IsFaceMapFamily τ χ)
    (hinj : Injective fun p : F × Fin 3 => T.side p.1 p.2) {f g : F} (hfg : f ≠ g) :
    Disjoint (range (χ f)) (range (χ g)) := by
  rw [hχ.range_eq, hχ.range_eq, disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hfg ((faceMap_eq_faceMap_iff_of_injective hinj).1 hy).1.symm

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}

/-- **The faces of a disjoint union of triangles are summands.**  For a smooth ideal
triangulation in which no two sides of the faces carry the same label, the characteristic map
of every face, read on a smooth triangle, is the inclusion of a summand of the surface; the
fold map is its retraction. -/
theorem IsFaceMapFamily.isSummand_of_injective (hχ : T.IsFaceMapFamily τ χ)
    (hT : T.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hinj : Injective fun p : F × Fin 3 => T.side p.1 p.2) {c : S → D}
    (hc : ∀ (f : F) (x : idealTriangle), c (T.faceMap f x) = τ.faceMap () x) (f : F) :
    Skein.IsSummand o' o (χ f) c where
  contMDiff := hχ.contMDiff hτ hT f
  contMDiff_retraction := hT.contMDiff_of_forall_faceMap hτ hinj (fun _ => ()) hc
  leftInverse x := by
    obtain ⟨y, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective x
    rw [hχ f y, hc]
  isClopen_range := by
    rw [hχ.range_eq]
    exact ⟨isClosed_faceSet_of_injective hinj f, isOpen_faceSet_of_injective hinj f⟩
  preserves := hχ.preserves hτ hT f
  boundary x hx := by
    obtain ⟨k, y, hy, rfl⟩ := (mem_boundary_unit_iff τ).1 hx
    exact (hχ.mem_boundary_iff_isBoundaryEdge f hy).2 (isBoundaryEdge_of_injective hinj _)

end Surface.IdealTriangulation

namespace Skein

open Surface.IdealTriangulation

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  {Δ : Surface.IdealTriangulation S F E} {τ : Surface.IdealTriangulation D Unit (Fin 3)}
  {χ : F → D → S}

/-- **The cut of a disjoint union of triangles into its faces.**  Let `Δ` be a smooth ideal
triangulation in which no two sides of the faces carry the same label, its faces being read on a
smooth triangle through their characteristic maps `χ f`.  Then there is a linear map from the
stated skein module of the surface to the tensor power, over the faces, of the stated skein
module of the triangle which sends the class of every stated tangle to the sum, over its lifts
to the faces, of the tensor product of the classes of the pieces.  The tangle has one lift, the
family of its parts in the faces, and no tangle has to be moved: there is no interior edge. -/
theorem exists_linearMap_faceCut_of_injective (hΔ : Δ.IsSmooth (𝓡∂ 2) o)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hinj : Injective fun p : F × Fin 3 => Δ.side p.1 p.2)
    (hχ : Δ.IsFaceMapFamily τ χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o' R r,
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ρ (StatedSkein.mk o R r K) =
        ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
          PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨c, hc⟩ := exists_forall_faceMap_eq_of_injective Δ τ hinj
  have h := fun f => hχ.isSummand_of_injective hΔ hτ hinj hc f
  have hcover : ∀ x, ∃ f, x ∈ range (χ f) := fun x => by
    obtain ⟨f, y, rfl⟩ := Δ.exists_faceMap_eq x
    exact ⟨f, τ.faceMap () y, hχ f y⟩
  have hdisj : ∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g)) := fun f g hfg =>
    hχ.disjoint_range_of_injective hinj hfg
  obtain ⟨ρ, hρ⟩ := StatedSkein.exists_linearMap_tprod_boundaryPart o o' R r h hcover hdisj
  refine ⟨ρ, fun K => ?_⟩
  rw [hρ, IsTriangularDecomposition.lifts_eq_singleton_boundaryPart h hdisj K,
    finsum_mem_singleton]

end Skein
