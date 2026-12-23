import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.QuantumTrace.Components.Smooth

/-!
# The flat model of a smoothly triangulated surface, in the universe of the surface

A smooth ideal triangulation of an oriented surface identifies the surface with the space
obtained by gluing its triangles affinely
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_faceMap`).  The glued
space lives in the universe of the index type of the faces.  The faces are finitely many, so
they can be indexed by a type in any universe; this file states the comparison for an index
type in the universe of the surface, which is what a family of maps defined on the surfaces of
one universe, such as a quantum trace family, needs.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_equiv`: for a smooth
  ideal triangulation `lam` of a surface `S : Type u` there are a type `Fm : Type u`, a
  bijection `φ` of `Fm` with the faces of `lam`, and an orientation-preserving diffeomorphism
  from the glued space of the triangles indexed by `Fm` onto `S` which carries every triangle
  onto the corresponding face, through a homeomorphism of the ideal triangle that fixes the
  three sides pointwise.
-/

open scoped Manifold ContDiff

universe u v t

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E}

/-- **A smoothly triangulated surface is the glued space of its triangles, indexed in the
universe of the surface.**  For a smooth ideal triangulation `lam` of an oriented surface
`S : Type u` there are a type `Fm : Type u` with a bijection `φ` onto the faces of `lam`, and a
diffeomorphism `Θ` from the space obtained by gluing affinely triangles indexed by `Fm`, the
side `k` of the triangle `f` being labelled by the edge of the side `k` of the face `φ f`, onto
`S`; it preserves the orientations, and on the triangle `f` it is the characteristic map of the
face `φ f` composed with a homeomorphism of the ideal triangle which fixes the three sides
pointwise. -/
theorem IsSmooth.exists_diffeomorph_idealRealization_equiv (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (Fm : Type u) (φ : Fm ≃ F) (_ : Fact (SideLeTwo fun (f : Fm) k => lam.side (φ f) k))
      (Θ : IdealRealization (fun (f : Fm) k => lam.side (φ f) k) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S),
      (IdealRealization.orientation (side := fun (f : Fm) k => lam.side (φ f) k)).Preserves o
          Θ ∧
        ∀ f : Fm, ∃ κ : idealTriangle ≃ₜ idealTriangle,
          (∀ x, Θ (IdealRealization.mk (fun (f : Fm) k => lam.side (φ f) k) f x) =
            lam.faceMap (φ f) (κ x)) ∧
          ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → κ x = x := by
  have := lam.finite_faces
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  let φ : ULift.{u} (Fin n) ≃ F := Equiv.ulift.trans e.symm
  have h₁ : (lam.reindexBoth φ (Equiv.refl E)).IsSmooth (𝓡∂ 2) o :=
    h.reindexBoth φ (Equiv.refl E)
  have hs : Fact (SideLeTwo (lam.reindexBoth φ (Equiv.refl E)).side) :=
    ⟨(lam.reindexBoth φ (Equiv.refl E)).side_le_two⟩
  obtain ⟨Θ, hΘ, hκ⟩ := h₁.exists_diffeomorph_idealRealization_faceMap
  exact ⟨ULift.{u} (Fin n), φ, hs, Θ, hΘ, hκ⟩

end IdealTriangulation

end Surface
