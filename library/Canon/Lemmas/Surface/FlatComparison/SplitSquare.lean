/-
A smooth ideal square is diffeomorphic to a smooth ideal triangle without the midpoint of a side.
-/
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealTriangulation.SplitTriangle
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# A smooth ideal square is a smooth triangle without a point of a side

Two smooth ideal triangulations with the same labelling of the sides are triangulations of
diffeomorphic surfaces: each surface is diffeomorphic to the glued space of the triangles, by a
diffeomorphism that carries the sides of the triangles to the sides of the faces
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_faceMap`).  For an
ideal square, two triangles glued along one side of each, one such surface is a smooth ideal
triangle without the midpoint of a side, cut into its two halves
(`Surface.splitTriangulation`).  So every smooth ideal square is diffeomorphic to it, and the
four sides of the square go to the two halves of the cut side and to the two other sides of the
triangle.

## Main statements

* `Surface.IdealRealization.exists_diffeomorph_of_eq`: the glued spaces of two equal labellings
  are the same surface.
* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_of_side_eq`: two smooth ideal
  triangulations with the same labelling are related by an orientation-preserving
  diffeomorphism which matches the sides of their faces point by point.
* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_splitDomain`: a smooth ideal square
  is diffeomorphic to a smooth ideal triangle without the midpoint of its side `0`, the sides of
  its two faces going to the sides of the two halves.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

noncomputable section

namespace Surface

variable {F E : Type*}

/-- The glued spaces of the triangles of two equal labellings of the sides are the same smooth
oriented surface: the identity is an orientation-preserving diffeomorphism. -/
theorem IdealRealization.exists_diffeomorph_of_eq {side side' : F → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] [hs' : Fact (SideLeTwo side')] (h : side = side') :
    ∃ Ψ : IdealRealization side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ IdealRealization side',
      (IdealRealization.orientation (side := side)).Preserves
        (IdealRealization.orientation (side := side')) Ψ ∧
      ∀ f x, Ψ (IdealRealization.mk side f x) = IdealRealization.mk side' f x := by
  subst h
  exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
    fun _ _ => rfl⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}

/-- **Smooth ideal triangulations with the same labelling.**  Two smooth ideal triangulations
with the same labelling of the sides of their faces by edges are related by an
orientation-preserving diffeomorphism of the surfaces which sends every point of a side of a
face of the first one to the point of the same side of the same face of the second one with the
same barycentric coordinates. -/
theorem IsSmooth.exists_diffeomorph_of_side_eq {lam : IdealTriangulation S F E}
    {lam' : IdealTriangulation S' F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o') (hside : lam.side = lam'.side) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧
      ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        Φ (lam.faceMap f x) = lam'.faceMap f x := by
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  have hs' : Fact (SideLeTwo lam'.side) := ⟨lam'.side_le_two⟩
  obtain ⟨Θ, hΘ, hκ⟩ := h.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Θ', hΘ', hκ'⟩ := h'.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Ψ, hΨ, hΨmk⟩ := IdealRealization.exists_diffeomorph_of_eq hside
  refine ⟨Θ.symm.trans (Ψ.trans Θ'),
    hΘ.diffeomorph_symm.diffeomorph_trans (hΨ.diffeomorph_trans hΘ'), fun f k x hx => ?_⟩
  obtain ⟨κ, hκ1, hκ2⟩ := hκ f
  obtain ⟨κ', hκ1', hκ2'⟩ := hκ' f
  have e1 : Θ (IdealRealization.mk lam.side f x) = lam.faceMap f x := by
    rw [hκ1, hκ2 k x hx]
  have e2 : Θ' (IdealRealization.mk lam'.side f x) = lam'.faceMap f x := by
    rw [hκ1', hκ2' k x hx]
  show Θ' (Ψ (Θ.symm (lam.faceMap f x))) = lam'.faceMap f x
  rw [← e1, Θ.symm_apply_apply, hΨmk, e2]

/-- **A smooth ideal square is a smooth ideal triangle without the midpoint of a side.**  Let
`lam` be a smooth ideal triangulation of an oriented surface with exactly two faces, glued along
the side `k₁` of `f₁` and the side `k₂` of `f₂` only, and let `e` be a parametrisation of an
oriented surface `D` by the ideal triangle which is a smooth positive face.  Then there is an
orientation-preserving diffeomorphism from the surface of `lam` onto `D` without the image of
the midpoint of the side `0`, which sends every point of a side of a face of `lam` to the point
of the same side of the corresponding half of the triangle with the same barycentric
coordinates. -/
theorem IsSmooth.exists_diffeomorph_splitDomain {lam : IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hsq : IsSquareTable lam.side f₁ k₁ f₂ k₂) (e : idealTriangle ≃ₜ S')
    {hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2} (he : IsPositiveFace o' hdim e) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ splitDomain e,
      o.Preserves (o'.restrictOpens (splitDomain e)) Φ ∧
      ∀ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        Φ (lam.faceMap f x) = (splitTriangulation e hsq).faceMap f x :=
  h.exists_diffeomorph_of_side_eq (isSmooth_splitTriangulation e hsq he) rfl

end IdealTriangulation

end Surface
