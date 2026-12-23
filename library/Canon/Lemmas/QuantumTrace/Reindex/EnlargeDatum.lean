/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.Reindex.EnlargeHomotopy
import Canon.Lemmas.Skein.StripGluing

/-!
# Face-homotopic triangulations with one more triangle

Let `lam` and `lam'` be smooth ideal triangulations of an oriented surface which are
face-homotopic, for a bijection `τ` of their faces and rotations `r`, and whose sides correspond
through a bijection `σ` of their edges.  A boundary side of `lam` and the corresponding side of
`lam'` then cover the same boundary arc, so a triangle can be glued to both, and the two
triangulations of the enlarged surface are again smooth and face-homotopic.

## Main statements

* `Surface.IdealTriangulation.IsFaceHomotopic.edgeSet_eq`: corresponding boundary sides of
  face-homotopic triangulations cover the same arc.
* `Surface.IdealTriangulation.IsFaceHomotopic.exists_enlarge`: the enlarged second
  triangulation exists, is smooth and is face-homotopic to the first triangulation with one more
  triangle, when the first triangulation is flat.
-/

open Set Topology
open scoped Manifold ContDiff

universe u v t v' t'

noncomputable section

namespace Surface

namespace IdealTriangulation

section EdgeSet

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F F' E E' : Type*} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **Face-homotopic triangulations have the same boundary arcs.**  If the triangulations `lam`
and `lam'` are face-homotopic, for the map `τ` of faces and the rotations `r`, then a boundary
side `(f₀, k₀)` of `lam` and the corresponding side `(τ f₀, k₀ + r f₀)` of `lam'`, when it is a
boundary edge, cover the same arc of the surface. -/
theorem IsFaceHomotopic.edgeSet_eq {τ : F → F'} {r : F → Fin 3}
    (h : lam.IsFaceHomotopic lam' τ r) {f₀ : F} {k₀ : Fin 3}
    (hb : lam.IsBoundaryEdge (lam.side f₀ k₀))
    (hb' : lam'.IsBoundaryEdge (lam'.side (τ f₀) (k₀ + r f₀))) :
    lam'.edgeSet (lam'.side (τ f₀) (k₀ + r f₀)) = lam.edgeSet (lam.side f₀ k₀) := by
  obtain ⟨H, -, hbd, hface⟩ := h
  obtain ⟨ψ, -, hψ, hψside⟩ := hface f₀
  -- a point of the side
  obtain ⟨x, hx⟩ : ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k₀ + 2) = 0 := by
    have hk : k₀ + 1 ≠ k₀ + 2 := by fin_cases k₀ <;> decide
    obtain ⟨x, hx, -⟩ := FaceIsotopy.exists_coord_eq_zero hk (t := 1 / 2) (by norm_num)
      (by norm_num)
    exact ⟨x, hx⟩
  -- its image under the last stage of the homotopy lies on both sides
  have hs : lam.faceMap f₀ x ∈ lam.edgeSet (lam.side f₀ k₀) := ⟨f₀, k₀, x, rfl, hx, rfl⟩
  have h1 : H (1, lam.faceMap f₀ x) ∈ lam.edgeSet (lam.side f₀ k₀) := hbd 1 _ hb hs
  have h2 : H (1, lam.faceMap f₀ x) ∈ lam'.edgeSet (lam'.side (τ f₀) (k₀ + r f₀)) := by
    rw [hψ]
    refine ⟨τ f₀, k₀ + r f₀, ψ x, rfl, ?_, rfl⟩
    have h3 := hψside (k₀ + 2) x hx
    rwa [add_right_comm] at h3
  rw [← connectedComponentIn_boundary_eq hb h1, ← connectedComponentIn_boundary_eq hb' h2]

end EdgeSet

section Enlarge

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} [Small.{u} F] [Small.{u} F']
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Face-homotopic triangulations, one flat and one smooth, with one more triangle.**  Let
`lam` be a flat triangulation and `lam'` a smooth triangulation of an oriented surface, let the
side `k + r f` of the face `τ f` of `lam'` carry the label `σ` of the side `k` of the face `f`
of `lam`, for bijections `σ`, `τ`, and let `lam` and `lam'` be face-homotopic for `τ` and `r`.
For every boundary side `(f₀, k₀)` of `lam`, the side `(τ f₀, k₀ + r f₀)` of `lam'` is a
boundary edge, and some homeomorphism `β` of the ideal triangle matches the two sides, is a
smooth re-parametrisation of the triangle, maps every side onto itself and fixes the points of
the two sides `1` and `2`; the faces of `lam'` and the new triangle re-parametrised by `β` form
a smooth triangulation of the surface with one more triangle, face-homotopic to the
triangulation by the faces of `lam` and the new triangle. -/
theorem IsFaceHomotopic.exists_enlarge
    [Fact (SideLeTwo (lam.addTriangleSide (lam.side f₀ k₀)))] {τ : F ≃ F'} {r : F → Fin 3}
    (h : lam.IsFaceHomotopic lam' τ r) (σ : E ≃ E')
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hT : lam.IsSmooth (𝓡∂ 2) o) (hflat : lam.IsFlat o) (hT' : lam'.IsSmooth (𝓡∂ 2) o)
    (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) :
    ∃ (hb' : lam'.IsBoundaryEdge (lam'.side (τ f₀) (k₀ + r f₀)))
      (β : idealTriangle ≃ₜ idealTriangle)
      (hβ : IsSideMatch lam lam' f₀ k₀ (τ f₀) (k₀ + r f₀) β),
      IsTriangleReparam β ∧
      (∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0) ∧
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 = 0 ∨ (x : Fin 3 → ℝ) 1 = 0 → β x = x) ∧
      (IdealTriangulation.enlarge lam lam' β hb hb' hβ).IsSmooth (𝓡∂ 2)
        IdealRealization.orientation ∧
      (addTriangle (lam.side f₀ k₀) hb).IsFaceHomotopic
        (IdealTriangulation.enlarge lam lam' β hb hb' hβ) (Option.map τ) fun f => f.elim 0 r := by
  have hb' : lam'.IsBoundaryEdge (lam'.side (τ f₀) (k₀ + r f₀)) := by
    rw [hside]
    exact (isBoundaryEdge_relabel_iff σ τ r hside _).2 hb
  obtain ⟨β, hβ, hβs, hβside, hβfix⟩ := hT.exists_isSideMatch hT' hb hb' (h.edgeSet_eq hb hb')
  exact ⟨hb', β, hβ, hβs, hβside, hβfix,
    isSmooth_enlarge hb hb' hβ hT' (hflat.contMDiff_addTriangleMap _)
      (hflat.preserves_addTriangleMap _) hβs,
    h.enlarge hb hb' hβ hβside⟩

end Enlarge

end IdealTriangulation

end Surface
