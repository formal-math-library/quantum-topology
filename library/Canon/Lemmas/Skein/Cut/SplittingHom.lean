/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Skein.Wall.TransverseIsotopic
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingWall

/-!
# Existence and uniqueness of the splitting homomorphism

Let `pr : S₀ → S` glue the two boundary edges `a` and `b` of the oriented surface `S₀`
(`Surface.IsEdgeGluing`).  Then `pr` is a cut of `S` along the arc `pr '' a`, a wall curve, and
the cut theorem (`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`) gives the linear map of
stated skein modules which sends a stated tangle, vertically transverse to the arc, to the sum
of its lifts over all states on the two new edges.  This map is multiplicative and unital, so
it is the splitting homomorphism of Lê's splitting theorem, and it is the only one.

## Main statements

* `Surface.IsEdgeGluing.isWallCut`: an edge gluing is a cut along the image of the glued edge.
* `Surface.IsEdgeGluing.existsUnique_linearMap_finsum_lifts`: the linear map of the splitting
  theorem.
* `Surface.IsEdgeGluing.existsUnique_isSplittingHom`: there is exactly one splitting
  homomorphism of an edge gluing.

The injectivity of the splitting homomorphism is not proved here.
-/

open scoped Manifold ContDiff

open Skein

universe u

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {pr : S₀ → S}

/-- An edge gluing is a cut of the glued surface along the image of the glued edge. -/
theorem isWallCut (h : Surface.IsEdgeGluing o₀ o a b pr) : IsWallCut o₀ o pr (pr '' a) :=
  ⟨h.isCutMap, h.isWallCurve, h.2.2.2.2.1⟩

/-- **The linear map of the splitting theorem**: for an edge gluing there is exactly one linear
map of stated skein modules which sends the class of every stated tangle vertically transverse
to the image of the glued edge to the sum of the classes of its lifts. -/
theorem existsUnique_linearMap_finsum_lifts (h : Surface.IsEdgeGluing o₀ o a b pr) :
    ∃! θ : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r,
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsVerticallyTransverse (pr '' a) →
        θ (StatedSkein.mk o R r T) =
          ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀ := by
  have := h.t2Space
  have := h.secondCountableTopology
  have := h.t2Space_source
  have hw : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.IsWallTransverse (pr '' a) ↔ T.IsVerticallyTransverse (pr '' a) :=
    StatedTangle.isWallTransverse_iff h.isPreconnected_image
  simpa only [hw] using h.isWallCut.existsUnique_linearMap_finsum_lifts (R := R) (r := r)

/-- **Existence and uniqueness of the splitting homomorphism**: for an edge gluing there is
exactly one algebra homomorphism of stated skein algebras which sends the class of every stated
tangle vertically transverse to the image of the glued edge to the sum of the classes of its
lifts. -/
theorem existsUnique_isSplittingHom (h : Surface.IsEdgeGluing o₀ o a b pr) :
    ∃! θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r, IsSplittingHom a b pr θ := by
  have := h.t2Space
  have := h.secondCountableTopology
  have hw : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.IsWallTransverse (pr '' a) ↔ T.IsVerticallyTransverse (pr '' a) :=
    StatedTangle.isWallTransverse_iff h.isPreconnected_image
  have hrep : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, ∃ T' : StatedSurfaceTangle (𝓡∂ 2) S,
      T'.IsVerticallyTransverse (pr '' a) ∧
        StatedSkein.mk o R r T' = StatedSkein.mk o R r T := by
    intro T
    obtain ⟨T', hiso, hT'⟩ :=
      StatedTangle.exists_isotopicB_isWallTransverse (by simp) o h.isWallCurve T
    refine ⟨T', (hw T').1 hT', ?_⟩
    unfold StatedSkein.mk
    rw [Quot.sound hiso]
  obtain ⟨θ, hθ, hθu⟩ := h.existsUnique_linearMap_finsum_lifts (R := R) (r := r)
  obtain ⟨θ', hθ', hθθ'⟩ := IsSplittingHom.exists_algHom_of_linearMap h θ hrep hθ
  refine ⟨θ', hθ', fun θ'' hθ'' => ?_⟩
  have h1 : θ''.toLinearMap = θ := hθu _ hθ''.2
  ext x
  rw [hθθ' x, ← h1]
  rfl

end Surface.IsEdgeGluing
