/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.DiscChange
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleFigureMotion

/-!
# The choices in the figure of a handle

The figure of a handle is read by a map that shows a bordism as the space of the handle, and by two
discs about the points of the glueing. Other choices give the same figure, up to a homeomorphism of
the spaces that is regular at the interior points.

## Main result

* `FarTopology.ConformalBlocks.IsHandleMap.exists_homeomorph_map_handleFigure`
-/

open BordismB BordismB.MarkedSurface CategoryTheory Manifold Metric MonoidalCategory
open scoped ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.IsHandleMap

open FarTopology.ConformalBlocks.Skein

/-- **The figure of a handle does not depend on the choices**: if two maps show bordisms as the
spaces of the handle of one glueing, along whatever discs, then a homeomorphism of these spaces
carries the one figure to the other, for all colours and decorations. -/
theorem exists_homeomorph_map_handleFigure {C : Type u} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
    {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
    {j' : ℝ → S.surface.carrier → W'.carrier} (hj : IsHandleMap G W P Q j)
    (hj' : IsHandleMap G W' P' Q' j') :
    ∃ F : W.carrier ≃ₜ W'.carrier,
      (∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F w) ∧
      ∀ (δ : SurfaceDecoration S) (col : S.points → C) {V V' : C} (φ : V ⟶ V'ᘁ),
        (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map F =
          handleFigure (δ.decorate col {p, q}ᶜ) j' P' Q' φ := by
  obtain ⟨H, hH, hPQ⟩ := exists_glueingMotion hj.1 hj'.1
  obtain ⟨F, hF, hreg⟩ := hj.exists_comparison hj' hH fun z hz =>
    hPQ z (closedBall_subset_closedBall one_le_two hz)
  exact ⟨F, hreg, fun δ col _ _ φ => hj.map_handleFigure hj' hH hPQ hF hreg φ⟩

end FarTopology.ConformalBlocks.IsHandleMap

end
