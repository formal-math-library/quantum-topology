import Canon.Lemmas.Skein.SLnCut.EventCases
import Canon.Lemmas.Skein.SLnCut.EventFold
import Canon.Lemmas.Skein.SLnCut.EventVertex
import Canon.Lemmas.Skein.SLnCut.ExchangeMove
import Canon.Lemmas.Skein.SLnCut.SweepTheorem

/-!
# The splitting homomorphism of stated `SLₙ` skein algebras

For an edge gluing of oriented surfaces and `n ≥ 2`, exactly one algebra homomorphism from the
stated `SLₙ` skein algebra of the glued surface to that of the cut surface sends the class of every
web with lifts to the sum of the classes of its lifts.

## Main statements

* `Surface.IsEdgeGluing.existsUnique_isSLnSplittingHom`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open Skein

universe u

noncomputable section

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {n : ℕ}

/-- **The cut theorem.**  There is exactly one splitting homomorphism. -/
theorem existsUnique_isSLnSplittingHom (h : Surface.IsEdgeGluing o₀ o a b pr) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (v : Rˣ) :
    ∃! θ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o₀ R v,
      StatedSLnSkein.IsSplittingHom a b pr θ := by
  have := h.t2Space
  have := h.t2Space_source
  refine h.existsUnique_isSplittingHom_of_moves hn
    (fun e ψ χ U Kc hw => h.exists_isExchangeInvariant hn v hw) fun e ψ χ U Kc hw => ?_
  have htwist := SLnCut.isTwistInvariant_mk h.isCutMap h.2.2.2.2.1 hn hw.isWallChart v
  exact hw.exists_isEventInvariant_of_cases
    (hw.exists_fold_invariant h.isCutMap h.2.2.2.2.1 hn v htwist)
    (hw.exists_vertex_invariant h.isCutMap h.2.2.2.2.1 hn v htwist)

end Surface.IsEdgeGluing
