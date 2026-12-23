import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowLevel
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Presentation
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The lower level of a handle order is presented by a zero-framed unlink

The orbits of the dotted ball of a handle order exhibit surgery on a zero-framed unlink and cross
the lower level once, so every slice of that level is presented by the unlink; this is the
hypothesis under which the upper level satisfies the closing condition.

## Main results

* `Canon.IsHandleOrder.exists_unlink_presentation`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- Every slice of the lower level of a handle order is presented by a zero-framed unlink. -/
theorem IsHandleOrder.exists_unlink_presentation {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
    {o : ManifoldOrientation (𝓡 4) M} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrder f X φ a b) {N : ClosedOrientedManifold 3}
    {κ : N.carrier → M} (hκ : IsFlowSlice o X N.orientation κ) (he : Topology.IsEmbedding κ)
    (hr : range κ = f ⁻¹' {a}) :
    ∃ U : SpatialFramedLink, U.toLink = Link.unlink U.numComponents ∧
      (∀ i, U.framingNumber i = 0) ∧ U.IsSurgeryPresentation N.orientation := by
  obtain ⟨U, Δ, τ, A, -, -, -, -, hall⟩ := h.exists_dottedLevel o
  obtain ⟨Ψ, κ₀, s, D, hreach, hlevel, -⟩ := hall X φ h fun _ _ => rfl
  obtain ⟨ψ, σ, g, -, -⟩ := D.surgery.exists_isSurgeryGluing h.isMorse.1 h.isGradientLike
    h.isFlow hreach hlevel D.flowBall subset_rfl D.positive hκ he hr
  exact ⟨U, D.link_eq, D.framing, U, (SpatialFramedLink.isIsotopic_refl U).isIsotopicUnoriented,
    τ, ψ, σ, D.tubeFramings, g⟩

end Canon

end
