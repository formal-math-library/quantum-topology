import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseOrder
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ReversedSlices
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The closing condition of a handle order

Read downwards, the upper level of a handle order is the lower level of another one, with the same
orientation as a slice. Hence whatever presents the lower levels of all handle orders by zero-framed
unlinks presents the upper ones so too.

## Main results

* `Canon.IsHandleOrder.exists_closing`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- If the lower level of every handle order is presented by a zero-framed unlink, then a framed
link presenting the upper level of one and some zero-framed unlink present one manifold. -/
theorem IsHandleOrder.exists_closing
    (hlow : ∀ (o : ManifoldOrientation (𝓡 4) M) (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 4))
      (φ : ℝ → M → M) (a b : ℝ), IsHandleOrder f X φ a b →
      ∀ (N : ClosedOrientedManifold 3) (κ : N.carrier → M), IsFlowSlice o X N.orientation κ →
        Topology.IsEmbedding κ → range κ = f ⁻¹' {a} →
        ∃ U : SpatialFramedLink, U.toLink = Link.unlink U.numComponents ∧
          (∀ i, U.framingNumber i = 0) ∧ U.IsSurgeryPresentation N.orientation)
    {oM : ManifoldOrientation (𝓡 4) M} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrder f X φ a b) {N : ClosedOrientedManifold 3}
    {κ : N.carrier → M} (hκ : IsFlowSlice oM X N.orientation κ) (he : Topology.IsEmbedding κ)
    (hr : range κ = f ⁻¹' {b}) {F : SpatialFramedLink}
    (hF : F.IsSurgeryPresentation N.orientation) :
    ∃ (U : SpatialFramedLink) (N : ClosedOrientedManifold 3),
      U.toLink = Link.unlink U.numComponents ∧ (∀ i, U.framingNumber i = 0) ∧
        F.IsSurgeryPresentation N.orientation ∧ U.IsSurgeryPresentation N.orientation := by
  obtain ⟨U, hU, h0, hUN⟩ := hlow (-oM) _ _ _ _ _ h.neg N κ (isFlowSlice_neg_iff.2 hκ) he <| by
    ext x
    simp [hr]
  exact ⟨U, N, hU, h0, hF, hUN⟩

end Canon

end
