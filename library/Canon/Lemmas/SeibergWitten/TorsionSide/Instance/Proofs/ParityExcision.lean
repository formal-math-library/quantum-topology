/-
Excision of the parities of fields on closed pieces with torus ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Excision

/-!
# Excision of parities

Closed pieces have positive frames, so the parities of fields on them obey excision: two pairs of
fields carried into each other by an orientation preserving embedding of an open set, agreeing off
a compact subset of it, have one product of parities.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_mul_closedParity_eq`: excision.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- **Parities obey excision.** -/
theorem closedParity_mul_closedParity_eq {Y Y' : TorusManifold} (hY : Y.numEnds = 0)
    (hY' : Y'.numEnds = 0) (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier) (hU : IsOpen U)
    (hinj : InjOn G U) (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hG : ∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) (hK : IsCompact K) (hKU : K ⊆ U)
    (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field)
    (hX : ∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0)
    (hX' : ∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0)
    (hoff : ∀ x ∉ K, X₁ x = X₂ x) (hoff' : ∀ y ∉ G '' K, X₁' y = X₂' y)
    (hcorr : ∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
      mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) :
    Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂' := by
  have := Y.compactSpace_of_numEnds_eq_zero hY
  have := Y'.compactSpace_of_numEnds_eq_zero hY'
  obtain ⟨e, he, hpos⟩ := Y.exists_positiveFrame
  obtain ⟨e', he', hpos'⟩ := Y'.exists_positiveFrame
  exact closedParity_mul_closedParity_eq_of_frame he hpos he' hpos' hU hinj hd hG hK hKU X₁ X₂
    X₁' X₂' hX hX' hoff hoff' hcorr

end SeibergWitten.TorsionSide.TorusManifold

end
