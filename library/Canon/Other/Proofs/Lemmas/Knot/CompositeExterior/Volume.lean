import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Induction
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.JSJ
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJTransport

/-!
# The total volume of a connected sum of hyperbolic knots

The complement of a connected sum of at least two hyperbolic knots has total hyperbolic volume
the sum of their volumes: the exterior of a framed tube about the sum has a model, and the model
gives the torus decomposition.

## Main results

* `Canon.Knot.IsConnectedSumList.hasJSJVolume`
-/

noncomputable section

open Function Set Topology

namespace Canon

/-- The total hyperbolic volume of the complement of a connected sum of at least two hyperbolic
knots is the sum of their volumes. -/
theorem Knot.IsConnectedSumList.hasJSJVolume
    {Ks : List Knot} {K : Knot} (hK : Knot.IsConnectedSumList Ks K) (hlen : 2 ≤ Ks.length)
    {vol : Knot → ℝ} (hvol : ∀ P ∈ Ks, HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ (vol P)) :
    HasJSJVolume ↥(K.1.sphereImage)ᶜ (Ks.map vol).sum := by
  have hne : Ks ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨τ, hτ, hG⟩ : ∃ τ, IsTube τ ∧ CompositeExterior.IsFramedTubeOf K τ := by
    cases hK with
    | nil h => exact absurd rfl hne
    | cons hK' hsum =>
      obtain ⟨_, _, τ, _, _, hτ, _, _, hG, _⟩ := hsum.exists_exteriorSplitting
      exact ⟨τ, hτ, hG⟩
  obtain ⟨ι, _, _, σ, hσ, v, ⟨𝔐⟩, hv, hsum, hnt⟩ :=
    CompositeExterior.exists_model_of_isConnectedSumList hK hne hvol hτ hG
  have := hnt hlen
  rw [← hsum]
  exact (𝔐.hasJSJVolume hv).congr (Homeomorph.setCongr (congrArg compl hG.2.2.2))

end Canon

end
