import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.UnknotKernel

/-!
# An unknot is no satellite knot

Where handles can be straightened, the boundary torus of the companion would inject into the
cyclic group of the unknot.

## Main results

* `Canon.IsUnknotInSphere.not_isSatelliteKnot`
-/

noncomputable section

open Set Topology

namespace Canon

/-- An unknot is not a satellite knot. -/
theorem IsUnknotInSphere.not_isSatelliteKnot (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {K : Set SphereThree} (hK : IsUnknotInSphere K) : ¬ IsSatelliteKnot K := by
  rintro ⟨P, C, hP, hC, σ, hσ, rfl, rfl⟩
  obtain ⟨τ, hτ, rfl⟩ := hP.isTameKnot
  have hPc : IsCompact (tubeCore τ) :=
    isCompact_range (hτ.isEmbedding.continuous.comp (by unfold SolidTorus.core; fun_prop))
  have hmem : ∀ x : Torus, σ (SolidTorus.boundaryMap x) ∈ (σ '' tubeCore τ)ᶜ := by
    rintro x ⟨p, hp, e⟩
    exact SolidTorus.boundaryMap_notMem_openPart x
      (hσ.isEmbedding.injective e ▸ hP.subset_openPart hp)
  let ι : C(Torus, ↥(σ '' tubeCore τ)ᶜ) := ⟨fun x => ⟨σ (SolidTorus.boundaryMap x), hmem x⟩,
    (hσ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _⟩
  exact hK.not_injective_map_torus ι (1, 1)
    (injective_map_companionTorus hH hσ hC hPc hP.subset_openPart hP.not_subset_ball ι
      (fun _ => rfl) (1, 1))

end Canon

end
