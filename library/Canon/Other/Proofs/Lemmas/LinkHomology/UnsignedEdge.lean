import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Square
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI

/-!
# Components of the differential along one crossing

Between two resolutions of some crossings that differ at one of them only, the differential is
the sum of the cube edges at that crossing, with one sign if the later crossings are fixed.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D : UnorientedDiagram}

/-- The component of the differential that changes only the crossing `p` is, up to the sign of the
later crossings, the unsigned edge map at `p` followed by the projection to its target. -/
theorem differentialComponent_eq_crossingDifferential {S E F : Finset (Fin D.numCrossings)}
    {p : Fin D.numCrossings} (hpS : p ∈ S) (hpE : p ∉ E) (hF : F = insert p E) {m : ℕ}
    (hm : ∀ g : KhovanovGenerator D, g.state ∩ S = E →
      (g.state.filter fun b => p < b).card = m) :
    differentialComponent R D S E F = (-1 : R) ^ m •
      (supportProjection R D (fun g => g.state ∩ S = F) ∘ₗ crossingDifferential R D p) := by
  subst hF
  refine linearMap_ext_single fun g => funext fun z => ?_
  simp only [differentialComponent, LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply,
    supportProjection_single, supportProjection_apply, smul_eq_mul, crossingDifferential,
    mulVecLin_single]
  by_cases hz : z.state ∩ S = insert p E
  swap
  · simp [hz]
  rw [if_pos hz, if_pos hz]
  by_cases hg : g.state ∩ S = E
  · rw [if_pos hg, bracketDifferential_single]
    have hpg : p ∉ g.state := fun h => hpE (hg ▸ Finset.mem_inter.2 ⟨h, hpS⟩)
    by_cases hs : z.state = insert p g.state
    · rw [if_pos ⟨hpg, hs⟩, differentialCoeff_of_insert hpg hs, hm g hg]
    · rw [if_neg fun h => hs h.2, mul_zero]
      by_contra hne
      obtain ⟨c', -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hcg, hzc⟩ := (ite_ne_right_iff.1 hc).1
      have hp : p ∈ insert c' g.state :=
        hzc ▸ (Finset.mem_inter.1 (hz ▸ Finset.mem_insert_self p E)).1
      exact hs (by rw [hzc, (Finset.mem_insert.1 hp).resolve_right hpg])
  · rw [if_neg hg, map_zero, Pi.zero_apply]
    refine (mul_eq_zero_of_right _ (if_neg ?_)).symm
    rintro ⟨hpg, hs⟩
    apply hg
    have := hz
    rw [hs, Finset.insert_inter_of_mem hpS] at this
    have hpi : p ∉ g.state ∩ S := fun h => hpg (Finset.mem_inter.1 h).1
    rw [← Finset.erase_insert hpi, this, Finset.erase_insert hpE]

end Canon.LinkHomology
