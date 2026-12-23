/-
Maps into the model curves that are the identity at all test points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member

/-!
# The maps of the model family

The maps of a curve into its model curves along which these converge to it may be changed away
from the origin to be the inclusion of the core at every test point, whatever the parameter.

## Main results

* `CoverDiscs.exists_limitMap_testSet`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- **Maps of the model family**: nearly within `C`, the inclusion of the core at all test points,
eventually also off the inner halves of the collars and the unit discs at the marks, carrying
marks to marks, and at the origin the identification with `C`. -/
theorem exists_limitMap_testSet :
    ∃ H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw,
      (∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
        (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
        (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
          IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x)) ∧
      (∀ w hw, ∀ x ∈ F.testSet (3 / 2), H w hw x = F.corePoint w hw x) ∧
      (∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
        (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
          H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i) ∧
      H 0 F.norm_zero_lt = F.baseHomeomorph.symm := by
  classical
  obtain ⟨H, hnear, hcore, hzero⟩ := F.exists_limitMap
  set H' : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw :=
    fun w hw x => if x ∈ F.testSet (3 / 2) then F.corePoint w hw x else H w hw x
  have heq : ∀ w hw, ∀ x ∈ F.testSet (3 / 2), H' w hw x = F.corePoint w hw x :=
    fun w hw x hx => if_pos hx
  -- eventually nothing has changed
  have hsame : ∀ᶠ w in 𝓝 0, ∀ hw, H' w hw = H w hw := by
    filter_upwards [hcore] with w hw hw'
    funext x
    by_cases hx : x ∈ F.testSet (3 / 2)
    · have hc := F.testSet_subset_core (by norm_num) hx
      obtain ⟨hoff, hmark⟩ := F.testSet_off_collars hx
      rw [heq w hw' x hx, F.corePoint_eq hw' hc, (hw hw').1 x hc hoff hmark]
    · exact if_neg hx
  refine ⟨H', fun r hr hr' ε hε => ?_, heq, ?_, ?_⟩
  · filter_upwards [hnear r hr hr' ε hε, hsame] with w hw hs hw' D e ι hD
    simpa only [hs hw'] using hw hw' D e ι hD
  · filter_upwards [hcore, hsame] with w hw hs hw'
    simpa only [hs hw'] using hw hw'
  · rw [← hzero]
    exact hsame.self_of_nhds F.norm_zero_lt

end StableMappingClass.Moduli.CoverDiscs
