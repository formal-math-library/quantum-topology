/-
The classes and the supported families of the bases in a closed model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Classes
import Canon.Lemmas.TopologicalTheories.Rank.Family.SupportedFamily
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# The classes of the bases

## Main results

* `FarTopology.Rank.hasBaseClasses`: the classes and supported families of the signature argument.
-/

noncomputable section

namespace FarTopology.Rank

/-- **The classes of the bases** and the supported families around them. -/
theorem hasBaseClasses (n : ℕ) : HasBaseClasses n := by
  intro Y M V W _ _ _ _ _ _ _ _ iV iW zV zW S hV hzV _ hM N w s M₀ P₀ _ _ i₀ z₀ e₀ μ₀ hx hs hdisj
    hrank
  have hc := Supplements.hasDualClasses_of_isSolution hV
  rw [show (2 * n + 1) / 2 = n by omega] at hc
  obtain ⟨⟨hVm, hVc, -⟩, hVconn, -⟩ := hV.isH1Bordism
  have := hVm.pathConnectedSpace
  exact ⟨exists_hasClasses S hV hzV hM hx hdisj hrank,
    fun _ _ _ _ hrange hside => hasFamilies_of_bases S hVm hc hzV
      (fun x => ⟨(hx x).1, (hx x).2.1, (hx x).2.2.1⟩) (fun x => (hx x).2.2.2.2.1)
      (fun x => (hx x).2.2.2.2.2) hs hdisj hrank hrange hside⟩

end FarTopology.Rank

end
