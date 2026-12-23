/-
The plus homology modulo two is determined by the integral one.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.PolynomialHomology.Additive
import Canon.Lemmas.MonopoleFloer.ModTwo.UniversalCoefficients
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# The plus homology modulo two

The plus complex over the field with two elements is the reduction of one over the integers. So its
homology is determined by the integral homology.

## Main result

* `MonopoleFloer.nonempty_levelHomology_addEquiv_modTwo`
-/

open ContactCurves.CobordismReduction FloerAnalysis HeegaardFloer FurtherProofs.ContactClass

open private FlavourLevels.commute_hat_plus from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

namespace MonopoleFloer

/-- **Universal coefficients for the plus homology.** -/
theorem nonempty_levelHomology_addEquiv_modTwo {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0) :
    Nonempty (levelHomology c₂ Flavour.plus.levels ≃+
      ModTwo (levelHomology c Flavour.plus.levels)) := by
  have hneg₂ (x y n) (hn : n < 0) : c₂ x y n = 0 := by rw [← hc, hneg x y n hn, Int.cast_zero]
  obtain ⟨f⟩ := PolynomialHomology.nonempty_addEquiv
    (FlavourLevels.commute_hat_plus (R := ℤ) hneg).2
  obtain ⟨f₂⟩ := PolynomialHomology.nonempty_addEquiv
    (FlavourLevels.commute_hat_plus (R := ZMod 2) hneg₂).2
  obtain ⟨g⟩ := nonempty_addEquiv_modTwo (δ := levelDifferential c Flavour.plus.levels)
    (ε := levelDifferential c₂ Flavour.plus.levels) (r := mapTwo _)
    (Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective)
    (fun v hv => (exists_eq_two_smul hv).imp fun t ht => by rw [ht, two_nsmul, two_smul])
    (fun v hv => (smul_eq_zero.1 hv).resolve_left two_ne_zero)
    (fun v => LinearMap.congr_fun hsq v) (mapTwo_levelDifferential_plus hc hneg)
  obtain ⟨k⟩ := nonempty_modTwo_congr f
  exact ⟨(f₂.symm.trans g).trans k⟩

end MonopoleFloer
