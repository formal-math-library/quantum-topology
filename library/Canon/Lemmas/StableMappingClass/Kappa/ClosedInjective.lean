/-
Rational classes of the closed group restrict injectively to the stabiliser of the surface word.
-/
import Canon.Lemmas.StableMappingClass.Closing.DiscStability
import Canon.Lemmas.StableMappingClass.Closing.Excision.Disc
import Canon.Lemmas.StableMappingClass.Kappa.IntegralDual
import Canon.Lemmas.StableMappingClass.Kappa.PointedModel

/-!
# Pulling back from the closed group is injective

In the range of stability the passage from the stabiliser of the surface word to the closed group
is surjective on integral homology, so rational classes pull back injectively along it.

## Main results

* `StableMappingClass.Kappa.map_injective_of_mulEquiv`.
* `StableMappingClass.Kappa.map_pointedProj_injective`.
-/

open groupCohomology CategoryTheory Surface.Johnson
open StableMappingClass.Boundaries (trivialMap_comp bijective_trivialMap_mulEquiv)

noncomputable section

namespace StableMappingClass.Kappa

/-- An isomorphism is injective in cohomology. -/
theorem map_injective_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) (n : ℕ) :
    Function.Injective (groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ A ℚ)
      e.toMonoidHom (𝟙 _) n) :=
  injective_map_of_surjective_trivialMap _ (bijective_trivialMap_mulEquiv e n).2

/-- **Rational classes of the closed group restrict injectively** to the stabiliser of the surface
word in the range of stability. -/
theorem map_pointedProj_injective {g m : ℕ} (hm : 3 * m + 3 ≤ g)
    (hT : ∀ h, g ≤ h → Closing.TwistKernel h) :
    Function.Injective (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer g) ℚ)
      ((pointedProj g).comp (pointedAct g).rangeRestrict) (𝟙 _) m) := by
  let E : wordStabilizer g ≃* Closing.discGroup g 0 :=
    (MulEquiv.ofBijective _ (Closing.bijective_stabilizerToNormalised g)).trans
      (Closing.normalisedEquiv g 0 0)
  refine injective_map_of_surjective_trivialMap _ ?_
  rw [show (pointedProj g).comp (pointedAct g).rangeRestrict =
      (Closing.discOut g 0).rangeRestrict.comp E.toMonoidHom from
    MonoidHom.ext fun θ => Subtype.ext (pointedProj_rangeRestrict θ), trivialMap_comp]
  exact (Closing.bijective_trivialMap_discOut (Closing.discSystem_excision (by omega) hT)
    hm).2.comp (bijective_trivialMap_mulEquiv E m).2

end StableMappingClass.Kappa
