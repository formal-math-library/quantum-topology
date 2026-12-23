import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Families of functors to symmetric monoidal infinity-categories

The functors from a simplicial set to the members of a family of symmetric monoidal
infinity-categories form such a family, with the pointwise tensor products (Lurie, *Higher
algebra*, Remark 2.1.3.4).

## Main results

* `SatakeTheory.exists_isPullback_powerProj`: families of functors commute with base change.
* `SatakeTheory.isCoCartesianFamily_power`: the family of symmetric monoidal infinity-categories.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {X X' S S' B L : SSet.{u}}

/-- **The functors to the fibres commute with base change.** -/
theorem exists_isPullback_powerProj {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback t p' p g) :
    ∃ T : relativeDiagrams p' L ⟶ relativeDiagrams p L,
      IsPullback T (powerProj p' L) (powerProj p L) g := by
  have hg : MonoidalClosed.curry (snd L S') ≫ (ihom L).map g =
      g ≫ MonoidalClosed.curry (snd L S) := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
  have h := isPullback_power.paste_horiz (sq.map (ihom L))
  rw [hg] at h
  have hw := h.w.trans (Category.assoc _ _ _).symm
  exact ⟨isPullback_power.lift _ _ hw, IsPullback.of_right
    (by rwa [isPullback_power.lift_fst _ _ hw]) (isPullback_power.lift_snd _ _ hw)
    isPullback_power⟩

/-- **The functors to a family of symmetric monoidal infinity-categories form one.** -/
theorem isCoCartesianFamily_power [Quasicategory (B ⊗ NFin.{u})] {p : X ⟶ B ⊗ NFin.{u}}
    (hp : IsCoCartesianFamily p) : IsCoCartesianFamily (powerProj p L) := by
  refine ⟨isCoCartesianFibration_power hp.1, fun b => ?_⟩
  obtain ⟨T, hT⟩ := exists_isPullback_powerProj (L := L) (isPullback_familyFibre p b)
  let e := (isPullback_familyFibre (powerProj p L) b).isoIsPullback _ _ hT
  exact IsSymmetricMonoidal.of_isPullback_id (t := e.hom)
    (IsPullback.of_horiz_isIso
      ⟨(IsPullback.isoIsPullback_hom_snd _ _ _ hT).trans (Category.comp_id _).symm⟩)
    (Operators.pointwise ⟨_, familyFibreProj p b, hp.2 b⟩ L).isSymmetricMonoidal

end SatakeTheory

end
