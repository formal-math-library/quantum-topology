import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyClasses
import Canon.Lemmas.MainEquivalence.LinearFunctions.SplitClasses

/-!
# Families of functions that split onto others

A family of functions on a family of prestacks splits onto another one if it comes from it by a
split epimorphism of sheaves.

## Main result

* `MainEquivalence.splitsOnto_familyClass_iff`
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory
  SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y : Prestack k} {f : Y' ⟶ Y}
  {c c' : qcohHo.obj (op Y)} {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'}
  {w' : (sheafPullback f).obj c' ⟶ Tori.unitSheaf Y'}

/-- **A family of functions splits onto another one** if it comes from it by a split epimorphism. -/
theorem splitsOnto_familyClass_iff : (familyClass w).SplitsOnto (familyClass w') ↔
    ∃ x : c ⟶ c', IsSplitEpi x ∧ (sheafPullback f).map x ≫ w' = w := by
  have : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  have : (toSheafColours Y').IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  refine splitsOnto_functionClass_iff.trans ⟨fun ⟨y, hy, hw⟩ => ?_, fun ⟨x, _, hx⟩ =>
    ⟨(toSheafColours Y).map x, inferInstance, (map_comp_family x w').trans (by rw [hx])⟩⟩
  obtain ⟨x, rfl⟩ := (toSheafColours Y).map_surjective y
  exact ⟨x, ((toSheafColours Y).isSplitEpi_iff x).1 hy, (toSheafColours Y').map_injective
    ((cancel_mono (sheafUnitIso Y').hom).1 ((cancel_epi (eqToHom
      (colourPullback_toSheafColours_obj f c))).1 ((map_comp_family x w').symm.trans hw)))⟩

end MainEquivalence

end
