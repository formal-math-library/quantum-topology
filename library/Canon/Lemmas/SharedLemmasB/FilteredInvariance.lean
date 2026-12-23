/-
Filtered infinity-categories under equivalence.
-/
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable

/-!
# Filtered infinity-categories under equivalence

A quasicategory is `κ`-filtered if every diagram with fewer than `κ` nondegenerate simplices has a
cocone. Cocones go down along maps and come up along trivial fibrations, and an equivalence of
quasicategories is a span of trivial fibrations. So equivalent quasicategories are `κ`-filtered
together, as the definition of a filtered simplicial set `SSet.IsCardinalFilteredShape` expects.

## Main results

* `SharedLemmasB.isCardinalFiltered_iff_of_isEquivalence`: the invariance.
-/

universe w u

open CategoryTheory SSet InfinityCat

namespace SharedLemmasB

variable {X Y : SSet.{u}}

/-- Quasicategories joined by a trivial fibration are `κ`-filtered together. -/
theorem isCardinalFiltered_iff_of_trivialFibration (κ : Cardinal.{w}) [Quasicategory X]
    [Quasicategory Y] {π : X ⟶ Y} (hπ : trivialFibrations π) :
    SSet.IsCardinalFiltered κ X ↔ SSet.IsCardinalFiltered κ Y := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hπ
  refine ⟨fun h => ⟨inferInstance, fun A q hA => ?_⟩, fun h => ⟨inferInstance, fun A p hA => ?_⟩⟩
  · obtain ⟨c⟩ := h.2 A (q ≫ s) hA
    obtain ⟨c', -⟩ := exists_cocone_map π c
    rw [Category.assoc, hs, Category.comp_id] at c'
    exact ⟨c'⟩
  · obtain ⟨c'⟩ := h.2 A (p ≫ π) hA
    obtain ⟨c, -⟩ := exists_cocone_lift hπ rfl c' (s.app _ (coconeApex c'))
      (congrArg (fun φ : Y ⟶ Y => φ.app _ (coconeApex c')) hs)
    exact ⟨c⟩

/-- **Equivalent quasicategories are `κ`-filtered together.** -/
theorem isCardinalFiltered_iff_of_isEquivalence (κ : Cardinal.{w}) {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) :
    SSet.IsCardinalFiltered κ X ↔ SSet.IsCardinalFiltered κ Y := by
  have := hF.1
  have := hF.2.1
  obtain ⟨Z, a, b, i, ha, hb, -, -⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  exact (isCardinalFiltered_iff_of_trivialFibration κ ha).symm.trans
    (isCardinalFiltered_iff_of_trivialFibration κ hb)

end SharedLemmasB
