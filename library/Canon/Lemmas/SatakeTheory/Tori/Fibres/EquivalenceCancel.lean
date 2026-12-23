import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Cancelling equivalences

See more: Lurie, *Higher topos theory*, Section 1.2.7.

## Main results

* `InfinityCat.IsEquivalence.cancel_right`: composites before an equivalence.
-/

universe u

open CategoryTheory SSet

namespace InfinityCat

/-- Maps with naturally equivalent composites before an equivalence are naturally equivalent. -/
theorem IsEquivalence.cancel_right {K Y Z : SSet.{u}} [Quasicategory Y] {E : Y ⟶ Z}
    (hE : IsEquivalence E) {f g : K ⟶ Y} (h : AreNaturallyEquivalent (f ≫ E) (g ≫ E)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨-, -, G, hG, -⟩ := hE
  have h₁ := h.comp_right G
  have h₂ := hG.comp_left f
  have h₃ := hG.comp_left g
  rw [Category.comp_id, ← Category.assoc] at h₂ h₃
  exact h₂.trans (h₁.trans h₃.symm)

end InfinityCat
