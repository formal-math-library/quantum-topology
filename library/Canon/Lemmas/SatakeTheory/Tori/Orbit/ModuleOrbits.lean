import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Equivalent maps into a fibre

Maps into a fibre of a map of simplicial sets that are naturally equivalent over the base are
naturally equivalent.

## Main results

* `SatakeTheory.areNaturallyEquivalent_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

/-- Maps into a fibre that are equivalent over the base are equivalent. -/
theorem areNaturallyEquivalent_of_fibre {K E S : SSet.{u}} {p : E ⟶ S} {s : S _⦋0⦌}
    {f g : K ⟶ (fibre p s : SSet.{u})}
    (h : AreNaturallyEquivalentOver p (f ≫ (fibre p s).ι) (g ≫ (fibre p s).ι)) :
    AreNaturallyEquivalent f g := by
  have hc (k : K ⟶ (fibre p s : SSet.{u})) : (k ≫ (fibre p s).ι) ≫ p = SSet.const s := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let j : K ⟶ (fibre (SSet.const s : K ⟶ S) s : SSet.{u}) :=
    Subcomplex.lift (𝟙 K) (range_le_fibre _ s _ (Category.id_comp _))
  have hj (k : K ⟶ (fibre p s : SSet.{u})) : j ≫ fibreMap (k ≫ (fibre p s).ι) (hc k) s = k := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, Straightening.fibreMap_ι,
      Subcomplex.lift_ι_assoc, Category.id_comp]
  have := (h.fibreMap (hF := hc f) (hG := hc g) s).comp_left j
  rwa [hj, hj] at this

end SatakeTheory
