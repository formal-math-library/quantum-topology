import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Colimits and transports between given fibres

When the fibres of a family over the ends of a map are identified with given infinity-categories and
transport becomes a functor between these that preserves small colimits, the transports of a functor
that preserves small colimits preserve them.

## Main results

* `SatakeTheory.Carries.preservesSmallColimits`
-/

universe v u

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

/-- **Transports preserve small colimits** if a functor that describes them on given fibres does. -/
theorem Carries.preservesSmallColimits {C : Type u} [Category.{0} C] {E K Q Q' : SSet.{u}}
    {p : E ⟶ nerve C} (hp : IsCoCartesianFibration p) {x y : C} {f : x ⟶ y}
    {a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})}
    {b : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u})} (h : Carries p f a b)
    {i : Q ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})} (hi : IsEquivalence i)
    {i' : Q' ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u})} (hi' : IsEquivalence i') {P : Q ⟶ Q'}
    (hP : SSet.PreservesSmallColimits.{v} P) (hPi : Carries p f i (P ≫ i'))
    (ha : SSet.PreservesSmallColimits.{v} a) : SSet.PreservesSmallColimits.{v} b := by
  have := hp.1
  obtain ⟨hx, hQ, g, hg, hg'⟩ := hi
  have := hi'.1
  have := hi'.2.1
  have hge : IsEquivalence g := ⟨hQ, hx, i, hg'.symm, hg.symm⟩
  have e : AreNaturallyEquivalent a ((a ≫ g) ≫ i) := by
    have := (hg'.comp_left a).symm
    rwa [Category.comp_id, ← Category.assoc] at this
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (h.unique hp ((hPi.precomp (a ≫ g)).of_source e))).2
      (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp ha
        hge.preservesSmallColimits)
          (PresentableObj.preservesSmallColimits_comp hP hi'.preservesSmallColimits))

end SatakeTheory
