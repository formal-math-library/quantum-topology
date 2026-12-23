import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsSpectral.TORI.LocallyCoCartesianEquivalence

/-!
# Equivalences over a base preserve values and colimits

An equivalence over a base carries locally coCartesian edges to such edges and is an equivalence on
every fibre, so it preserves values and colimits.

## Main results

* `SatakeTheory.preservesValuesAndColimits_of_isEquivalenceOver`
-/

universe u

open SSet InfinityCat LanglandsStatement

namespace SatakeTheory

/-- **An equivalence over the base of inner fibrations preserves values and colimits.** -/
theorem preservesValuesAndColimits_of_isEquivalenceOver {A B S : SSet.{u + 1}} {p : A ⟶ S}
    {q : B ⟶ S} [InnerFibration p] [InnerFibration q] {Φ : A ⟶ B}
    (h : IsEquivalenceOver p q Φ) : PreservesValuesAndColimits p q Φ :=
  ⟨h.1, LanglandsSpectral.preservesLocallyCoCartesianEdges_of_isEquivalenceOver h, fun s =>
    have := quasicategory_fibre p s
    have := quasicategory_fibre q s
    (h.isEquivalence_fibreMap s).preservesSmallColimits⟩

end SatakeTheory
