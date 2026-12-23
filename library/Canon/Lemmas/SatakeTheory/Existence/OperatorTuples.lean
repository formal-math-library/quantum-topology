import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.ProductFibre

/-!
# Tuples in a family over the operators

In a coCartesian fibration over the operators of the factorisation operad let transport to the
single positions identify the fibre over every tuple with the product of the fibres over its
colours.  Then its homotopy category has tuples: objects over the colours of a tuple are the members
of an object over it, and maps to such an object are families of maps to its members.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.hasTuples_indexFunctor`
-/

universe w

open CategoryTheory SSet InfinityCat LanglandsStatement

namespace SatakeTheory

/-- **A family whose fibres are products by transport has tuples.** -/
theorem hasTuples_indexFunctor {M : SSet.{w}} {q : M ⟶ nerve FactorisationOperad.{w}}
    [InnerFibration q] (hq : IsCoCartesianFibration q)
    (h : ∀ Y : FactorisationOperad.{w}, HasProductFibre q (positionMap Y)) :
    HasTuples (indexFunctor q) := by
  have : Quasicategory M := quasicategory_of_innerFibration q
  refine ⟨fun f D hD => ?_, fun g hD hF E m hm φ hφ => ?_, fun Y => (h Y).exists_tuple⟩
  · subst hD
    exact hq.exists_isStronglyCocartesian D f
  · subst hD
    obtain ⟨Z, c, hc⟩ := hq.exists_isStronglyCocartesian _ g
    exact (h _).existsUnique hc hF hm φ hφ

end SatakeTheory
