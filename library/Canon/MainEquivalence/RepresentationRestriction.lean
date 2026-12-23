import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Restriction of representations

A map of prestacks `W ⟶ W'` composes with the maps from formal neighbourhoods to `W`, so the
sheaves on the spaces of maps to `W'` pull back to those of maps to `W`.  For the classifying
stacks of a homomorphism of groups this is restriction of representations.

## Main definitions

* `MainEquivalence.representationMap`: the map of the spaces of maps from formal neighbourhoods.
* `MainEquivalence.representationRestriction`: pullback of sheaves along it.

## Main results

* `MainEquivalence.representationPullback_restriction`: the sheaves pulled back from tuples are
  kept.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {W W' : Prestack k} (r : W ⟶ W')

/-- The map of the spaces of maps from formal neighbourhoods that composes with `r`. -/
def representationMap : representationPoints X W ⟶ representationPoints X W' :=
  mappingFibration.postcomp (operationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).map r.hom)

/-- **Restriction of representations**: pullback of sheaves along the map that composes maps from
formal neighbourhoods with `r`. -/
def representationRestriction : representationFamily X W' ⟶ representationFamily X W :=
  sheafFamily.pullback (representationMap X r).left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationMap X r))))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationMap X r))))

/-- Restriction lies over the operators. -/
theorem representationRestriction_proj :
    representationRestriction X r ≫ representationFamily.proj X W =
      representationFamily.proj X W' :=
  sheafFamily.pullback_proj _ _ _

/-- **Restriction keeps the sheaves pulled back from tuples.** -/
theorem representationPullback_restriction :
    representationPullback X W' ≫ representationRestriction X r = representationPullback X W :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (SatakeTheory.sheafFamilyPullback_comp (Over.w (representationMap X r)) _ _ _ _ _ _))

end MainEquivalence

end
