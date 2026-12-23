/-
Mirror images in the presented symmetric category.
-/
import Canon.Lemmas.Tangle.Ribbon.Dagger
import Canon.Lemmas.Tangle.Symmetric.Presented

/-!
# The presented symmetric category with adjoints

`TangleB.SymCat` is the quotient of the presented ribbon category in which a crossing is its own
inverse.  It inherits the adjoints and the pivot, so it is a dagger pivotal category with unitary
braiding and unitary twist.

## Main results

* `TangleB.SymCat.isUnitary_braiding`, `TangleB.SymCat.isUnitary_braidedTwist`: the braiding and the
  twist are unitary.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.SymCat

/-- The adjoints of a crossing and of the opposite crossing agree. -/
theorem map_dagger_eq {v w : RibbonCat} {f g : v ⟶ w} (h : Flip f g) :
    proj.map f† = proj.map g† := by
  cases h with
  | mk s t => exact (MonoidalQuotient.functor_map_eq (Flip.mk t s)).symm

/-- The adjoints of the presented ribbon category pass to the symmetric one. -/
instance : DaggerCategory SymCat := MonoidalQuotient.daggerCategory map_dagger_eq

instance : IsDaggerPivotal SymCat := MonoidalQuotient.isDaggerPivotal map_dagger_eq

/-- The projection from the presented ribbon category respects unitary morphisms. -/
theorem isUnitary_map {v w : RibbonCat} {f : v ⟶ w} (h : IsUnitary f) :
    IsUnitary (proj.map f) :=
  ⟨congrArg (Quot.mk _) h.hom_dagger_id, congrArg (Quot.mk _) h.dagger_hom_id⟩

/-- The braiding is unitary. -/
theorem isUnitary_braiding (v w : SymCat) : IsUnitary (β_ v w).hom :=
  isUnitary_map (RibbonCat.isUnitary_braiding v.as w.as)

/-- The twist is unitary. -/
theorem isUnitary_braidedTwist (w : SymCat) : IsUnitary (PivotalCategory.braidedTwist w) :=
  isUnitary_map (RibbonCat.isUnitary_braidedTwist w.as)

end TangleB.SymCat
