import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# The underlying category inside a coherent nerve

The morphisms of the ordinary category under a simplicial category are its constant simplices of
maps, so that the nerve of this category maps to the coherent nerve. A coherent inclusion is a
functor into the underlying category, and a coherent projection restricts to a functor on it.

## Main definitions

* `Canon.CoherentInclusion.ofUnderlying`: the inclusion of the underlying category.
* `Canon.CoherentInclusion.toUnderlying`, `Canon.CoherentProjection.underlying`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

variable (C : Type) [EnrichedCategory SSet.{0} C]

/-- The underlying category, included by its constant simplices of maps. -/
def CoherentInclusion.ofUnderlying : CoherentInclusion C (ForgetEnrichment SSet.{0} C) where
  obj X := ForgetEnrichment.to SSet.{0} X
  map f L := (ForgetEnrichment.homTo SSet.{0} f).app L PUnit.unit
  map_restrict f _ _ u :=
    (NatTrans.naturality_apply (ForgetEnrichment.homTo SSet.{0} f) u PUnit.unit).symm
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

variable {C} {D : Type} [Category.{0} D]

/-- A coherent inclusion as a functor into the underlying category. -/
def CoherentInclusion.toUnderlying (G : CoherentInclusion C D) :
    D ⥤ ForgetEnrichment SSet.{0} C where
  obj x := ForgetEnrichment.of SSet.{0} (G.obj x)
  map f := ForgetEnrichment.homOf SSet.{0}
    { app := fun L ↦ ↾fun _ ↦ G.map f L
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (G.map_restrict f u).symm }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ G.map_id x L)
  map_comp f g := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    G.map_comp f g L)

/-- A coherent projection on the underlying category. -/
def CoherentProjection.underlying (P : CoherentProjection C D) :
    ForgetEnrichment SSet.{0} C ⥤ D where
  obj X := P.obj (ForgetEnrichment.to SSet.{0} X)
  map f := P.map ((CoherentInclusion.ofUnderlying C).map f (op ⦋0⦌))
  map_id _ := P.map_id _ _
  map_comp _ _ := P.map_comp _ _

end Canon
