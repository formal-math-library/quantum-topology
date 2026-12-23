/-
The projections of the two models of the relative nerve.
-/
import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve

/-!
# The projection of a relative nerve

`Canon.RelativeNerve.baseNerve` sends a simplex of a relative nerve to its chain of arrows in the
index category, which lies in `Type`, while the diagram has values in any universe.  The official
projection `Export.relativeNerve.proj` asks for an index category in the universe of the values.  So
they are compared for the lifted index category.

## Main definitions

* `Published3.Links.RelativeNerveProjection.nerveIso`: the nerve of the lifted category.
* `Published3.Links.RelativeNerveProjection.totalIso`: the relative nerve over the lifted category.

## Main results

* `Published3.Links.RelativeNerveProjection.totalIso_hom_proj`: the projections agree.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Published3.Links.RelativeNerveProjection

open Canon (relativeNerve)

variable {I : Type} [SmallCategory I] (G : I ⥤ SSet.{u})

variable (I) in
/-- The nerve of the index category, lifted to the universe of the values. -/
def nerveIso : nerve (AsSmall.{u} I) ≅ SSet.uliftFunctor.{u, 0}.obj (nerve I) where
  hom := { app := fun _ => ↾fun b => ⟨b ⋙ AsSmall.down⟩ }
  inv := { app := fun _ => ↾fun b => b.down ⋙ AsSmall.up }

/-- The diagram over the lifted index category. -/
abbrev lifted : AsSmall.{u} I ⥤ SSet.{u} :=
  AsSmall.down.{0, 0, u} ⋙ G

/-- The simplices of the relative nerve do not change when the index category is lifted. -/
def liftIso : relativeNerve G ≅ relativeNerve (lifted G) where
  hom := { app := fun _ => ↾fun s => ⟨s.base ⋙ AsSmall.up, s.fibre, s.compat⟩ }
  inv := { app := fun _ => ↾fun s => ⟨s.base ⋙ AsSmall.down, s.fibre, s.compat⟩ }

/-- The relative nerve as the official one over the lifted index category. -/
def totalIso : relativeNerve G ≅ Export.relativeNerve (lifted G) :=
  liftIso G ≪≫ Export.RelativeNerve.comparison (lifted G)

/-- **Projections.** The projection of a relative nerve to the nerve of its index category is the
official one over the lifted index category. -/
theorem totalIso_hom_proj :
    (totalIso G).hom ≫ Export.relativeNerve.proj (lifted G) ≫ (nerveIso I).hom =
      Canon.RelativeNerve.baseNerve G :=
  rfl

end Published3.Links.RelativeNerveProjection

end
