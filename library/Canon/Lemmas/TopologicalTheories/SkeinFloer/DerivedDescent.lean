/-
The cohomology sheaves of a derived inverse image.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ConnectedFibreDescent
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.MicrolocalSheaf.MicroSupport

/-!
# Cohomology sheaves of a derived inverse image

Inverse image is exact, so it commutes with cohomology sheaves.

## Main results

* `FarTopology.SkeinFloer.homologyInverseImageIso`: the isomorphism.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite TopCat TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} (g : X ⟶ Y)

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} R) Y)]

/-- The cohomology sheaves of a derived inverse image are the inverse images of the cohomology
sheaves. -/
def homologyInverseImageIso (P : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) Y)) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj ((derivedInverseImage R g).obj P) ≅
      pulledSheaf g ((DerivedCategory.homologyFunctor _ i).obj P) :=
  ((TopCat.Sheaf.pullback (ModuleCat.{u} R) g).mapDerivedHomologyIso i).app P

end FarTopology.SkeinFloer
