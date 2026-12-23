import Canon.ClassicalLanglands.ConstantScalars
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Hypercohomology.Flasque

/-!
# Maps linear over the constants at the generic point

A map of modules on an integral scheme that is linear over the constants alone, such as a
connection, still acts on the generic fibre, linearly over the constants, and carries stalks into
stalks.  A short exact sequence of modules stays exact over the constants.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (g : Y ⟶ Spec R)

instance preservesFiniteLimits_toConstantScalars :
    PreservesFiniteLimits (toConstantScalars g) := by
  have h₁ : PreservesFiniteLimits
      (toConstantScalars g ⋙ ClassicalLanglands.toAbelianSheaf R Y.toTopCat) :=
    inferInstanceAs (PreservesFiniteLimits (toAbSheaf (X := Y)))
  have : (ClassicalLanglands.toAbelianSheaf R Y.toTopCat ⋙
      sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) Ab.{u}).ReflectsIsomorphisms :=
    inferInstanceAs (sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u} R) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (forget₂ (ModuleCat.{u} R) Ab.{u})).ReflectsIsomorphisms
  have := reflectsIsomorphisms_of_comp (ClassicalLanglands.toAbelianSheaf R Y.toTopCat)
    (sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) Ab.{u})
  have h₂ : ReflectsFiniteLimits (ClassicalLanglands.toAbelianSheaf R Y.toTopCat) :=
    { reflects := fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms }
  exact @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _ (toConstantScalars g)
    (ClassicalLanglands.toAbelianSheaf R Y.toTopCat) h₁ h₂

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

end
