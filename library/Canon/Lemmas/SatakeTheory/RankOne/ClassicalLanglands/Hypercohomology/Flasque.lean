import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Mathlib.Topology.Sheaves.Flasque

/-!
# Hypercohomology of complexes of flasque sheaves

Flasque sheaves of `k`-modules are adapted to global sections, so the hypercohomology of a
bounded below complex of flasque sheaves is the cohomology of its complex of global sections.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace SatakeTheory.RankOne.ClassicalLanglands

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The underlying sheaves of abelian groups. -/
abbrev toAbelianSheaf : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  sheafCompose _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

instance preservesFiniteLimits_toAbelianSheaf : PreservesFiniteLimits (toAbelianSheaf k X) := by
  have h₁ : PreservesFiniteLimits (toAbelianSheaf k X ⋙
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
        (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{u} k) AddCommGrpCat.{u}).obj
          (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})))
  have h₂ : ReflectsFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    { reflects := fun J _ _ => inferInstance }
  exact @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _ (toAbelianSheaf k X)
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) h₁ h₂

end SatakeTheory.RankOne.ClassicalLanglands

end
