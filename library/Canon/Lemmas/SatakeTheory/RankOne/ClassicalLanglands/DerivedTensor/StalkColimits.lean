import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Colimits of sheaves of modules, on stalks

Colimits of sheaves of modules are the sheafified colimits of presheaves, so passage to the
underlying abelian sheaf, and hence to a stalk, preserves them. Conversely a functor into sheaves
of modules preserves a colimit if it does so on every stalk. A functor to abelian groups that is
a pointwise cokernel of maps between functors preserving a colimit preserves it.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace SatakeTheory.RankOne.SheafOfModules

open _root_.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The underlying abelian sheaf preserves small colimits. -/
theorem preservesColimitsOfSize_toTopSheaf :
    PreservesColimitsOfSize.{u, u} (toTopSheaf R) := ⟨⟨fun {K} ↦ by
  let sh := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have : PreservesColimitsOfSize.{u, u} sh := adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (sh ⋙ toTopSheaf R) :=
    have : PreservesColimitsOfSize.{u, u}
        (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
      (sheafificationAdjunction _ _).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{u, u} (PresheafOfModules.toPresheaf.{u} R.obj ⋙
        presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
      comp_preservesColimits _ _
    @preservesColimits_of_natIso _ _ _ _ _ _
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm this
  have hc := colimit.isColimit (K ⋙ SheafOfModules.forget R)
  have : PreservesColimit ((K ⋙ SheafOfModules.forget R) ⋙ sh) (toTopSheaf R) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves sh hc)
      (isColimitOfPreserves (sh ⋙ toTopSheaf R) hc)
  exact @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ (toTopSheaf R)
    (Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor) this⟩⟩

end SatakeTheory.RankOne.SheafOfModules

end
