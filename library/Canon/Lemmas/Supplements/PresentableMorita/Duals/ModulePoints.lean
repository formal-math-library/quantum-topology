import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.InfinityCat.DualWords.SimplexEvaluation
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModuleWords
import Canon.Lemmas.InfinityCat.PrLTensor.PresheafFunctor
import Canon.Lemmas.Supplements.PresentableMorita.Duals.PointedFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.WordAlgebras

/-!
# The objects of an algebra and of its modules

The objects of an algebra in presentable infinity-categories form a monoidal infinity-category, and
the objects of a family of modules are left tensored over it.

## Main definitions

* `Supplements.algebraPoints`, `Supplements.modulePoints`: these objects.
* `Supplements.IsPointRestriction`: the map from the objects of modules to those of the algebra.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction

noncomputable section

namespace Supplements

/-- The objects of the members of families of presentable infinity-categories. -/
abbrev PrLModel.total (S : PrLModel) : SSet.{1} := catElements S.categories

/-- They lie over the families. -/
abbrev PrLModel.totalProj (S : PrLModel) : S.total ⟶ S.V := catElements.proj S.categories

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  (N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0})
  (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V)

/-- The values of the algebra of presheaves. -/
abbrev algebraValues : NDelta.{1} 1 ⟶ S.V := nerveMap algebraWords ≫ N₀ ≫ F.functor

/-- The values of the modules. -/
abbrev moduleValues : NDelta.{1} 1 ⊗ Δ[1] ⟶ S.V := nerveMap moduleWords ▷ Δ[1] ≫ Φ

/-- The objects of the algebra. -/
abbrev algebraPoints : SSet.{1} := pullback S.totalProj (algebraValues F N₀)

/-- They lie over the simplices. -/
abbrev algebraPointsProj : algebraPoints F N₀ ⟶ NDelta.{1} 1 := pullback.snd _ _

/-- The objects of the modules. -/
abbrev modulePoints : SSet.{1} := pullback S.totalProj (moduleValues Φ)

/-- They lie over the simplices and the parameter of the family. -/
abbrev modulePointsProj : modulePoints Φ ⟶ NDelta.{1} 1 ⊗ Δ[1] := pullback.snd _ _

/-- The map `r` takes the objects of the modules to those of the algebra, by the coCartesian
pushforward `ρ` along the maps that leave out the last letter. -/
structure IsPointRestriction (r : modulePoints Φ ⟶ algebraPoints F N₀)
    (ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total) : Prop where
  comp_proj : r ≫ algebraPointsProj F N₀ = modulePointsProj Φ ≫ fst _ _
  ι₀_comp : ι₀ ≫ ρ = pullback.fst _ _
  ι₁_comp : ι₁ ≫ ρ = r ≫ pullback.fst _ _
  comp_totalProj : ρ ≫ S.totalProj =
    lift ((modulePointsProj Φ ≫ fst _ _) ▷ Δ[1] ≫ moduleCylinder)
      (fst _ _ ≫ modulePointsProj Φ ≫ snd _ _) ≫ Φ
  isCoCartesianEdge (x : (modulePoints Φ) _⦋0⦌) : IsCoCartesianEdge S.totalProj
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ))

end Supplements

end
