import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.Supplements.PresentableMorita.Presentable

/-!
# Algebras on words and the objects of presentable infinity-categories

## Main definitions

* `Supplements.PrLModel.objects`: the objects of single presentable infinity-categories.
* `Supplements.lastEndWords`: the words of the algebra at the last end of a module.
* `Supplements.IsWordAlgebra`: algebras on words.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace Supplements

/-- The objects of single presentable infinity-categories. -/
abbrev PrLModel.objects (S : PrLModel) : SSet.{1} :=
  catElements (SSet.uliftFunctor.{2, 1}.map (underlying S.proj).ι ≫ S.categories)

/-- They lie over the presentable infinity-categories. -/
abbrev PrLModel.objectsProj (S : PrLModel) : S.objects ⟶ (underlying S.proj : SSet.{1}) :=
  catElements.proj _

/-- The words of the algebra at the last end of a module: the words over `[1]` that are constant at
the vertex `1`. -/
def lastEndWords : SimplexCategoryᵒᵖ ⥤ (Over (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ :=
  Functor.op
    { obj := fun k => Over.mk (Y := DeltaN.of fun _ : Fin 1 => k)
        (fun _ => k.const ⦋1⦌ 1 : _ ⟶ DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)
      map := fun f => Over.homMk (fun _ => f) rfl }

/-- The diagram `Φ` in `V` on the words over `I` is an algebra for `q`. -/
structure IsWordAlgebra {V : SSet.{1}} (q : V ⟶ NFin.{1}) {I : Fin 1 → SimplexCategory}
    (Φ : NDelta.over.{1} I ⟶ V) : Prop where
  comp_eq : Φ ≫ q = NDelta.overProj I ≫ NDelta.cut 1
  isCoCartesianEdge (e : (NDelta.over.{1} I) _⦋1⦌) :
    NDelta.IsInertEdge ((NDelta.overProj I).app _ e) → IsCoCartesianEdge q (Φ.app _ e)

end Supplements

end
