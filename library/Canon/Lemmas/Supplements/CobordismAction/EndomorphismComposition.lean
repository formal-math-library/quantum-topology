import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.LiftComposition

/-!
# The 2-endomorphisms of a space of objects are functorial

A commutative square from `p : E ⟶ D` to `p' : E' ⟶ D'` takes the 2-endomorphisms of the objects of
`E` to those of their images in `E'`.

## Main definition

* `Supplements.twoEndomorphismFamilies.postcomp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {E D E' D' : NUpleSimplicialSpace.{u} 3} {p : E ⟶ D} {p' : E' ⟶ D'} (e : E ⟶ E')
  (d : D ⟶ D') (h : p ≫ d = e ≫ p')

/-- The simplices of objects with a multi-index, after a map of targets. -/
abbrev mapFamilies : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤
    E'.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ :=
  (CategoryOfElements.map (e.app (op (zeroIndex 3)))).prod (𝟭 _)

/-- The constant families of a simplex of objects are natural in the target. -/
theorem postcomp_familyCells (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    (coherentNat.postcomp _ e).app _ ((familyCells E).obj a).2 =
      ((familyCells E').obj ((mapFamilies e).obj a)).2 := by
  refine (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  refine NatTrans.ext (funext fun l ↦ ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E'.map _) ?_)))
  exact SSet.yonedaEquiv_symm_comp _ _

/-- The map on 2-endomorphisms, naturally in the simplex of objects and the multi-index. -/
def postcompFamilies : familyCells E ⋙ lifts p loopedFamilyShape.ι familyShape.param ⟶
    mapFamilies e ⋙ familyCells E' ⋙ lifts p' loopedFamilyShape.ι familyShape.param where
  app a := liftSpace.postcomp e d h _ _ (postcomp_familyCells e a)
  naturality a b f := by
    have h₁ := ((familyCells E).map f).2
    have h₂ := ((familyCells E').map ((mapFamilies e).map f)).2
    exact liftSpace.restrict_postcomp e d h _ _ (familyParam.map _)
      (loopedFamilyShape.ι.naturality _).symm (familyShape.param.naturality _).symm h₁ h₂ _ _

/-- A commutative square takes the 2-endomorphisms of the objects of `E` to those of their images in
`E'`. -/
def twoEndomorphismFamilies.postcomp : twoEndomorphismFamilies p ⟶
    CategoryOfElements.map (e.app (op (zeroIndex 3))) ⋙ twoEndomorphismFamilies p' :=
  Functor.curry.map (postcompFamilies e d h)

end Supplements

end
