/-
Values of the functor constant at the unit on the cells of each dimension.
-/
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.PrTensor.Presentation

/-!
# Values of the functor constant at the unit

The functor constant at the unit sends every cell of every dimension to an iterated identity of
the unit.

## Main results

* `HigherCat.symmMonoidalFun.isEquivalentObj_objMap_strictify_unitObj`: the values of the functor
  constant at the unit.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open PrTensor.BrTensPresentation (arrowsOver)

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The identity arrow of `x`, in the space of all arrows, is the degenerate arrow on `x`. -/
theorem objMap_homSpaceArrow_idHom (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

/-- The identity arrow of `y`, in the space of all arrows over `φ`, is the degenerate arrow on
the image of `y`. -/
theorem objMap_arrowsOver_idHom {Y Z : NUpleSimplicialSpace.{u} (n + 1)} (φ : Y ⟶ Z) (y : Y.Obj) :
    objMap (arrowsOver φ y y) (Y.idHom y) = Z.idArrow (objMap φ y) :=
  (congrArg (objMap ((curryMap φ).app (op ⦋1⦌))) (objMap_homSpaceArrow_idHom Y y)).trans
    (objMap_idArrow φ y)

end NUpleSimplicialSpace

namespace symmMonoidalFun

variable {n m : ℕ}

/-- When the space `Φ` of the value of the point at `⟨1⟩` has one object `x₀`, the functor
constant at the unit sends every cell to every cell equivalent to the image of `x₀`. -/
theorem isEquivalentObj_objMap_strictify_unitObj
    (Φ : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} m)
    (hΦ : Subsingleton (Φ.obj ((pointGamma.{u} n).obj (1 : ℕ))).Obj)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : (A.obj (0 : ℕ)).Obj)
    (c : (Φ.obj (F.obj (1 : ℕ))).Obj) (x₀ : (Φ.obj ((pointGamma.{u} n).obj (1 : ℕ))).Obj)
    {a : (Φ.obj (A.obj (1 : ℕ))).Obj}
    (ha : IsEquivalentObj _
      (objMap (Φ.map ((unitTransFrom (pointGamma n) A e).app (1 : ℕ))) x₀) a) :
    IsEquivalentObj (Φ.obj ((resolution A).obj (1 : ℕ)))
      (objMap (Φ.map ((strictify (unitObj F A e)).app (1 : ℕ))) c)
      (objMap (Φ.map ((resolutionUnit A).app (1 : ℕ))) a) := by
  unfold unitObj
  rw [strictify_ofNatTrans, ← comp_unitTransFrom (toPointGamma F) A e]
  simp only [NatTrans.comp_app, Φ.map_comp]
  refine Eq.subst (motive := fun x => IsEquivalentObj _ x _) ?_ (isEquivalentObj_objMap
    (Φ.map ((resolutionUnit A).app (1 : ℕ))) ha)
  exact congrArg (objMap (Φ.map ((resolutionUnit A).app (1 : ℕ))))
    (congrArg (objMap (Φ.map ((unitTransFrom (pointGamma n) A e).app (1 : ℕ))))
      (Subsingleton.elim _ _))

/-- The levels of the point have one vertex. -/
theorem subsingleton_pointGamma_obj (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Subsingleton ((((pointGamma.{u} n).obj (1 : ℕ)).obj K) _⦋0⦌) :=
  subsingleton_vertices_of_isTerminal SSet.stdSimplex.isTerminalObj₀

/-- The map constant at the unit sends the object of the point to the image of the unit. -/
theorem objMap_unitTransFrom_app (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (e : (A.obj (0 : ℕ)).Obj) (x : ((pointGamma.{u} n).obj (1 : ℕ)).Obj) :
    objMap ((unitTransFrom (pointGamma n) A e).app (1 : ℕ)) x = gammaBase A e (1 : ℕ) :=
  (unitTransFrom_app_app (pointGamma n) A e (1 : ℕ) _ x).trans (unitCell_zeroIndex A e _)

end symmMonoidalFun

end HigherCat
