import Canon.Lemmas.PointedMorita.Proofs.StratifiedFamilies

/-!
# Copies of grids, as a functor of the stratification

Pairs of a map from a set of `r` copies of `ℝⁿ` to a finite set and of a grid over a stratification
form a category.  Its nerve is a functor of the number of copies and of the stratification, and the
copies of the boxes of the grids give a natural map to the operad of open subsets of the copies.

## Main definitions

* `FactorizationHomology.Stratification.gridNerve`: the nerves of the categories of grids.
* `FactorizationHomology.Stratification.grids`: grids, and maps out of sets of copies.
* `FactorizationHomology.Stratification.gridsToOpens`: the copies of the boxes of a grid.
-/

universe u

open CategoryTheory HigherCat Opposite TopologicalSpace InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ}

/-- The nerve of the category of grids over a stratification, as a functor.  Collapse maps act by
preimages. -/
def gridNerve (n m : ℕ) : (Stratification n m)ᵒᵖ ⥤ SSet.{u} where
  obj X := nerve (Grids.{u} X.unop)
  map f := nerveMap (gridsMap f.unop)
  map_id X := congrArg nerveMap (gridsMap_id X.unop)
  map_comp f g := congrArg nerveMap (gridsMap_comp g.unop f.unop)

/-- The product of the nerve of the pointed finite sets under the set of `r` copies of `ℝⁿ` and of
the nerve of the category of grids over a stratification, as a functor of `r` and of the
stratification. -/
def grids (n m : ℕ) : (SegalGamma × Stratification n m)ᵒᵖ ⥤ SSet.{u} :=
  Functor.prod' ((CategoryTheory.Prod.fst SegalGamma (Stratification n m)).op ⋙ gammaUnder.{u})
    ((CategoryTheory.Prod.snd SegalGamma (Stratification n m)).op ⋙ gridNerve.{u} n m) ⋙
      tensor SSet.{u}

/-- The natural map that sends a map out of the set of copies and a grid to the family of the copies
of the boxes of the grid, joined along the map. -/
def gridsToOpens (n m : ℕ) : grids.{u} n m ⟶ opens n m where
  app x := nerveProd _ _ ≫ nerveMap (copiesFam x.unop.1 x.unop.2)
  naturality x y f := by
    exact congrArg (fun F => nerveProd _ _ ≫ nerveMap F) (map_copiesFam f.unop.1 f.unop.2)

end FactorizationHomology.Stratification
