import Canon.Lemmas.Links3.Proofs.TensorMorita.CellData

/-!
# Strings as cells of the official presentation

A finite tensor category gives a string of level diagrams on `[0]` and a finite bimodule category
one on `[1]`.  If the space of all strings is the 3-category of finite tensor categories, then it
has an official presentation with these cells as labels.

## Main definitions

* `Published3.Links.MoritaStrings.objectOf`: the object that a string on `[0]` gives.
* `Published3.Links.MoritaStrings.edgeOf`: the edge that a string on `[1]` gives.

## Main result

* `Published3.Links.MoritaStrings.exists_presentation`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat Canon
open HigherCat.NUpleSimplicialSpace (objMap)
open Canon.MultiSimplicialSpace (Object Hom Simplices sliceMap)
open Canon.GammaSpace (anchorObj anchorSimplex)

namespace Published3.Links.MoritaStrings

open TensorMoritaModel

/-- The object that a string of length zero on `[0]` gives in the space of a diagram of strings. -/
def objectOf (P : TensorMoritaDiagram) (x : P.cat 1 0 0) :
    ((ofGammaSpace P.moritaSpace).obj (1 : ℕ)).Obj :=
  Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
    (anchorObj (X := P.stringSpace) (m := 1) (objPoint x))

/-- The edge that a string of length zero on `[1]` gives in the space of a diagram of strings. -/
def edgeOf (P : TensorMoritaDiagram) (x : P.cat 1 1 0) :
    (((ofGammaSpace P.moritaSpace).obj (1 : ℕ)).curry.obj (op ⦋1⦌)).Obj :=
  objMap ((sliceIso _).hom.app (op ⦋1⦌))
    (Object.map (sliceMap ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1)) (op ⦋1⦌))
      (anchorSimplex (X := P.stringSpace) (m := 1) (objPoint x)))

/-- A strict morphism and its image in the space of arrows have the same underlying edge. -/
theorem objMap_homSpaceArrow_homTo {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x y : X.Obj)
    (z : (Hom x y).Object) :
    objMap (TCPresentation.homSpaceArrow X x y) (objMap (homTo X x y) z) =
      objMap ((sliceIso X).hom.app (op ⦋1⦌)) z.1 :=
  congrArg (fun φ => φ.app (op ⦋0⦌) z)
    (hoPullback.lift_fst (homι_sliceIso_ends_app x y (op (zeroIndex n))))

variable (k : Type) [Field k] [PerfectField k]

/-- **The diagram of strings of the Morita 3-category.** If its space is the 3-category of finite
tensor categories, then it has a presentation in which the object of a finite tensor category and
the edge of a finite bimodule category are those of their strings. -/
theorem exists_presentation
    (h : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace (moritaStrings k).moritaSpace)) :
    ∃ Q : TCPresentation k (ofGammaSpace (moritaStrings k).moritaSpace),
      (∀ C, Q.obj C = objectOf (moritaStrings k) C.toOther.moritaObj) ∧
        ∀ {C D} (M : FinBimodCat k C D), objMap (TCPresentation.homSpaceArrow _ _ _) (Q.one M) =
          edgeOf (moritaStrings k) M.toOther.moritaEdge := by
  obtain ⟨Q, hQ⟩ := TensorMoritaCellData.exists_presentation_moritaCellData k h
  refine ⟨Q, fun C => congrArg (fun L => Labels.obj L C) hQ, fun {C D} M => ?_⟩
  change objMap (TCPresentation.homSpaceArrow _ _ _) ((presentationLabels Q).one M) = _
  rw [hQ]
  exact objMap_homSpaceArrow_homTo _ _ _ _

end Published3.Links.MoritaStrings
