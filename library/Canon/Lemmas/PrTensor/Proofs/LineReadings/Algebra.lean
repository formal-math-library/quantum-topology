/-
Diagrams of finite families of locally presentable categories that are written by a collage.
-/
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Chains
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TotalDiagrams
import Canon.PrTensor.DeligneKelly

/-!
# Diagrams that are written by a collage

A diagram of the chains of elements of `[N]` in the finite families of locally presentable linear
categories is written by a collage on `[N]` when the family at a chain consists of the categories of
cells over the steps of the chain and the restriction along a map of chains is that of points of the
collage.

## Main definitions

* `PrTensor.PointReading B X`: the diagram `X` is written by the collage `B`.
-/

universe w

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open BraidedDualizability.TensModel (Collage CollagePoint)
open BraidedDualizability.TensModel.CollagePoint (cellFunctor)
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans chain chainLength chainShape)

namespace PrTensor

variable {k : Type w} [Field k] {N : ℕ}

/-- A *reading of the members* of a diagram `X` of finite families of locally presentable
categories, indexed by the chains of elements of `[N]`, for a collage `B` on `[N]`: the family at a
chain has a member for every step of the chain, which is equivalent to the category of cells of `B`
over that step. -/
structure CellReading (B : Collage k (Fin (N + 1)))
    (X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)) where
  /-- The family at a chain has a member for every step of the chain. -/
  size_eq (s : (chainShape.{w + 2} N) _⦋0⦌) : (X.obj s).size = chainLength s
  /-- The functor from the cells over a step of a chain to the corresponding member. -/
  cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    (B.restrict (chain s)).Cell (Fin.cast (size_eq s) i).castSucc (Fin.cast (size_eq s) i).succ
      Fin.castSucc_lt_succ.le ⥤ (X.obj s).cat i
  /-- The functor is cocontinuous and linear. -/
  isCocontinuousLinear_cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    IsCocontinuousLinear k (cell s i)
  /-- The functor is an equivalence. -/
  isEquivalence_cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    (cell s i).IsEquivalence

/-- The functor from the points of a collage to the products of categories equivalent to the
categories of cells over the steps is an equivalence. -/
theorem isEquivalence_pi' {r n : ℕ} (B : Collage k (Fin (r + 1))) (h : n = r)
    {T : Fin n → Type (w + 1)} [∀ i, Category.{w} (T i)]
    (c : ∀ i : Fin n, B.Cell (Fin.cast h i).castSucc (Fin.cast h i).succ
      Fin.castSucc_lt_succ.le ⥤ T i) (hc : ∀ i, (c i).IsEquivalence) :
    (Functor.pi' fun i => cellFunctor B _ _ _ ⋙ c i).IsEquivalence := by
  subst h
  exact inferInstanceAs (CollagePoint.spine B ⋙ Functor.pi c).IsEquivalence

namespace CellReading

variable {B : Collage k (Fin (N + 1))} {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)}
  (ρ : CellReading B X)

/-- The functor from the points of the collage over a chain to the product of the family at the
chain, which takes the cells of a point over the steps. -/
def spine (s : (chainShape.{w + 2} N) _⦋0⦌) :
    (pointDiagram B).obj s ⥤ (totalDiagram X).obj s :=
  Functor.pi' fun i => cellFunctor (B.restrict (chain s)) _ _ _ ⋙ ρ.cell s i

/-- The functor from points to spines is an equivalence. -/
theorem isEquivalence_spine (s : (chainShape.{w + 2} N) _⦋0⦌) : (ρ.spine s).IsEquivalence :=
  isEquivalence_pi' (B.restrict (chain s)) (ρ.size_eq s) (ρ.cell s) (ρ.isEquivalence_cell s)

end CellReading

/-- A diagram `X` of finite families of locally presentable categories, indexed by the chains of
elements of `[N]`, is *written* by a collage `B` on `[N]` when its members are read as categories of
cells of `B` and its 1-cells as the restrictions of points of `B`: applied to the spine of a point,
the 1-cell of a map of chains gives the spine of the restriction of the point, compatibly with
composition. -/
structure PointReading (B : Collage k (Fin (N + 1)))
    (X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)) extends CellReading B X where
  /-- The 1-cell of a map of chains restricts points. -/
  restrictIso {s s' : (chainShape.{w + 2} N) _⦋0⦌} (e : Edge s s') :
    toCellReading.spine s ⋙ (totalDiagram X).map e ≅
      (pointDiagram B).map e ⋙ toCellReading.spine s'
  /-- The reading of the 1-cells is compatible with composition. -/
  restrictIso_comp {s s' s'' : (chainShape.{w + 2} N) _⦋0⦌} {e : Edge s s'} {f : Edge s' s''}
    {g : Edge s s''} (t : Edge.CompStruct e f g) (p : (pointDiagram B).obj s) :
    ((totalDiagram X).comp t).hom.app ((toCellReading.spine s).obj p) ≫ (restrictIso g).hom.app p =
      ((totalDiagram X).map f).map ((restrictIso e).hom.app p) ≫
        (restrictIso f).hom.app (((pointDiagram B).map e).obj p) ≫
          (toCellReading.spine s'').map (((pointDiagram B).comp t).hom.app p)

/-- The spines of points, as a transformation of diagrams of categories. -/
@[simps]
def PointReading.trans {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)} (ρ : PointReading B X) :
    CatTrans (pointDiagram B) (totalDiagram X) where
  app := ρ.spine
  naturality := ρ.restrictIso
  naturality_comp := ρ.restrictIso_comp

end PrTensor
