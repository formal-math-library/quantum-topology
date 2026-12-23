/-
Diagrams of finite families of locally presentable categories with a member for every unit box.
-/
import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Chains
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TotalDiagrams
import Canon.PrTensor.DeligneKelly

/-!
# Segal diagrams of grids

An algebra in the finite families of locally presentable linear categories is a diagram of the grids
in a product of simplices.  The family at a grid has a member for every unit box of the grid, and
the 1-cells over inert maps, which cut out a part of a grid, are equivalences from member to member.

## Main definitions

* `PrTensor.gridHom`: the morphism of `Δⁿ` that an edge of the nerve is.
* `PrTensor.unitBox`: the unit box of a grid with a given number.
* `PrTensor.IsSegalDiagram X`: the members of the families of `X` are those of the unit boxes.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve

namespace PrTensor

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- The morphism of `Δⁿ`, from the shape of the second grid to that of the first one, that an edge
of the nerve is. -/
def gridHom {s s' : (NDelta.over.{u} I) _⦋0⦌} (e : Edge s s') :
    DeltaN.of.{u} (gridShape s') ⟶ DeltaN.of (gridShape s) :=
  (nerve.homEquiv e).unop.left

/-- The unit boxes of a grid are numbered in lexicographic order. -/
def unitBox {m : ℕ} {S : Fin n → SimplexCategory} (h : m = DeltaN.numCells S) :
    Fin m ≃ DeltaN.Cell S :=
  (finCongr h).trans (DeltaN.cellEquiv S).symm

/-- A diagram `X` of finite families of locally presentable categories, indexed by the grids in a
product of simplices, *satisfies the Segal condition* if the family at a grid has a member for every
unit box of the grid, the 1-cell of a restriction of grids sends the unit boxes to those that they
are cut into, and it is given by an equivalence from member to member if the restriction is
inert. -/
structure IsSegalDiagram {k : Type u} [Field k]
    (X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)) : Prop where
  /-- The family at a grid has a member for every unit box of the grid. -/
  size_eq (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (X.obj s).size = DeltaN.numCells (gridShape s)
  /-- A member belongs, after a restriction, to the unit box that contains its own one. -/
  index_eq {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') (i : Fin (X.obj s).size) :
    ((X.map e).index i).map (unitBox (size_eq s')) =
      DeltaN.cutCell (gridHom e) (unitBox (size_eq s) i)
  /-- The 1-cell of an inert restriction is an equivalence from member to member. -/
  exists_equivalence {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s')
    (he : DeltaN.IsInert (gridHom e)) {i : Fin (X.obj s).size} {j : Fin (X.obj s').size}
    (h : (X.map e).index i = some j) :
    ∃ F : (X.obj s).cat i ⥤ (X.obj s').cat j, F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
      Nonempty ((X.map e).functor ⋙ Pi.eval _ j ≅ Pi.eval _ i ⋙ F)

end PrTensor
