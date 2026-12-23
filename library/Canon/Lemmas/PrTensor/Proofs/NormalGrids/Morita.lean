import Canon.Lemmas.PrTensor.Proofs.NormalGrids.CellData
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopCellData
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.VerticesLift

/-!
# Normal strings of grids

A string of grids is normal when its edges from each vertex to itself are identities, with identity
comparisons. Every string is isomorphic to a normal one, and the cells of braided tensor categories
are normal.

## Main definitions

* `BraidedDualizability.BrTensModel.constGrids`: the constant points of a diagram of strings of
  grids.
* `BraidedDualizability.BrTensModel.normalGrids`: the diagram of normal strings of Morita grids.
* `BraidedDualizability.BrTensModel.normalGridCellData`: its cells of braided tensor categories.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

variable {k : Type u} [Field k]

/-- The constant points of a diagram of strings of grids. -/
def constGrids (C : GridCondition k) : GridPointClass C.stringDiagram where
  mem {γ a q} x := ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)),
    x = constString L
  map_mem := fun _ _ _ ↦ by
    rintro _ ⟨L, rfl⟩
    exact ⟨_, restrictStrings_constString L _ _ _ _⟩

/-- Every string of grids is isomorphic to one with constant vertices. -/
theorem isNormalForm_constGrids (C : GridCondition k) : (constGrids C).IsNormalForm := by
  intro X x
  obtain ⟨y, u, hy, -⟩ := exists_lift_vertices (C := C) (m := X.1.card)
    (P := Fin (X.2.1.unop.len + 1)) (Q := Fin (X.2.2.1.unop.len + 1)) (κ := Empty)
    (P' := fun _ ↦ Empty) (Q' := fun _ ↦ Empty)
    (R := Fin (X.2.2.2.unop.len + 1)) id Function.injective_id
    (fun j ↦ j.elim) (fun j ↦ j.elim) x (fun i ↦ constString (x.1 i))
    (fun i ↦ (nonempty_iso_constString _).some.symm) fun _ j ↦ j.elim
  refine ⟨y, fun i ↦ ⟨x.1 (i.unop.toOrderHom 0), ?_⟩, ⟨u⟩⟩
  refine Eq.trans ?_ (hy (i.unop.toOrderHom 0))
  have hi : i.unop.toOrderHom = OrderHom.const _ (i.unop.toOrderHom 0) :=
    OrderHom.ext _ _ (funext fun q ↦ congrArg _ (Subsingleton.elim (α := Fin 1) q 0))
  exact (Functor.congr_obj (C.map_lengths X.1 X.2.1 X.2.2.1 i.unop) y).trans
    (congrArg (fun f ↦ (restrictVertices (C := C) f).obj y) hi)

variable (k) in
/-- The diagram of normal strings of Morita grids. -/
def normalGrids : GridDiagram.{u + 1} :=
  (constGrids (moritaGridCondition k)).diagram

variable (k) in
/-- The points of the cells of braided tensor categories are constant. -/
theorem hasCells_constGrids :
    GridPointClass.HasCells (topCellData k) (constGrids (moritaGridCondition k)) where
  obj _ := ⟨_, rfl⟩
  one _ := ⟨_, rfl⟩
  two _ := ⟨_, rfl⟩
  oneComp _ := ⟨_, rfl⟩
  twoHComp _ := ⟨_, rfl⟩
  twoComp _ := ⟨_, rfl⟩
  objProd _ := ⟨_, rfl⟩
  oneProd _ := ⟨_, rfl⟩
  exists_flip {_ _ _ P _} h := by
    obtain ⟨PC⟩ := exists_product_regular_of_isFlip h
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := oneProdCell_faces PC
    exact ⟨oneProdCell PC, ⟨_, rfl⟩, h₁, h₂, h₃, h₄.trans (objProdCell_swap P).symm, h₅⟩
  twoProd _ := ⟨_, rfl⟩

variable (k) in
/-- The cells of braided tensor categories in the diagram of normal strings. -/
def normalGridCellData : CellData4 (⊤ : PrTensor.SubBrTens k) (normalGrids k) :=
  GridPointClass.cellData (hasCells_constGrids k) (isNormalForm_constGrids _)

end BraidedDualizability.BrTensModel

end
