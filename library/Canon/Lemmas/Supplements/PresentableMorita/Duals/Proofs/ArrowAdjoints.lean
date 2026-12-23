import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.DeloopingCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MoritaPart

/-!
# Adjoints of 1-morphisms of Morita categories in a closed set

In the Morita category of the algebras with two multiplications a 1-morphism of a set that contains
the data of duals has adjoints on both sides, and these, with the sources and targets of their units
and counits, lie in the set again.

## Main results

* `Supplements.IsClosedUnderDuals.isAdjointIn_arrow`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.PointedMorita
open Canon (bindingShape bindingMap)
open StandardForms.AnySize (IsAdjointIn)

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}
  {hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)}
  {P : Set (SSet.π₀ (moritaLevel S 1 1 0))} (hP : IsClosedUnderDuals S hgood P)

/-- Restriction along an identity. -/
theorem restrictPoint_id {q : Canon.SegalGamma} {v : Canon.MultiSimplex 3}
    (x : ((S.moritaGamma 2).obj (q, op v)) _⦋0⦌) : S.restrictPoint (𝟙 v) x = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((S.moritaGamma 2).map_id (q, op v)) (op ⦋0⦌)) x

variable (S) in
/-- The Morita category, as a diagram of 3-fold simplicial spaces. -/
abbrev moritaDiagram : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3 := ofGammaSpace (S.moritaGamma 2)

/-- An operator on the cell of a 1-morphism is one on the 1-morphism. -/
theorem cellFace_toCells (t : bindingShape 1 0 ⟶ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌))
    (x : moritaLevel S 1 1 0 _⦋0⦌) :
    cellFace (k := 1) ((moritaDiagram S).obj (1 : ℕ)) t
        ((toCells S ((1 : ℕ) : SegalGamma) 1 0).app (op ⦋0⦌) x) =
      S.restrictPoint (t ≫ cellShapeHom 1 0) x :=
  restrictPoint_restrictPoint S t (cellShapeHom 1 0) x

include hP in
/-- The cells cut out of the cell of a 1-morphism lie in the set exactly when the 1-morphism
does. -/
theorem IsClosedUnderDuals.cellFace_toCells_mem_iff (x : moritaLevel S 1 1 0 _⦋0⦌) :
    (∀ t, SSet.π₀.mk (cellFace (k := 1) ((moritaDiagram S).obj (1 : ℕ)) t
        ((toCells S ((1 : ℕ) : SegalGamma) 1 0).app (op ⦋0⦌) x)) ∈ P) ↔ SSet.π₀.mk x ∈ P := by
  have h : ∀ g : bindingShape 1 0 ⟶ bindingShape 1 0, g = bindingMap (g 0) (𝟙 ⦋0⦌) := fun g => by
    funext i
    match i with
    | 0 => rfl
    | 1 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    | 2 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  constructor
  · intro H
    have := isIso_cellShapeHom 1 0
    have e := H (inv (cellShapeHom 1 0))
    rw [cellFace_toCells, IsIso.inv_hom_id, restrictPoint_id] at e
    exact e
  · intro H t
    rw [cellFace_toCells, h (t ≫ cellShapeHom 1 0)]
    exact hP.restrictPoint_mem H _

include hP in
/-- The cells cut out of an edge of cells lie in the set exactly when the edge comes from it. -/
theorem IsClosedUnderDuals.cellFace_mem_iff
    (y : levelPoint ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) 1) :
    (∀ t, SSet.π₀.mk (cellFace (k := 1) ((moritaDiagram S).obj (1 : ℕ)) t y) ∈ P) ↔
      SSet.π₀.mk y ∈ cellEdges P := by
  obtain ⟨x, rfl⟩ := surjective_toCells S ((1 : ℕ) : SegalGamma) 1 0 y
  exact (hP.cellFace_toCells_mem_iff x).trans mk_toCells_mem_cellEdges_iff.symm

/-- The pinned cells of the Morita category are pinned. -/
theorem isPinned_moritaCells (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)) :
    IsPinned (Bridge.pinned ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma))) :=
  have h := isSegalDiagram_bindingCells S hgood
  isPinned_pinned (h.row _) h.column

variable (S) in
/-- The cells of the Morita category are isomorphic to the cells read backwards. -/
abbrev reverseCells : reverseFirst.obj ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) ≅
    (moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma) :=
  (revMoritaCells S (n := 2) (j := 1) (by decide)).app ((1 : ℕ) : SegalGamma)

/-- Reading backwards commutes with the identification of 1-morphisms with edges. -/
theorem toCells_comp_reverseCells :
    toCells S ((1 : ℕ) : SegalGamma) 1 0 ≫ ((reverseCells S).hom.app (op ⦋1⦌)).app (op ⦋0⦌) =
      S.revLevel (cellDirection 1 3) (decide_eq_false (by decide)) _ _ ≫
        toCells S ((1 : ℕ) : SegalGamma) 1 0 :=
  revLevel_toCells (S := S) (cellDirection 1 3) (decide_eq_false (by decide))
    ((1 : ℕ) : SegalGamma) 1 0

include hP in
/-- Reading backwards in the direction of composition keeps the edges from the set. -/
theorem IsClosedUnderDuals.mapπ₀_reverseCells_mem :
    ∀ c ∈ cellEdges P, SSet.mapπ₀ (((reverseCells S).hom.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∈
      cellEdges P := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨x, rfl⟩ := c.mk_surjective
  refine ⟨SSet.mapπ₀ (S.revLevel (cellDirection 1 3) (decide_eq_false (by decide)) _ _)
    (SSet.π₀.mk x), ?_, ?_⟩
  · exact hP.reverse _ _ x hc
  · rw [← SSet.mapπ₀_comp_apply, ← toCells_comp_reverseCells]
    exact SSet.mapπ₀_comp_apply _ _ _

/-- The isomorphism of the cells with the cells read backwards is its own inverse. -/
theorem reverseCells_inv_app : ((reverseCells S).inv.app (op ⦋1⦌)).app (op ⦋0⦌) =
    ((reverseCells S).hom.app (op ⦋1⦌)).app (op ⦋0⦌) :=
  rfl

include hP in
/-- **Right adjoints in the set.** -/
theorem IsClosedUnderDuals.hasTriangleDataIn_right :
    HasTriangleDataIn ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) (cellEdges P) 1 2 :=
  hP.hasTriangleDataIn.reverse (reverseCells S) hP.mapπ₀_reverseCells_mem fun c hc => by
    rw [reverseCells_inv_app]
    exact hP.mapπ₀_reverseCells_mem c hc

include hP in
/-- The unit lies in the set. -/
theorem IsClosedUnderDuals.unit_mem (w : (((moritaDiagram S).obj (0 : ℕ)).obj
    (op (bindingShape 1 0))) _⦋0⦌) :
    SSet.π₀.mk ((((moritaDiagram S).map (SegalGamma.foldMorphism 0)).app
      (op (bindingShape 1 0))).app (op ⦋0⦌) w) ∈ P :=
  hP.tensor 0 w fun β => β.elim0

include hP in
/-- **Adjoints on both sides in the set.** -/
theorem IsClosedUnderDuals.isAdjointIn_arrow
    {c : SSet.π₀ ((((deloopingSpace (moritaDiagram S ⋙ underlyingSegal 3)).cells (1 + 1)) _⦋1⦌)
      _⦋0⦌)} (hc : c ∈ cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P (1 + 1)) :
    IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 1 2 2 3 c ∧
      IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) 2 3 1 2 c := by
  have key : ∀ {p q : Fin 5}, HasAdjunctionsIn ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma))
      (cellEdges P) p q → ∀ p' q' : Fin 5,
        IsAdjointIn (cellsWithin (moritaDiagram S) (κ := bindingShape 1 0) P) p q p' q' c :=
    fun H => isAdjointIn_of_pinned (A := moritaDiagram S) (P := P) (Q := cellEdges (S := S) P)
      (fun κ => (isNUpleSegal_moritaGamma S one_le_two hgood (1 : ℕ)).kanComplex_obj 0 κ.unop)
      hP.unit_mem hP.cellFace_mem_iff H hc
  exact ⟨key (hP.hasTriangleDataIn_right.hasAdjunctionsIn (isPinned_moritaCells hgood)) 2 3,
    key (hP.hasTriangleDataIn.hasAdjunctionsIn (isPinned_moritaCells hgood)) 1 2⟩

end Supplements
