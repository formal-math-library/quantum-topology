import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.ShortChains
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint

/-!
# Points of a collage of presentable categories over short chains

The cells of a collage over the steps of a chain of two, three or four elements are those of a
point, and morphisms between such cells are those of a morphism of points.

## Main results

* `PrTensor.exists_spine_eq`: every family of cells over the steps of `{0, …, r}` is that of a
  point.
* `PrTensor.isEquivalence_cellFunctor`: points over a chain of two elements are cells.
-/

universe w

open CategoryTheory BraidedDualizability.TensModel
open BraidedDualizability.BrTensModel (CollagePoints CollageArrow)
open BraidedDualizability.TensModel.CollagePoint (spine)
open ComparisonTheorems.TCPresentation (chainTriple chainQuadruple zero_le_one_three one_le_two_three
  zero_le_one_four one_le_two_four two_le_three_four)

namespace PrTensor

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B : Collage k P}

/-- Every family of cells over the steps of `{0, …, r}` is that of a point. -/
theorem exists_spine_eq {r : ℕ} {B : Collage k (Fin (r + 1))}
    (s : ∀ t : Fin r, B.Cell t.castSucc t.succ Fin.castSucc_lt_succ.le) :
    ∃ e, (spine B).obj e = s := by
  let o (i : Fin (r + 1)) : CollagePoints B := ⟨i⟩
  let S : ∀ t : Fin r, o t.castSucc ⟶ o t.succ := fun t => ⟨Fin.castSucc_lt_succ.le, s t⟩
  have h : (OrderFamily.spine o).obj ((OrderFamily.ofSpine o).obj S) = S :=
    Functor.congr_obj (OrderFamily.ofSpine_comp_spine o) S
  exact ⟨CollagePoint.ofFamily ((OrderFamily.ofSpine o).obj S), funext fun t =>
    congrArg CollageArrow.cell (congrFun h t)⟩

/-- A cell over the step of a chain of two elements is that of a point. -/
theorem exists_point_cell_eq (y : Fin 2 →o P)
    (X : B.Cell (y 0) (y 1) (y.monotone (zero_le_one (α := Fin 2)))) :
    ∃ e : CollagePoint (B.restrict y), e.cell 0 1 zero_le_one = X := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict y) (Fin.cons X Fin.elim0)
  exact ⟨e, congrFun he 0⟩

/-- Cells over the steps of a chain of three elements are those of a point. -/
theorem exists_point_cell_eq₂ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h') : ∃ e : CollagePoint (B.restrict (chainTriple h h')),
      e.cell 0 1 zero_le_one_three = X ∧ e.cell 1 2 one_le_two_three = Y := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict (chainTriple h h'))
    (Fin.cons X (Fin.cons Y Fin.elim0))
  exact ⟨e, congrFun he 0, congrFun he 1⟩

/-- Cells over the steps of a chain of four elements are those of a point. -/
theorem exists_point_cell_eq₃ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : B.Cell i j h) (Y : B.Cell j l h') (Z : B.Cell l p h'') :
    ∃ e : CollagePoint (B.restrict (chainQuadruple h h' h'')), e.cell 0 1 zero_le_one_four = X ∧
      e.cell 1 2 one_le_two_four = Y ∧ e.cell 2 3 two_le_three_four = Z := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict (chainQuadruple h h' h''))
    (Fin.cons X (Fin.cons Y (Fin.cons Z Fin.elim0)))
  exact ⟨e, congrFun he 0, congrFun he 1, congrFun he 2⟩

/-- A morphism between cells over the step of a chain of two elements is that of a morphism of
points. -/
theorem exists_app_eq {y : Fin 2 →o P} (e e' : CollagePoint (B.restrict y))
    (f : e.cell 0 1 zero_le_one ⟶ e'.cell 0 1 zero_le_one) :
    ∃ u : e ⟶ e', u.app 0 1 zero_le_one = f := by
  obtain ⟨u, hu⟩ := (spine (B.restrict y)).map_surjective
    (show (spine (B.restrict y)).obj e ⟶ (spine (B.restrict y)).obj e' from Fin.cons f Fin.rec0)
  exact ⟨u, congrFun hu 0⟩

/-- Morphisms between cells over the steps of a chain of three elements are those of a morphism of
points. -/
theorem exists_app_eq₂ {y : Fin 3 →o P} (e e' : CollagePoint (B.restrict y))
    (f : e.cell 0 1 zero_le_one_three ⟶ e'.cell 0 1 zero_le_one_three)
    (g : e.cell 1 2 one_le_two_three ⟶ e'.cell 1 2 one_le_two_three) :
    ∃ u : e ⟶ e', u.app 0 1 zero_le_one_three = f ∧ u.app 1 2 one_le_two_three = g := by
  obtain ⟨u, hu⟩ := (spine (B.restrict y)).map_surjective
    (show (spine (B.restrict y)).obj e ⟶ (spine (B.restrict y)).obj e' from
      Fin.cons f (Fin.cons g Fin.rec0))
  exact ⟨u, congrFun hu 0, congrFun hu 1⟩

/-- There are points over each element. -/
theorem exists_point (B : Collage k P) (i : P) :
    Nonempty (CollagePoint (B.restrict (OrderHom.const (Fin 1) i))) :=
  let ⟨e, _⟩ := exists_spine_eq (B := B.restrict (OrderHom.const (Fin 1) i)) Fin.rec0
  ⟨e⟩

/-- There are morphisms between any two points over an element. -/
theorem exists_hom {i : P} (e e' : CollagePoint (B.restrict (OrderHom.const (Fin 1) i))) :
    Nonempty (e ⟶ e') :=
  let ⟨u, _⟩ := (spine (B.restrict (OrderHom.const (Fin 1) i))).map_surjective
    (show (spine (B.restrict (OrderHom.const (Fin 1) i))).obj e ⟶
      (spine (B.restrict (OrderHom.const (Fin 1) i))).obj e' from Fin.rec0)
  ⟨u⟩

/-- Points over a chain of two elements are cells. -/
theorem isEquivalence_cellFunctor (B : Collage k P) (y : Fin 2 →o P) :
    (CollagePoint.cellFunctor (B.restrict y) 0 1 zero_le_one).IsEquivalence where
  faithful := ⟨fun {e e'} u v h => (spine (B.restrict y)).map_injective
    (funext fun t => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      exact h)⟩
  full := ⟨fun {e e'} f => exists_app_eq e e' f⟩
  essSurj := ⟨fun X => let ⟨e, he⟩ := exists_point_cell_eq y X; ⟨e, ⟨eqToIso he⟩⟩⟩

end PrTensor
