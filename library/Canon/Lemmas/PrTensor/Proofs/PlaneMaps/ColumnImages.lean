import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.CompositeImages
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.Images
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.ShortGrids

/-!
# Images of composites in the columns of a plane

A map of points of planes that is given on cells carries the composites and units of cells in the
second direction to composites and units.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells.columnImages`: the images of composites in a
  column, with their laws.
-/

universe u

open CategoryTheory ComparisonTheorems.TCPresentation

noncomputable section

namespace BraidedDualizability.BrTensModel.PlaneTrans.OnCells

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}
  {Φ : PlaneTrans A B} (F : Φ.OnCells)

/-- The images of composites in a column: those of the points over a chain of two elements of `P`
and a chain of three elements of `Q`. -/
inductive ColumnImage {i j : P} (h : i ≤ j) {p q l : Q} (g : p ≤ q) (g' : q ≤ l) :
    ∀ {X : A.Cell i j h p q g} {Y : A.Cell i j h q l g'} {Z : A.Cell i j h p l (g.trans g')}
      (_ : (A.col i j h).mul g g' X Y ≅ Z) (_ : (B.col i j h).mul g g' ((F.app h g).obj X)
        ((F.app h g').obj Y) ≅ (F.app h (g.trans g')).obj Z), Prop
  | mk (e : PlanePoint (A.restrict (chainPair h) (chainTriple g g'))) : ColumnImage h g g'
      (e.vcompIso zero_le_one_three one_le_two_three zero_le_one)
      ((F.imagePoint _ _ e).vcompIso zero_le_one_three one_le_two_three zero_le_one)

/-- The images of units in a column: those of the points over a chain of two elements of `P` and an
element of `Q`. -/
inductive ColumnUnitImage {i j : P} (h : i ≤ j) (p : Q) :
    ∀ {Z : A.Cell i j h p p le_rfl} (_ : (A.col i j h).unit p ≅ Z)
      (_ : (B.col i j h).unit p ≅ (F.app h le_rfl).obj Z), Prop
  | mk (e : PlanePoint (A.restrict (chainPair h) (OrderHom.const (Fin 1) p))) :
      ColumnUnitImage h p (e.vunitIso 0 zero_le_one) ((F.imagePoint _ _ e).vunitIso 0 zero_le_one)

section

variable {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) (e : PlanePoint (A.restrict x y))
  {i j : Fin (r + 1)} (h : i ≤ j)

/-- The composites in the columns of a point have those of its image as images. -/
theorem columnImage {a b c : Fin (s + 1)} (g : a ≤ b) (g' : b ≤ c) :
    F.ColumnImage (x.monotone h) (y.monotone g) (y.monotone g') (e.vcompIso g g' h)
      ((F.imagePoint x y e).vcompIso g g' h) := by
  have key : ∀ (x : Fin 2 →o P) (y : Fin 3 →o Q) (e : PlanePoint (A.restrict x y)),
      F.ColumnImage (x.monotone zero_le_one) (y.monotone zero_le_one_three)
        (y.monotone one_le_two_three)
        (e.vcompIso zero_le_one_three one_le_two_three zero_le_one)
        ((F.imagePoint x y e).vcompIso zero_le_one_three one_le_two_three zero_le_one) := by
    intro x y e
    obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair x
    obtain ⟨p, q, l, g, g', rfl⟩ := exists_eq_chainTriple y
    exact ⟨e⟩
  have e₁ := F.imagePoint_vcompIso x y (chainPair h) (chainTriple g g') e zero_le_one
    zero_le_one_three one_le_two_three
  exact e₁ ▸ key (x.comp (chainPair h)) (y.comp (chainTriple g g'))
    ((restrictChains A x y (chainPair h) (chainTriple g g')).obj e)

/-- The units in the columns of a point have those of its image as images. -/
theorem columnUnitImage (a : Fin (s + 1)) :
    F.ColumnUnitImage (x.monotone h) (y a) (e.vunitIso a h)
      ((F.imagePoint x y e).vunitIso a h) := by
  have key : ∀ (x : Fin 2 →o P) (p : Q)
      (e : PlanePoint (A.restrict x (OrderHom.const (Fin 1) p))),
      F.ColumnUnitImage (x.monotone zero_le_one) p (e.vunitIso 0 zero_le_one)
        ((F.imagePoint x _ e).vunitIso 0 zero_le_one) := by
    intro x p e
    obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair x
    exact ⟨e⟩
  have e₁ := F.imagePoint_vunitIso x y (chainPair h) (OrderHom.const (Fin 1) a) e zero_le_one 0
  exact e₁ ▸ key (x.comp (chainPair h)) (y a)
    ((restrictChains A x y (chainPair h) (OrderHom.const (Fin 1) a)).obj e)

end

/-- The images of composites and units in a column, with their laws. -/
def columnImages {i j : P} (h : i ≤ j) :
    CompositeImages (B := A.col i j h) (B' := B.col i j h) fun _ _ g => F.app h g where
  IsImage g g' _ _ _ := F.ColumnImage h g g'
  IsUnitImage {p _} := F.ColumnUnitImage h p
  exists_image g g' X Y := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainPair h) (chainTriple g g'))
      (Fin.cons (Fin.cons X finZeroElim) (Fin.cons (Fin.cons Y finZeroElim) finZeroElim))
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one_three = X := congrFun (congrFun he 0) 0
    obtain rfl : e.cell 0 1 zero_le_one 1 2 one_le_two_three = Y := congrFun (congrFun he 1) 0
    exact ⟨_, _, _, ⟨e⟩⟩
  exists_unitImage p := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainPair h) (OrderHom.const (Fin 1) p)) finZeroElim
    exact ⟨_, _, _, ⟨e⟩⟩
  naturality g g' := by
    rintro X₁ X₂ Y₁ Y₂ Z₁ Z₂ c₁ c₂ c₁' c₂' ⟨e₁⟩ ⟨e₂⟩ f f'
    obtain ⟨u, hu⟩ := (PlanePoint.spine _).map_surjective (show (PlanePoint.spine _).obj e₁ ⟶
      (PlanePoint.spine _).obj e₂ from
        Fin.cons (Fin.cons f finZeroElim) (Fin.cons (Fin.cons f' finZeroElim) finZeroElim))
    obtain rfl : (u.app 0 1 zero_le_one_three).app 0 1 zero_le_one = f := congrFun (congrFun hu 0) 0
    obtain rfl : (u.app 1 2 one_le_two_three).app 0 1 zero_le_one = f' := congrFun (congrFun hu 1) 0
    obtain ⟨w, hw⟩ := F.exists_imageHom _ _ u
    have e₃ := w.vcomp_comm zero_le_one_three one_le_two_three zero_le_one
    rw [hw, hw, hw] at e₃
    exact e₃.symm.trans (congrArg (fun v => _ ≫ (F.app h _).map v) ((Iso.eq_inv_comp _).2
      (u.vcomp_comm zero_le_one_three one_le_two_three zero_le_one)))
  unit_naturality := by
    rintro i Z₁ Z₂ c₁ c₂ c₁' c₂' ⟨e₁⟩ ⟨e₂⟩
    obtain ⟨u, -⟩ := (PlanePoint.spine _).map_surjective (show (PlanePoint.spine _).obj e₁ ⟶
      (PlanePoint.spine _).obj e₂ from finZeroElim)
    obtain ⟨w, hw⟩ := F.exists_imageHom _ _ u
    have e₃ := w.vunit_comm 0 zero_le_one
    rw [hw] at e₃
    exact (congrArg (fun v => _ ≫ (F.app h _).map v) ((Iso.inv_comp_eq _).2
      (u.vunit_comm 0 zero_le_one).symm)).trans e₃
  exists_assoc g g' g'' X Y Z := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainPair h) (chainQuadruple g g' g''))
      (Fin.cons (Fin.cons X finZeroElim) (Fin.cons (Fin.cons Y finZeroElim)
        (Fin.cons (Fin.cons Z finZeroElim) finZeroElim)))
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one_four = X := congrFun (congrFun he 0) 0
    obtain rfl : e.cell 0 1 zero_le_one 1 2 one_le_two_four = Y := congrFun (congrFun he 1) 0
    obtain rfl : e.cell 0 1 zero_le_one 2 3 two_le_three_four = Z := congrFun (congrFun he 2) 0
    exact ⟨_, _, _, _, _, _, _, _, _, _, _,
      F.columnImage _ _ e zero_le_one zero_le_one_four one_le_two_four,
      F.columnImage _ _ e zero_le_one one_le_two_four two_le_three_four,
      F.columnImage _ _ e zero_le_one (zero_le_one_four.trans one_le_two_four) two_le_three_four,
      F.columnImage _ _ e zero_le_one zero_le_one_four (one_le_two_four.trans two_le_three_four),
      e.vcompIso_assoc zero_le_one_four one_le_two_four two_le_three_four zero_le_one,
      (F.imagePoint _ _ e).vcompIso_assoc zero_le_one_four one_le_two_four two_le_three_four
        zero_le_one⟩
  exists_lu g X := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    exact ⟨_, _, _, _, _, F.columnUnitImage _ _ e zero_le_one 0,
      F.columnImage _ _ e zero_le_one le_rfl zero_le_one, e.vcompIso_lu zero_le_one zero_le_one,
      (F.imagePoint _ _ e).vcompIso_lu zero_le_one zero_le_one⟩
  exists_ru g X := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    exact ⟨_, _, _, _, _, F.columnUnitImage _ _ e zero_le_one 1,
      F.columnImage _ _ e zero_le_one zero_le_one le_rfl, e.vcompIso_ru zero_le_one zero_le_one,
      (F.imagePoint _ _ e).vcompIso_ru zero_le_one zero_le_one⟩

end BraidedDualizability.BrTensModel.PlaneTrans.OnCells
