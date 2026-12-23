import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.CompositeImages
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.Images
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.ShortGrids

/-!
# Images of composites in the rows of a plane

A map of points of planes that is given on cells carries the composites and units of cells in the
first direction to composites and units.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells.rowImages`: the images of composites in a
  row, with their laws.
-/

universe u

open CategoryTheory ComparisonTheorems.TCPresentation

noncomputable section

namespace BraidedDualizability.BrTensModel.PlaneTrans.OnCells

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}
  {Φ : PlaneTrans A B} (F : Φ.OnCells)

/-- The images of composites in a row: those of the points over a chain of three elements of `P` and
a chain of two elements of `Q`. -/
inductive RowImage {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ∀ {X : A.Cell i j h p q g} {Y : A.Cell j l h' p q g} {Z : A.Cell i l (h.trans h') p q g}
      (_ : (A.row p q g).mul h h' X Y ≅ Z) (_ : (B.row p q g).mul h h' ((F.app h g).obj X)
        ((F.app h' g).obj Y) ≅ (F.app (h.trans h') g).obj Z), Prop
  | mk (e : PlanePoint (A.restrict (chainTriple h h') (chainPair g))) : RowImage g h h'
      ((e.row 0 1 zero_le_one).compIso zero_le_one_three one_le_two_three)
      (((F.imagePoint _ _ e).row 0 1 zero_le_one).compIso zero_le_one_three one_le_two_three)

/-- The images of units in a row: those of the points over an element of `P` and a chain of two
elements of `Q`. -/
inductive RowUnitImage {p q : Q} (g : p ≤ q) (i : P) :
    ∀ {Z : A.Cell i i le_rfl p q g} (_ : (A.row p q g).unit i ≅ Z)
      (_ : (B.row p q g).unit i ≅ (F.app le_rfl g).obj Z), Prop
  | mk (e : PlanePoint (A.restrict (OrderHom.const (Fin 1) i) (chainPair g))) : RowUnitImage g i
      ((e.row 0 1 zero_le_one).unitIso 0) (((F.imagePoint _ _ e).row 0 1 zero_le_one).unitIso 0)

section

variable {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) (e : PlanePoint (A.restrict x y))
  {p q : Fin (s + 1)} (g : p ≤ q)

/-- The composites in the rows of a point have those of its image as images. -/
theorem rowImage {a b c : Fin (r + 1)} (h : a ≤ b) (h' : b ≤ c) :
    F.RowImage (y.monotone g) (x.monotone h) (x.monotone h') ((e.row p q g).compIso h h')
      (((F.imagePoint x y e).row p q g).compIso h h') := by
  have key : ∀ (x : Fin 3 →o P) (y : Fin 2 →o Q) (e : PlanePoint (A.restrict x y)),
      F.RowImage (y.monotone zero_le_one) (x.monotone zero_le_one_three)
        (x.monotone one_le_two_three)
        ((e.row 0 1 zero_le_one).compIso zero_le_one_three one_le_two_three)
        (((F.imagePoint x y e).row 0 1 zero_le_one).compIso zero_le_one_three
          one_le_two_three) := by
    intro x y e
    obtain ⟨i, j, l, h, h', rfl⟩ := exists_eq_chainTriple x
    obtain ⟨p, q, g, rfl⟩ := exists_eq_chainPair y
    exact ⟨e⟩
  have e₁ := F.imagePoint_compIso x y (chainTriple h h') (chainPair g) e zero_le_one_three
    one_le_two_three zero_le_one
  exact e₁ ▸ key _ _ ((restrictChains A x y (chainTriple h h') (chainPair g)).obj e)

/-- The units in the rows of a point have those of its image as images. -/
theorem rowUnitImage (a : Fin (r + 1)) :
    F.RowUnitImage (y.monotone g) (x a) ((e.row p q g).unitIso a)
      (((F.imagePoint x y e).row p q g).unitIso a) := by
  have key : ∀ (i : P) (y : Fin 2 →o Q)
      (e : PlanePoint (A.restrict (OrderHom.const (Fin 1) i) y)),
      F.RowUnitImage (y.monotone zero_le_one) i ((e.row 0 1 zero_le_one).unitIso 0)
        (((F.imagePoint _ y e).row 0 1 zero_le_one).unitIso 0) := by
    intro i y e
    obtain ⟨p, q, g, rfl⟩ := exists_eq_chainPair y
    exact ⟨e⟩
  have e₁ := F.imagePoint_unitIso x y (OrderHom.const (Fin 1) a) (chainPair g) e 0 zero_le_one
  exact e₁ ▸ key (x a) (y.comp (chainPair g))
    ((restrictChains A x y (OrderHom.const (Fin 1) a) (chainPair g)).obj e)

end

/-- The images of composites and units in a row, with their laws. -/
def rowImages {p q : Q} (g : p ≤ q) :
    CompositeImages (B := A.row p q g) (B' := B.row p q g) fun _ _ h => F.app h g where
  IsImage h h' _ _ _ := F.RowImage g h h'
  IsUnitImage {i _} := F.RowUnitImage g i
  exists_image h h' X Y := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainTriple h h') (chainPair g))
      (Fin.cons (Fin.cons X (Fin.cons Y finZeroElim)) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one_three 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    obtain rfl : e.cell 1 2 one_le_two_three 0 1 zero_le_one = Y := congrFun (congrFun he 0) 1
    exact ⟨_, _, _, ⟨e⟩⟩
  exists_unitImage i := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (OrderHom.const (Fin 1) i) (chainPair g)) (Fin.cons finZeroElim finZeroElim)
    exact ⟨_, _, _, ⟨e⟩⟩
  naturality h h' := by
    rintro X₁ X₂ Y₁ Y₂ Z₁ Z₂ c₁ c₂ c₁' c₂' ⟨e₁⟩ ⟨e₂⟩ f f'
    obtain ⟨u, hu⟩ := (PlanePoint.spine _).map_surjective (show (PlanePoint.spine _).obj e₁ ⟶
      (PlanePoint.spine _).obj e₂ from Fin.cons (Fin.cons f (Fin.cons f' finZeroElim)) finZeroElim)
    obtain rfl : (u.app 0 1 zero_le_one).app 0 1 zero_le_one_three = f := congrFun (congrFun hu 0) 0
    obtain rfl : (u.app 0 1 zero_le_one).app 1 2 one_le_two_three = f' := congrFun (congrFun hu 0) 1
    obtain ⟨w, hw⟩ := F.exists_imageHom _ _ u
    have e₃ := (w.app 0 1 zero_le_one).comp_comm zero_le_one_three one_le_two_three
    rw [hw, hw, hw] at e₃
    exact e₃.symm.trans (congrArg (fun v => _ ≫ (F.app _ g).map v) ((Iso.eq_inv_comp _).2
      ((u.app 0 1 zero_le_one).comp_comm zero_le_one_three one_le_two_three)))
  unit_naturality := by
    rintro i Z₁ Z₂ c₁ c₂ c₁' c₂' ⟨e₁⟩ ⟨e₂⟩
    obtain ⟨u, -⟩ := (PlanePoint.spine _).map_surjective (show (PlanePoint.spine _).obj e₁ ⟶
      (PlanePoint.spine _).obj e₂ from Fin.cons finZeroElim finZeroElim)
    obtain ⟨w, hw⟩ := F.exists_imageHom _ _ u
    have e₃ := (w.app 0 1 zero_le_one).unit_comm 0
    rw [hw] at e₃
    exact (congrArg (fun v => _ ≫ (F.app _ g).map v) ((Iso.inv_comp_eq _).2
      ((u.app 0 1 zero_le_one).unit_comm 0).symm)).trans e₃
  exists_assoc h h' h'' X Y Z := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainQuadruple h h' h'') (chainPair g))
      (Fin.cons (Fin.cons X (Fin.cons Y (Fin.cons Z finZeroElim))) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one_four 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    obtain rfl : e.cell 1 2 one_le_two_four 0 1 zero_le_one = Y := congrFun (congrFun he 0) 1
    obtain rfl : e.cell 2 3 two_le_three_four 0 1 zero_le_one = Z := congrFun (congrFun he 0) 2
    exact ⟨_, _, _, _, _, _, _, _, _, _, _,
      F.rowImage _ _ e zero_le_one zero_le_one_four one_le_two_four,
      F.rowImage _ _ e zero_le_one one_le_two_four two_le_three_four,
      F.rowImage _ _ e zero_le_one (zero_le_one_four.trans one_le_two_four) two_le_three_four,
      F.rowImage _ _ e zero_le_one zero_le_one_four (one_le_two_four.trans two_le_three_four),
      (e.row 0 1 zero_le_one).compIso_assoc zero_le_one_four one_le_two_four two_le_three_four,
      ((F.imagePoint _ _ e).row 0 1 zero_le_one).compIso_assoc zero_le_one_four one_le_two_four
        two_le_three_four⟩
  exists_lu h X := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    exact ⟨_, _, _, _, _, F.rowUnitImage _ _ e zero_le_one 0,
      F.rowImage _ _ e zero_le_one le_rfl zero_le_one,
      (e.row 0 1 zero_le_one).compIso_lu zero_le_one,
      ((F.imagePoint _ _ e).row 0 1 zero_le_one).compIso_lu zero_le_one⟩
  exists_ru h X := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq (A := A.restrict (chainPair h) (chainPair g))
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    obtain rfl : e.cell 0 1 zero_le_one 0 1 zero_le_one = X := congrFun (congrFun he 0) 0
    exact ⟨_, _, _, _, _, F.rowUnitImage _ _ e zero_le_one 1,
      F.rowImage _ _ e zero_le_one zero_le_one le_rfl,
      (e.row 0 1 zero_le_one).compIso_ru zero_le_one,
      ((F.imagePoint _ _ e).row 0 1 zero_le_one).compIso_ru zero_le_one⟩

end BraidedDualizability.BrTensModel.PlaneTrans.OnCells
