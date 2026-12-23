/-
Diagrams of finite families of locally presentable categories that are read by a plane.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Algebra
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints

/-!
# Diagrams that are read by a plane

A diagram of the grids in `[a] × [b]` in the finite families of locally presentable linear
categories is read by a plane on `[a]` and `[b]` when the family at a grid consists of the
categories of the plane at the boxes between successive lines of the grid and the restriction along
a map of grids is that of points of the plane.

## Main definitions

* `PrTensor.restrictGrid`: the restriction of points of a plane from a pair of chains to another
  one.
* `PrTensor.gridDiagram A`: the diagram of the categories of points.
* `PrTensor.BoxReading A X`, `PrTensor.PlaneReading A X`: the diagram `X` is read by the plane `A`.
-/

universe u

open CategoryTheory Simplicial SSet Canon InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans)

namespace PrTensor

variable {k : Type u} [Field k]

section

variable {P Q P₁ Q₁ P₂ Q₂ P₃ Q₃ : Type} [Preorder P] [Preorder Q] [Preorder P₁] [Preorder Q₁]
  [Preorder P₂] [Preorder Q₂] [Preorder P₃] [Preorder Q₃] (A : Plane k P Q)

/-- The restriction of the points of a plane over a pair of families `x`, `y` of indices along
monotone maps `t`, `s`, to the points over the families `x ∘ t` and `y ∘ s`. -/
def restrictGrid {x : P₁ →o P} {y : Q₁ →o Q} {x' : P₂ →o P} {y' : Q₂ →o Q} (t : P₂ →o P₁)
    (s : Q₂ →o Q₁) (h : x.comp t = x') (g : y.comp s = y') :
    PlanePoint (A.restrict x y) ⥤ PlanePoint (A.restrict x' y') :=
  h ▸ g ▸ PlanePoint.restrictFunctor (A.restrict x y) t s

/-- The restriction along composites is the composite of the restrictions. -/
theorem restrictGrid_comp {x : P₁ →o P} {y : Q₁ →o Q} {x' : P₂ →o P} {y' : Q₂ →o Q}
    {x'' : P₃ →o P} {y'' : Q₃ →o Q} {t : P₂ →o P₁} {s : Q₂ →o Q₁} (h : x.comp t = x')
    (g : y.comp s = y') {t' : P₃ →o P₂} {s' : Q₃ →o Q₂} (h' : x'.comp t' = x'')
    (g' : y'.comp s' = y'') {t'' : P₃ →o P₁} {s'' : Q₃ →o Q₁} (e : t.comp t' = t'')
    (e' : s.comp s' = s'') (h'' : x.comp t'' = x'') (g'' : y.comp s'' = y'') :
    restrictGrid A t s h g ⋙ restrictGrid A t' s' h' g' = restrictGrid A t'' s'' h'' g'' := by
  subst h g h' g' e e'
  rfl

end

variable {I : Fin 2 → SimplexCategory}

/-- The diagram of the categories of points of a plane over the grids, with the restrictions along
maps of grids. -/
def gridDiagram (A : PlaneData k (I 0) (I 1)) :
    CatDiagram.{u + 2, u, u + 1} (NDelta.over.{u + 2} I) where
  obj s := PlanePoint (A.restrict (gridChain s 0) (gridChain s 1))
  map e := restrictGrid A (gridMap e 0) (gridMap e 1) (gridChain_comp e 0) (gridChain_comp e 1)
  comp {_ _ _ e f g} t := eqToIso (restrictGrid_comp A (gridChain_comp e 0) (gridChain_comp e 1)
    (gridChain_comp f 0) (gridChain_comp f 1) (gridMap_comp t 0) (gridMap_comp t 1)
    (gridChain_comp g 0) (gridChain_comp g 1))

/-! ### The boxes of a grid -/

section Boxes

/-- The cells of the points of a plane at a box. -/
@[simps]
def boxFunctor {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q) (i j : P) (h : i ≤ j)
    (p q : Q) (g : p ≤ q) : PlanePoint A ⥤ A.Cell i j h p q g where
  obj x := x.cell i j h p q g
  map u := u.box h g

variable {S : Fin 2 → SimplexCategory} (B : PlaneData k (S 0) (S 1))

/-- The category of a plane at a unit box. -/
abbrev UnitCell (c : DeltaN.Cell S) : Type (u + 1) :=
  B.Cell (c 0).castSucc (c 0).succ Fin.castSucc_lt_succ.le (c 1).castSucc (c 1).succ
    Fin.castSucc_lt_succ.le

/-- The cells of the points of a plane at a unit box. -/
abbrev unitCell (c : DeltaN.Cell S) : PlanePoint B ⥤ UnitCell B c :=
  boxFunctor B (c 0).castSucc (c 0).succ Fin.castSucc_lt_succ.le (c 1).castSucc (c 1).succ
    Fin.castSucc_lt_succ.le

/-- Every unit box is given by two steps. -/
theorem exists_box_eq (c : DeltaN.Cell S) : ∃ (i : Fin (S 0).len) (j : Fin (S 1).len),
    c = Fin.cons i (Fin.cons j finZeroElim) :=
  ⟨c 0, c 1, funext fun i => by fin_cases i <;> rfl⟩

/-- A point of a plane is determined by its cells at the unit boxes, and every family of cells at
the unit boxes occurs. -/
instance isEquivalence_pi'_unitCell : (Functor.pi' (unitCell B)).IsEquivalence where
  faithful := ⟨fun {x y u v} e => (PlanePoint.spine B).map_injective
    (funext fun t => funext fun s => congrFun e (Fin.cons s (Fin.cons t finZeroElim)))⟩
  full := ⟨fun {x y} u => by
    obtain ⟨v, hv⟩ := (PlanePoint.spine B).map_surjective (X := x) (Y := y)
      fun t s => u (Fin.cons s (Fin.cons t finZeroElim))
    refine ⟨v, funext fun c => ?_⟩
    obtain ⟨i, j, rfl⟩ := exists_box_eq c
    exact congrFun (congrFun hv j) i⟩
  essSurj := ⟨fun X => by
    let Y := (PlanePoint.spine B).objPreimage fun t s => X (Fin.cons s (Fin.cons t finZeroElim))
    have h (c : DeltaN.Cell S) : Nonempty ((unitCell B c).obj Y ≅ X c) := by
      obtain ⟨i, j, rfl⟩ := exists_box_eq c
      exact ⟨Pi.isoApp (Pi.isoApp ((PlanePoint.spine B).objObjPreimageIso
        fun t s => X (Fin.cons s (Fin.cons t finZeroElim))) j) i⟩
    exact ⟨Y, ⟨Pi.isoMk fun c => (h c).some⟩⟩⟩

end Boxes

/-! ### Readings -/

/-- A *reading of the members* of a diagram `X` of finite families of locally presentable
categories, indexed by the grids in `[a] × [b]`, for a plane `A` on `[a]` and `[b]`: the family at a
grid has a member for every unit box of the grid, which is equivalent to the category of `A` at that
box. -/
structure BoxReading (A : PlaneData k (I 0) (I 1))
    (X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)) where
  /-- The family at a grid has a member for every unit box of the grid. -/
  size_eq (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (X.obj s).size = DeltaN.numCells (gridShape s)
  /-- The functor from the category of the plane at a unit box to the corresponding member. -/
  cell (s : (NDelta.over.{u + 2} I) _⦋0⦌) (i : Fin (X.obj s).size) :
    UnitCell (S := gridShape s) (A.restrict (gridChain s 0) (gridChain s 1))
      (unitBox (size_eq s) i) ⥤ (X.obj s).cat i
  /-- The functor is cocontinuous and linear. -/
  isCocontinuousLinear_cell (s : (NDelta.over.{u + 2} I) _⦋0⦌) (i : Fin (X.obj s).size) :
    IsCocontinuousLinear k (cell s i)
  /-- The functor is an equivalence. -/
  isEquivalence_cell (s : (NDelta.over.{u + 2} I) _⦋0⦌) (i : Fin (X.obj s).size) :
    (cell s i).IsEquivalence

namespace BoxReading

variable {A : PlaneData k (I 0) (I 1)} {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
  (ρ : BoxReading A X)

/-- The functor from the points of the plane over a grid to the product of the family at the
grid, which takes the cells of a point at the unit boxes. -/
def spine (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (gridDiagram A).obj s ⥤ (totalDiagram X).obj s :=
  Functor.pi' fun i => unitCell (S := gridShape s) (A.restrict (gridChain s 0) (gridChain s 1))
    (unitBox (ρ.size_eq s) i) ⋙ ρ.cell s i

/-- The functor from points to spines is an equivalence. -/
theorem isEquivalence_spine (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (ρ.spine s).IsEquivalence :=
  have := ρ.isEquivalence_cell s
  have := isEquivalence_pi'_unitCell (S := gridShape s)
    (A.restrict (gridChain s 0) (gridChain s 1))
  Functor.isEquivalence_trans (Functor.pi' (unitCell (S := gridShape s)
    (A.restrict (gridChain s 0) (gridChain s 1))) ⋙
      (Pi.equivalenceOfEquiv _ (unitBox (ρ.size_eq s))).inverse) (Functor.pi (ρ.cell s))

end BoxReading

/-- A diagram `X` of finite families of locally presentable categories, indexed by the grids in
`[a] × [b]`, is *read* by a plane `A` on `[a]` and `[b]` when its members are read as categories of
`A` at unit boxes and its 1-cells as the restrictions of points of `A`: applied to the spine of a
point, the 1-cell of a map of grids gives the spine of the restriction of the point, compatibly
with composition. -/
structure PlaneReading (A : PlaneData k (I 0) (I 1))
    (X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)) extends BoxReading A X where
  /-- The 1-cell of a map of grids restricts points. -/
  restrictIso {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') :
    toBoxReading.spine s ⋙ (totalDiagram X).map e ≅ (gridDiagram A).map e ⋙ toBoxReading.spine s'
  /-- The reading of the 1-cells is compatible with composition. -/
  restrictIso_comp {s s' s'' : (NDelta.over.{u + 2} I) _⦋0⦌} {e : Edge s s'} {f : Edge s' s''}
    {g : Edge s s''} (t : Edge.CompStruct e f g) (p : (gridDiagram A).obj s) :
    ((totalDiagram X).comp t).hom.app ((toBoxReading.spine s).obj p) ≫ (restrictIso g).hom.app p =
      ((totalDiagram X).map f).map ((restrictIso e).hom.app p) ≫
        (restrictIso f).hom.app (((gridDiagram A).map e).obj p) ≫
          (toBoxReading.spine s'').map (((gridDiagram A).comp t).hom.app p)

/-- The spines of points, as a transformation of diagrams of categories. -/
@[simps]
def PlaneReading.trans {A : PlaneData k (I 0) (I 1)}
    {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (ρ : PlaneReading A X) :
    CatTrans (gridDiagram A) (totalDiagram X) where
  app := ρ.spine
  naturality := ρ.restrictIso
  naturality_comp := ρ.restrictIso_comp

end PrTensor
