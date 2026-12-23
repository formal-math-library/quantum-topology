/-
Diagrams of the points of grids at one colour are read by planes.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagramMaps
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Reading
import Canon.Lemmas.PrTensor.Proofs.PrOp2.ChartDiagrams
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlaneAt

/-!
# The diagram of a grid at one colour is read by a plane

The restrictions of a grid to one of its colours and to the pairs of chains of its indices have
categories of points, which form a diagram of finite families of locally presentable categories.
This diagram is read by the plane of the colour.

## Main definitions

* `PrTensor.BoxReading.ofTrans`: readings by a plane from transformations of diagrams.
* `PrTensor.colourPlaces`: the restrictions to one colour and to pairs of chains.
* `PrTensor.planeReading`: the reading of the diagram of a grid at one colour.
-/

universe u v₁ u₁ w₁ v₂ u₂ w₂ v₃ u₃

open CategoryTheory Bicategory Simplicial SSet InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans pairDiagram valuesAt Diagrams)
open ComparisonTheorems.TCPresentation.Points (singleColour)
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (ColourMap)

noncomputable section

/-! ### Values of strict functors -/

namespace ComparisonTheorems.TCPresentation

variable {K : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] [Strict B] {C : Type u}
  [Category.{0} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The 2-cells of the values of a strict functor at an object are equalities. -/
theorem exists_valuesAt_comp_eq (Φ : StrictPseudofunctor (B × LocallyDiscrete C) D)
    (P : K ⟶ nerve C) (x : B) {s t r : K _⦋0⦌} {e : Edge s t} {f : Edge t r} {g : Edge s r}
    (T : Edge.CompStruct e f g) :
    ∃ p, (valuesAt Φ.toStrictlyUnitaryPseudofunctor P x).as.comp T = eqToIso p := by
  have key : ∀ {y z : B × LocallyDiscrete C} {f g : y ⟶ z} (i : f ≅ g) (e : f = g)
      (_ : i.hom.1 = eqToHom (congrArg Prod.fst e)), Φ.map₂Iso i = eqToIso (congrArg Φ.map e) := by
    rintro y z f _ i rfl h
    exact Iso.ext ((congrArg Φ.map₂ (Prod.ext h (Subsingleton.elim _ _))).trans (Φ.map₂_id f))
  have e' : (𝟙 x ≫ 𝟙 x : x ⟶ x) = 𝟙 x := Strict.id_comp _
  exact ⟨_, (congrArg₂ (fun a b => Iso.symm a ≪≫ b) (Φ.mapComp_eq_eqToIso _ _)
    (key _ (Prod.ext e' (Discrete.ext (nerve.homEquiv_comp (T.map P))))
      (congrArg Iso.hom (Strict.leftUnitor_eqToIso (𝟙 x))))).trans
        (eqToIso_trans (Φ.map_comp _ _).symm _)⟩

end ComparisonTheorems.TCPresentation

/-! ### The points of planes -/

namespace BraidedDualizability.BrTensModel.GridPoint

variable {k : Type u} [Field k]

/-- The images of points under the identity are the points. -/
theorem push_id {n : ℕ} {P Q : Type} [Preorder P] [Preorder Q] (L : GridData k n P Q) :
    push (GridHom.id L) = 𝟭 (GridPoint L) :=
  CategoryTheory.Functor.hext pushObj_id fun x y _ =>
    hom_heq (pushObj_id x) (pushObj_id y) fun _ _ _ _ _ _ _ => HEq.rfl

variable {m n : ℕ} {P Q P₀ Q₀ P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P₀] [Preorder Q₀]
  [Preorder P'] [Preorder Q']

/-- The points of the planes of a grid are moved as the points of the grid are. -/
theorem planeAt_comp_restrictGrid (L : GridData k m P Q) (φ₀ : ColourMap n m) {f₀ : P₀ →o P}
    {f₁ : P' →o P} {e₀ : Q₀ →o Q} {e₁ : Q' →o Q} {φ : ColourMap n n} {f f' : P' →o P₀}
    {e e' : Q' →o Q₀} (hφ : φ = ColourMap.id n) (hf : f = f') (he : e = e') (h₁ : φ.comp φ₀ = φ₀)
    (h₂ : f₀.comp f = f₁) (h₃ : e₀.comp e = e₁) (h₂' : f₀.comp f' = f₁) (h₃' : e₀.comp e' = e₁)
    (S : Fin n → Bool) : planeAt (L.pullback φ₀ f₀ e₀) S ⋙
        PrTensor.restrictGrid (L.plane (φ₀.toFun S)) f' e' h₂' h₃' =
      move (GridHom.id L) h₁ h₂ h₃ ⋙ planeAt (L.pullback φ₀ f₁ e₁) S := by
  subst hφ hf he h₂ h₃
  exact (congrArg (fun F => F ⋙ restrict (L.pullback φ₀ f₀ e₀) (ColourMap.id n) f e ⋙
    recast L φ₀ f₀ e₀ (ColourMap.id n) f e ⋙ planeAt (L.pullback φ₀ (f₀.comp f) (e₀.comp e)) S)
      (push_id (L.pullback φ₀ f₀ e₀))).symm

end BraidedDualizability.BrTensModel.GridPoint

namespace PrTensor

variable {k : Type u} [Field k] {I : Fin 2 → SimplexCategory}

/-- A diagram of grids, whose members are read as categories of a plane at unit boxes, is read by
the plane if the composites of the spines with an equivalence form a transformation. -/
def BoxReading.ofTrans {A : PlaneData k (I 0) (I 1)}
    {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (ρ : BoxReading A X)
    {P : CatDiagram.{u + 2, v₁, u₁} (NDelta.over.{u + 2} I)} {ψ : CatTrans P (totalDiagram X)}
    (hψ : ∀ s, (ψ.app s).IsEquivalence) (R : CatTrans P (gridDiagram A))
    (κ : ∀ s, R.app s ⋙ ρ.spine s ≅ ψ.app s) : PlaneReading A X :=
  have _ (s) : (R.app s).IsEquivalence :=
    have := ρ.isEquivalence_spine s
    have := Functor.isEquivalence_of_iso (κ s).symm
    Functor.isEquivalence_of_comp_right _ (ρ.spine s)
  { toBoxReading := ρ
    restrictIso := (R.descend ψ ρ.spine κ).naturality
    restrictIso_comp := (R.descend ψ ρ.spine κ).naturality_comp }

/-! ### The cells of one colour at unit boxes -/

section Boxes

/-- The cells of one colour at a unit box of the points of a grid. -/
def boxAt {n r s : ℕ} (L : GridData k n (Fin (r + 1)) (Fin (s + 1))) (p : Fin n × Fin r × Fin s) :
    GridPoint L ⥤ (boxCode L p).Obj where
  obj x := x.cell (singleColour p.1) (Fin.castSucc_lt_succ (i := p.2.1)).le
    (Fin.castSucc_lt_succ (i := p.2.2)).le
  map f := GridPoint.Hom.box f (singleColour p.1) (Fin.castSucc_lt_succ (i := p.2.1)).le
    (Fin.castSucc_lt_succ (i := p.2.2)).le

variable {S : Fin 2 → SimplexCategory} {N : ℕ}
  (L : GridData k 1 (Fin ((S 0).len + 1)) (Fin ((S 1).len + 1)))
  (e : Fin N ≃ Fin 1 × Fin (S 0).len × Fin (S 1).len) {c : Fin N} {b : DeltaN.Cell S}
  (h : ((0 : Fin 1), b 0, b 1) = e c)

/-- The cells of a grid with one colour at a unit box, for the number of this box. -/
def numberedCell : UnitCell (S := S) (L.plane (singleColour 0)) b ⥤ (boxCode L (e c)).Obj :=
  h ▸ 𝟭 _

/-- The identification of the cells is an equivalence. -/
theorem isEquivalence_numberedCell : (numberedCell L e h).IsEquivalence := by
  unfold numberedCell
  generalize e c = x at h
  subst h
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- The identification of the cells is cocontinuous and linear. -/
theorem isCocontinuousLinear_numberedCell : IsCocontinuousLinear k (numberedCell L e h) := by
  unfold numberedCell
  generalize e c = x at h
  subst h
  exact isCocontinuousLinear_id k

/-- The cells of the point of the plane are those of the spine. -/
theorem planeAt_comp_numberedCell : GridPoint.planeAt L (singleColour 0) ⋙
    unitCell (S := S) _ b ⋙ numberedCell L e h = GridPoint.spine L e ⋙ Pi.eval _ c := by
  change _ = boxAt L (e c)
  unfold numberedCell
  generalize e c = x at h
  subst h
  rfl

end Boxes

/-- The points of the smash product of a pointed set with one point and the unit boxes are numbered
as the unit boxes are. -/
theorem smashBoxes_snd {A : FinPtd.{u}} (hA : A.card = 1)
    (h : A.card * DeltaN.numCells I = DeltaN.numCells I) (c : Fin (A.card * DeltaN.numCells I)) :
    (smashBoxes A I c).2 = (unitBox h c 0, unitBox h c 1) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨x, rfl⟩ := (DeltaN.cellEquiv I).surjective b
  have e : unitBox h (finProdFinEquiv (a, DeltaN.cellEquiv I x)) = x := by
    refine (Equiv.symm_apply_eq (DeltaN.cellEquiv I)).2 (Fin.ext ?_)
    have ha : (a : ℕ) = 0 := by omega
    refine (finProdFinEquiv_apply_val _).trans ?_
    rw [ha, mul_zero, add_zero]
  rw [smashBoxes_apply, e]

/-! ### The reading -/

/-- The places of the algebra at a map of pointed finite sets. -/
def colourPlaces {A B : FinPtd.{u}} (f : A ⟶ B) (I : Fin 2 → SimplexCategory) :
    NDelta.over.{u} I ⟶ nerve (GridPlace.{u} A.card (I 0).len (I 1).len) :=
  nerveMap (CategoryTheory.Prod.sectR (Under.mk f) _ ⋙ placeFunctor A I)

variable {A : FinPtd.{u + 2}} (f : A ⟶ FinPtd.ofGamma.{u + 2}.obj (1 : ℕ))
  (L : GridData k A.card (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1)))

/-- The restriction of a grid to one colour and to a pair of chains. -/
abbrev gridAt (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    GridData k 1 (Fin ((gridShape s 0).len + 1)) (Fin ((gridShape s 1).len + 1)) :=
  L.pullback (pointedColour f) (gridChain s 0) (gridChain s 1)

/-- The plane of one colour of a grid. -/
abbrev planeOf : PlaneData k (I 0) (I 1) :=
  L.plane ((pointedColour f).toFun (singleColour (0 : Fin 1)))

/-- The diagram of the families of categories of a grid at one colour. -/
abbrev planeFamilies : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k) :=
  (valuesAt (gridFamilies k A.card (I 0).len (I 1).len) (colourPlaces f I) L).as

/-- The diagram of the points of a grid at one colour. -/
abbrev planeCharts : Diagram (NDelta.over.{u + 2} I) (PrOp2.Chart.{u} k) :=
  (valuesAt (GridPlace.chartFunctor k A.card (I 0).len (I 1).len).toStrictlyUnitaryPseudofunctor
    (colourPlaces f I) L).as

/-- The members of the diagram of a grid at one colour are the categories of the plane. -/
def boxReading : BoxReading (planeOf f L) (planeFamilies f L) where
  size_eq _ := Nat.one_mul _
  cell s i := numberedCell (S := gridShape s) (gridAt f L s)
    (smashBoxes (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) (gridShape s)) (c := i)
    (b := unitBox (Nat.one_mul _) i) (Prod.ext (Subsingleton.elim _ _) (smashBoxes_snd
      (A := FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)) rfl _ i).symm)
  isCocontinuousLinear_cell _ _ := isCocontinuousLinear_numberedCell _ _ _
  isEquivalence_cell _ _ := isEquivalence_numberedCell _ _ _

/-- The morphism of places of an edge. -/
abbrev edgePlace {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') :=
  nerve.homEquiv (e.map (colourPlaces f I))

/-- The restriction of colours and indices of an edge. -/
theorem edgePlace_eq {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') :
    (edgePlace f e).colourMap = ColourMap.id 1 ∧ (edgePlace f e).row = gridMap e 0 ∧
      (edgePlace f e).col = gridMap e 1 := by
  have h := homEquiv_map_nerveMap
    (CategoryTheory.Prod.sectR (Under.mk f) _ ⋙ placeFunctor A I) e
  exact ⟨congrArg (fun u => GridPlace.Hom.colourMap u) h, congrArg (fun u => GridPlace.Hom.row u) h,
    congrArg (fun u => GridPlace.Hom.col u) h⟩

/-- The points of the plane of one colour are restricted as the points of the grid are. -/
theorem planeAt_comp_map {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') :
    GridPoint.planeAt (gridAt f L s) (singleColour 0) ⋙ (gridDiagram (planeOf f L)).map e =
      (PrOp2.Chart.points (planeCharts f L)).map e ⋙
        GridPoint.planeAt (gridAt f L s') (singleColour 0) :=
  GridPoint.planeAt_comp_restrictGrid L (pointedColour f) (φ := (edgePlace f e).colourMap)
    (f := (edgePlace f e).row) (e := (edgePlace f e).col)
    (edgePlace_eq f e).1 (edgePlace_eq f e).2.1 (edgePlace_eq f e).2.2
    (edgePlace f e).comp_colourMap (edgePlace f e).comp_row (edgePlace f e).comp_col
    (gridChain_comp e 0) (gridChain_comp e 1) _

/-- The points of the plane of one colour that the points of a grid have. -/
def planeTrans : CatTrans (PrOp2.Chart.points (planeCharts f L)) (gridDiagram (planeOf f L)) :=
  .ofEq (fun s => GridPoint.planeAt (gridAt f L s) (singleColour 0)) (planeAt_comp_map f L)
    (fun T => PrOp2.Chart.points_comp_eq_eqToIso
      (ComparisonTheorems.TCPresentation.exists_valuesAt_comp_eq _ _ L T))
    fun _ => ⟨_, rfl⟩

/-- **The diagram of a grid at one colour is read by the plane of this colour.** -/
def planeReading : PlaneReading (planeOf f L) (planeFamilies f L) :=
  (boxReading f L).ofTrans (ψ := PrOp2.Chart.valueSpines
      (GridPlace.chartFunctor k A.card (I 0).len (I 1).len).toStrictlyUnitaryPseudofunctor
      (colourPlaces f I) L)
    (fun s => ((planeCharts f L).obj s).isEquivalence) (planeTrans f L) fun _ =>
      NatIso.pi' fun _ => eqToIso (planeAt_comp_numberedCell _ _ _)

end PrTensor
