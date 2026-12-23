import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ValueComposites
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ValueRestrictions
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridDiagram
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PointIcon

/-!
# The diagrams of the families of categories of planes

A plane gives a grid with one colour, so a diagram of finite families of locally presentable
categories at places of such grids.  A morphism of planes gives a transformation of these diagrams
and an icon a modification, strictly compatibly with restriction.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridHom.ofPlaneFunctor`: morphisms of planes as morphisms of
  grids.
* `PrTensor.planeValues`, `PrTensor.planeValueTrans`: the diagram of a plane and the transformations
  of the morphisms.
* `PrTensor.restrictObj_planeValues`, `PrTensor.planeValueTrans_comp_restrictFunctor_heq`: their
  restrictions.
-/

universe u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (ColourMap fullColour)
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams

namespace BraidedDualizability.BrTensModel.GridHom

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q']

/-- The morphisms of grids on one colour of morphisms of planes, and their icons. -/
@[simps]
def ofPlaneFunctor (A B : Plane k P Q) :
    PlaneHom A B ⥤ GridHom (GridData.ofPlane A) (GridData.ofPlane B) where
  obj := ofPlaneHom
  map {F G} η := ofPoint (F := ofPlaneHom F) (G := ofPlaneHom G) η
  map_id F := ofPoint_id (ofPlaneHom F)
  map_comp {F G H} η θ := ofPoint_comp (F := ofPlaneHom F) (G := ofPlaneHom G)
    (H := ofPlaneHom H) η θ

/-- The morphism of grids of a composite of morphisms of planes. -/
def ofPlaneHomComp {A B C : Plane k P Q} (F : PlaneHom A B) (G : PlaneHom B C) :
    (ofPlaneHom F).comp (ofPlaneHom G) ≅ ofPlaneHom (F.comp G) :=
  ofPointIso (Iso.refl (((ofPlaneHom F).hom (fullColour 1)).comp
    ((ofPlaneHom G).hom (fullColour 1))))

/-- The restrictions of the morphisms of grids of morphisms of planes. -/
theorem ofPlaneFunctor_comp_pullbackFunctor_heq (A B : Plane k P Q) (f : P' →o P) (g : Q' →o Q) :
    ofPlaneFunctor A B ⋙ pullbackFunctor (ColourMap.id 1) f g ≍
      PlaneHom.restrictFunctor f g ⋙ ofPlaneFunctor (A.restrict f g) (B.restrict f g) := by
  have key {L L' M M' : GridData k 1 P' Q'} (hL : L = L') (hM : M = M')
      {F : PlaneHom A B ⥤ GridHom L M} {F' : PlaneHom A B ⥤ GridHom L' M'}
      (h : ∀ x, F.obj x ≍ F'.obj x) (h' : ∀ {x y : PlaneHom A B} (t : x ⟶ y),
        F.map t ≍ F'.map t) : F ≍ F' := by
    subst hL hM
    exact heq_of_eq (CategoryTheory.Functor.hext (fun x => eq_of_heq (h x)) fun _ _ t => h' t)
  exact key (GridData.pullback_id_ofPlane A f g) (GridData.pullback_id_ofPlane B f g)
    (fun F => pullback_ofPlaneHom F f g) fun η => pullback_ofPoint η f g

end BraidedDualizability.BrTensModel.GridHom

namespace PrTensor

variable {k : Type u} [Field k] {K : SSet.{u + 2}} {a b : ℕ}
  (P : K ⟶ nerve (GridPlace.{u + 2} 1 a b)) {A B C : Plane k (Fin (a + 1)) (Fin (b + 1))}

/-- The diagram of the families of categories of a plane at places. -/
def planeValues (A : Plane k (Fin (a + 1)) (Fin (b + 1))) : Diagrams K (PrOp2.{u} k) :=
  familyDiagram P (GridData.ofPlane A)

variable (A B) in
/-- The transformations of the morphisms of planes. -/
def planeValueTrans : PlaneHom A B ⥤ (planeValues P A ⟶ planeValues P B) :=
  GridHom.ofPlaneFunctor A B ⋙ familyTrans P (GridData.ofPlane A) (GridData.ofPlane B)

variable (A) in
/-- The transformation of an identity is an identity. -/
theorem planeValueTrans_id :
    (planeValueTrans P A A).obj (PlaneHom.id A) = 𝟙 (planeValues P A) :=
  (congrArg (familyTrans P (GridData.ofPlane A) (GridData.ofPlane A)).obj
    (GridHom.ofPlaneHom_id A)).trans (valueTrans_id (gridFamilies k 1 a b) P (GridData.ofPlane A))

/-- The transformation of a composite is the composite of the transformations. -/
def planeValueTransComp (F : PlaneHom A B) (G : PlaneHom B C) :
    (planeValueTrans P A B).obj F ≫ (planeValueTrans P B C).obj G ≅
      (planeValueTrans P A C).obj (F.comp G) :=
  valueTransComp (gridFamilies k 1 a b) P (GridHom.ofPlaneHomComp F G)

section Restriction

variable {K' : SSet.{u + 2}} {a' b' : ℕ} {P' : K' ⟶ nerve (GridPlace.{u + 2} 1 a' b')} {i : K' ⟶ K}
  {f : Fin (a' + 1) →o Fin (a + 1)} {g : Fin (b' + 1) →o Fin (b + 1)} {P}
  (h : i ≫ P = P' ≫ nerveMap (GridPlace.base (ColourMap.id 1) f g))

/-- The families of categories of a grid are compatible with restriction. -/
theorem isBaseChange_gridFamilies {m m' : ℕ} (φ : ColourMap m' m) (f : Fin (a' + 1) →o Fin (a + 1))
    (g : Fin (b' + 1) →o Fin (b + 1)) :
    ComparisonTheorems.TCPresentation.IsBaseChange (gridFamilies.{u, u + 2} k m a b)
      (gridFamilies k m' a' b') (GridData.restriction φ f g).toStrictlyUnitaryPseudofunctor
        (GridPlace.base φ f g) :=
  (GridPlace.isBaseChange_chartFunctor k φ f g).comp (PrOp2.Chart.realize k)

include h

variable (A) in
/-- The restriction of the diagram of a plane is that of its restriction. -/
theorem restrictObj_planeValues :
    restrictObj i (planeValues P A) = planeValues P' (A.restrict f g) :=
  ((isBaseChange_gridFamilies (ColourMap.id 1) f g).restrictObj_valuesAt h _).trans
    (congrArg (familyDiagram P') (GridData.pullback_id_ofPlane A f g))

variable (A B) in
/-- The restrictions of the transformations of morphisms of planes. -/
theorem planeValueTrans_comp_restrictFunctor_heq :
    planeValueTrans P A B ⋙ restrictFunctor i (planeValues P A) (planeValues P B) ≍
      PlaneHom.restrictFunctor f g ⋙ planeValueTrans P' (A.restrict f g) (B.restrict f g) := by
  have H := isBaseChange_gridFamilies (k := k) (ColourMap.id 1) f g
  obtain ⟨F, hF, h'⟩ := H.exists_restrictFunctor_eq h (GridData.ofPlane A) (GridData.ofPlane B)
  have key {L L' M M' : GridData k 1 (Fin (a' + 1)) (Fin (b' + 1))} (hL : L = L') (hM : M = M')
      {X Y : Diagrams K' (PrOp2.{u} k)} (hX : X = familyDiagram P' L) (hY : Y = familyDiagram P' M)
      {F : GridHom L M ⥤ (X ⟶ Y)} (hF : F ≍ familyTrans P' L M) {G : PlaneHom A B ⥤ GridHom L M}
      {R : PlaneHom A B ⥤ PlaneHom (A.restrict f g) (B.restrict f g)}
      {O : PlaneHom (A.restrict f g) (B.restrict f g) ⥤ GridHom L' M'} (hG : G ≍ R ⋙ O) :
      G ⋙ F ≍ R ⋙ O ⋙ familyTrans P' L' M' := by
    subst hL hM hX hY hF hG
    rfl
  exact (heq_of_eq (congrArg (GridHom.ofPlaneFunctor A B ⋙ ·) h')).trans
    (key (GridData.pullback_id_ofPlane A f g) (GridData.pullback_id_ofPlane B f g)
      (H.restrictObj_valuesAt h _) (H.restrictObj_valuesAt h _) hF
        (GridHom.ofPlaneFunctor_comp_pullbackFunctor_heq A B f g))

end Restriction

end PrTensor
