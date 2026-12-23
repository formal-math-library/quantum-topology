import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints

/-!
# Points with isomorphic cells

The structure of a family of 1-cells over a preorder, of a point of a collage and of a point of a
plane is carried along isomorphisms of the cells.

## Main definitions

* `PrTensor.OrderFamily.transport`: the transport of families of 1-cells.
* `BraidedDualizability.TensModel.CollagePoint.transport`: the transport of points of a collage.
* `BraidedDualizability.BrTensModel.PlanePoint.transport`: the transport of points of a plane.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace PrTensor.OrderFamily

variable {E : Type u} [Bicategory.{w, v} E] {P : Type} [Preorder P] {o : P → E}

/-- The family with 1-cells that are isomorphic to those of a given one. -/
def transport (x : OrderFamily o) (c : ∀ (i j : P) (_ : i ≤ j), o i ⟶ o j)
    (u : ∀ (i j : P) (h : i ≤ j), x.cell i j h ≅ c i j h) : OrderFamily o where
  cell := c
  compIso h h' := whiskerRightIso (u _ _ h).symm _ ≪≫ whiskerLeftIso _ (u _ _ h').symm ≪≫
    x.compIso h h' ≪≫ u _ _ _
  unitIso i := x.unitIso i ≪≫ u i i le_rfl
  compIso_assoc {i j l p} h h' h'' := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
    rw [← whisker_exchange_assoc, reassoc_of% (x.compIso_assoc h h' h'')]
    simp
  compIso_lu {i j} h := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
    rw [← whisker_exchange_assoc, reassoc_of% (x.compIso_lu h)]
    simp
  compIso_ru {i j} h := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
    rw [reassoc_of% (x.compIso_ru h)]
    simp

/-- A family is isomorphic to each family to which it is transported. -/
def transportIso (x : OrderFamily o) (c : ∀ (i j : P) (_ : i ≤ j), o i ⟶ o j)
    (u : ∀ (i j : P) (h : i ≤ j), x.cell i j h ≅ c i j h) : x ≅ x.transport c u :=
  isoMk u (fun {i j l} h h' => by simp [transport, ← whisker_exchange_assoc]) fun _ => rfl

end PrTensor.OrderFamily

namespace BraidedDualizability

open PrTensor (OrderFamily)
open BrTensModel (CollagePoints CollageArrow)

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace TensModel.CollagePoint

variable {B : Collage k P}

/-- An isomorphism of cells as one of 1-cells of the bicategory of a collage. -/
def arrowIso {i j : P} (h : i ≤ j) {X Y : B.Cell i j h} (u : X ≅ Y) :
    (⟨h, X⟩ : CollageArrow B ⟨i⟩ ⟨j⟩) ≅ ⟨h, Y⟩ where
  hom := u.hom
  inv := u.inv
  hom_inv_id := u.hom_inv_id
  inv_hom_id := u.inv_hom_id

section

variable (e : CollagePoint B) (c : ∀ (i j : P) (h : i ≤ j), B.Cell i j h)
  (u : ∀ (i j : P) (h : i ≤ j), e.cell i j h ≅ c i j h)

/-- The point with cells that are isomorphic to those of a given one. -/
def transport : CollagePoint B :=
  ofFamily (OrderFamily.transport ((familyFunctor B).obj e) (fun _ _ h => ⟨h, c _ _ h⟩)
    fun _ _ h => arrowIso h (u _ _ h))

/-- A point is isomorphic to each point to which it is transported. -/
def transportIso : e ≅ e.transport c u :=
  let v := OrderFamily.transportIso ((familyFunctor B).obj e) _ fun _ _ h => arrowIso h (u _ _ h)
  isoMk u v.hom.comp_comm v.hom.unit_comm

end

end TensModel.CollagePoint

namespace BrTensModel.PlanePoint

open TensModel

variable {A : Plane k P Q} (e : PlanePoint A)
  (c : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), A.Cell i j h p q g)
  (u : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), e.cell i j h p q g ≅ c i j h p q g)

/-- The point of a plane with cells that are isomorphic to those of a given one. -/
def transport : PlanePoint A :=
  ofFamily (OrderFamily.transport ((familyFunctor A).obj e)
    (fun p q g => ⟨g, (e.row p q g).transport _ fun i j h => u i j h p q g⟩)
    fun p q g => Plane.RowArrow.isoMk ((e.row p q g).transportIso _ fun i j h => u i j h p q g))

/-- A point is isomorphic to each point to which it is transported. -/
def transportIso : e ≅ e.transport c u :=
  let v := OrderFamily.transportIso ((familyFunctor A).obj e)
    (fun p q g => ⟨g, (e.row p q g).transport _ fun i j h => u i j h p q g⟩)
    fun p q g => Plane.RowArrow.isoMk ((e.row p q g).transportIso _ fun i j h => u i j h p q g)
  isoMk (fun p q g => (e.row p q g).transportIso _ fun i j h => u i j h p q g)
    (fun g g' i j h => congrArg (fun w => CollagePoint.Hom.app w i j h) (v.hom.comp_comm g g'))
    fun p i j h => congrArg (fun w => CollagePoint.Hom.app w i j h) (v.hom.unit_comm p)

end BrTensModel.PlanePoint

end BraidedDualizability
