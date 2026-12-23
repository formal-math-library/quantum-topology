/-
Labels of comparisons of companions of labelled 2-cells.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CellLabels
import Canon.Lemmas.StatementNotions.Dicategory.CompanionTensor

/-!
# Labels of comparisons of companions

For labelled 2-cells, tensor products multiply the labels of 2-morphisms. Their constraints have the
label `1`, and so do all comparisons between the 1-morphisms that isomorphisms of 0-cells give.

## Main results

* `StatementNotions.HomotopyTwoCategory.HasLabelOne.liftComp`,
  `StatementNotions.HomotopyTwoCategory.HasLabelOne.liftTensor`: the comparisons for composites and
  for tensor products.
-/

noncomputable section

namespace StatementNotions.HomotopyTwoCategory

open CategoryTheory Bicategory FieldTheoryResults HomBicategory
open scoped CategoryTheory.Prod

variable {N A : Type} [CommMonoid N] [CommMonoid A]
  {X Y Z X' Y' : HomotopyTwoCategory (LabelledCells.dicategory N A)}

/-- The label of a tensor product of isomorphisms. -/
theorem label_tensorHomIso {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (i : f ≅ g) (j : f' ≅ g') :
    label ((tensorAssociator (LabelledCells.dicategory N A)).tensorHomIso i j).hom =
      label i.hom * label j.hom :=
  Quotient.inductionOn₂ (motive := fun η θ => label
    ((tensor (LabelledCells.dicategory N A)).map₂ (η ×ₘ θ : f ×ₘ f' ⟶ g ×ₘ g')) = label η * label θ)
      i.hom j.hom fun h k => congrArg Prod.snd (isTensorTwo_tensorTwo h k).choose.hom.down

/-- The label of the comparison of the tensor product of identities with the identity. -/
theorem label_tensorIdIso (X Y : HomotopyTwoCategory (LabelledCells.dicategory N A)) :
    label ((tensorAssociator (LabelledCells.dicategory N A)).tensorIdIso X Y).hom = 1 :=
  label_eq_one_of_isCompanionClass (isCompanionClass_tensor_mapId X Y)

/-- The isomorphism `i` of 1-morphisms has the label `1`. -/
def HasLabelOne {f g : X ⟶ Y} (i : f ≅ g) : Prop :=
  label i.hom = 1

namespace HasLabelOne

variable {f g h : X ⟶ Y} {f' g' : X' ⟶ Y'} {i : f ≅ g} {j : g ≅ h} {k : f' ≅ g'}

/-- Identities have the label `1`. -/
theorem refl (f : X ⟶ Y) : HasLabelOne (Iso.refl f) := rfl

/-- Inverses have the label `1`. -/
theorem symm (hi : HasLabelOne i) : HasLabelOne i.symm := label_inv i hi

/-- Composites have the label `1`. -/
theorem trans (hi : HasLabelOne i) (hj : HasLabelOne j) : HasLabelOne (i ≪≫ j) :=
  (label_comp _ _).trans (by rw [hi, hj, one_mul])

/-- Equalities have the label `1`. -/
theorem eqToIso (e : f = g) : HasLabelOne (eqToIso e) := by
  subst e
  rfl

/-- Tensor products have the label `1`. -/
theorem tensor (hi : HasLabelOne i) (hk : HasLabelOne k) :
    HasLabelOne ((tensor (LabelledCells.dicategory N A)).map₂Iso
      (Iso.prod i k : f ×ₘ f' ≅ g ×ₘ g')) :=
  (label_tensorHomIso i k).trans (by rw [hi, hk, one_mul])

/-- The comparison for an identity has the label `1`. -/
theorem companionId (X : HomotopyTwoCategory (LabelledCells.dicategory N A)) :
    HasLabelOne (companionId X) :=
  (label_eq_of_corresponds (corresponds_transport (isOver_companionArrow (𝟙 X.cell))
    (isOver_id (𝟙 X)) (Iso.refl (𝟙 X)))).symm

/-- The comparison for a composite has the label `1`. -/
theorem liftComp {φ : X.cell ⟶ Y.cell} {ψ : Y.cell ⟶ Z.cell} {H : X ⟶ Y} {H' : Y ⟶ Z}
    {u : companionHom φ ≅ H} {v : companionHom ψ ≅ H'} (hu : HasLabelOne u) (hv : HasLabelOne v) :
    HasLabelOne (liftComp u v) :=
  trans ((label_eq_of_corresponds (corresponds_companionComp φ ψ)).symm.trans
    (label_inv (λ_ (𝟙 X)) rfl)) (trans ((label_whiskerRight _ _).trans hu)
      ((label_whiskerLeft _ _).trans hv))

/-- The comparison for a tensor product has the label `1`. -/
theorem liftTensor {φ : X.cell ⟶ Y.cell} {ψ : X'.cell ⟶ Y'.cell} {H : X ⟶ Y} {H' : X' ⟶ Y'}
    {u : companionHom φ ≅ H} {v : companionHom ψ ≅ H'} (hu : HasLabelOne u) (hv : HasLabelOne v) :
    HasLabelOne (liftTensor u v) :=
  trans ((label_eq_of_corresponds (corresponds_companionTensor φ ψ)).symm.trans
    (label_inv _ (label_tensorIdIso X X'))) (hu.tensor hv)

end HasLabelOne

end StatementNotions.HomotopyTwoCategory
