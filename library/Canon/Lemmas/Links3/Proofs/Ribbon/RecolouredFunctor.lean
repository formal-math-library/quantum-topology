import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlicedFunctor
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours

/-!
# Evaluation of sliced diagrams with any colours

The proofs evaluate sliced diagrams whose colours and coupons are taken from any sets and are
interpreted by objects and morphisms of a ribbon category `C`. This is the evaluation of the diagram
that is coloured by these objects and morphisms themselves, and the tensor structures correspond.
So it is the official functor of Reshetikhin and Turaev, `TensorCat.RibbonStructure.tangleCalculus`,
after the change of colours. This applies to the readings of ribbon graphs in a ribbon category,
`RibbonDiagramB.OtherBridge.RibbonReading`.

## Main definitions and results

* `Published3.Links.SlicedEvaluation.recolour`: the functor that colours diagrams by the objects and
  morphisms that their colours and coupons stand for.
* `Published3.Links.SlicedEvaluation.recolourIso`: evaluation is evaluation after recolouring.
* `Published3.Links.SlicedEvaluation.isMonoidal_recolourIso`: so are the tensor structures.
* `Published3.Links.SlicedEvaluation.calculusIso`: evaluation is the functor of Reshetikhin and
  Turaev after recolouring.
* `Published3.Links.SlicedEvaluation.readingIso`: the case of a reading of ribbon graphs.
-/

universe w' w v' u' v u

open CategoryTheory MonoidalCategory RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Published2.Links.RibbonGraph (sliceFunctor sliceFunctorCompEvalIso)

noncomputable section

namespace Published3.Links.SlicedEvaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'} (F : κ → C)
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The morphism by which a coupon is interpreted, as a colour of coupons. -/
def couponValue {s t : List (TangleEnd κ)} (box : Coupon s t) :
    CouponColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)) :=
  eqToHom (endsObject_map_comp _root_.id F s) ≫ G box ≫
    eqToHom (endsObject_map_comp _root_.id F t).symm

/-- The functor that colours a diagram by the objects and the morphisms that its colours and its
coupons stand for. -/
def recolour : DiagramCategory κ Coupon ⥤ DiagramCategory C (CouponColour C) where
  obj X := ⟨X.ends.map (Prod.map F _root_.id)⟩
  map {X Y} f := Quotient.map (sa := isotopySetoid X.ends Y.ends)
    (sb := isotopySetoid (X.ends.map (Prod.map F _root_.id)) (Y.ends.map (Prod.map F _root_.id)))
    (SlicedTangle.mapColours F (couponValue F G))
    (fun _ _ h => Equivalent.mapColours F (couponValue F G) h) f
  map_id X := rfl
  map_comp f g := by
    induction f using hom_ind with | h d => ?_
    induction g using hom_ind with | h e => ?_
    exact homMk_eq_of_slices List.map_append

/-- Recolouring respects rows side by side. -/
theorem recolour_obj_tensor (X Y : DiagramCategory κ Coupon) :
    (recolour F G).obj X ⊗ (recolour F G).obj Y = (recolour F G).obj (X ⊗ Y) :=
  DiagramCategory.ext List.map_append.symm

/-- Diagrams between equal rows with the same slices give the same morphism. -/
theorem homMk_comp_eqToHom {κ' : Type*}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type*}
    {X X' Y Y' : DiagramCategory κ' Coupon'} (hX : X = X') (hY : Y = Y')
    (d : SlicedTangle κ' Coupon' X.ends Y.ends) (d' : SlicedTangle κ' Coupon' X'.ends Y'.ends)
    (h : d.slices = d'.slices) : homMk d ≫ eqToHom hY = eqToHom hX ≫ homMk d' := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, homMk_eq_of_slices h]

/-- Recolouring is a tensor functor. -/
@[instance_reducible]
def recolourMonoidal : (recolour F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ _)
      μIso := fun X Y => eqToIso (recolour_obj_tensor F G X Y)
      μIso_hom_natural_left := fun {X Y} f Z => by
        induction f using hom_ind with | h d => ?_
        exact homMk_comp_eqToHom (recolour_obj_tensor F G X Z) (recolour_obj_tensor F G Y Z)
          ((d.mapColours F (couponValue F G)).whiskerRight (Z.ends.map (Prod.map F _root_.id)))
          ((d.whiskerRight Z.ends).mapColours F (couponValue F G))
          (map_mapColours_whisker F (couponValue F G) d.slices [] Z.ends).symm
      μIso_hom_natural_right := fun {X Y} Z f => by
        induction f using hom_ind with | h d => ?_
        exact homMk_comp_eqToHom (recolour_obj_tensor F G Z X) (recolour_obj_tensor F G Z Y)
          ((d.mapColours F (couponValue F G)).whiskerLeft (Z.ends.map (Prod.map F _root_.id)))
          ((d.whiskerLeft Z.ends).mapColours F (couponValue F G))
          (map_mapColours_whisker F (couponValue F G) d.slices Z.ends []).symm
      associativity := fun X Y Z => by
        simp only [eqToIso.hom, associator_hom_eq, eqToHom_map, eqToHom_whiskerRight,
          whiskerLeft_eqToHom, eqToHom_trans]
      left_unitality := fun X => by
        rw [leftUnitor_hom_eq, leftUnitor_hom_eq, eqToHom_map, eqToIso.hom, eqToHom_trans]
        exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
      right_unitality := fun X => by
        rw [rightUnitor_hom_eq, rightUnitor_hom_eq, eqToHom_map, eqToIso.hom, eqToHom_trans]
        exact ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).symm }

variable {F G}

/-- The coupons of a recoloured diagram, read back. -/
theorem pullCoupon_couponValue :
    (pullCoupon _root_.id F Canon.RenormalizedInvariant.couponColour (couponValue F G) :
      ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)) = G := by
  funext s t box
  show eqToHom _ ≫ (eqToHom _ ≫ G box ≫ eqToHom _) ≫ eqToHom _ = G box
  simp

variable [BraidedCategory C] [RibbonCategory C]

omit [RightRigidCategory C] [MonoidalCategory C] [BraidedCategory C] [RibbonCategory C] in
private theorem comp_eqToHom_eq {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (hA : A = A')
    (hB : B' = B) (h : f = eqToHom hA ≫ g ≫ eqToHom hB) :
    f ≫ eqToHom hB.symm = eqToHom hA ≫ g := by
  subst hA hB
  simpa using h

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
private theorem inv_comp_eqToHom_eq {P P' P'' A A' B B' : C} {i : P ≅ A ⊗ B} {i' : P' ≅ A' ⊗ B'}
    (hP : P = P') (hP' : P' = P'') (hA : A = A') (hB : B = B')
    (h : i.hom = eqToHom hP ≫ i'.hom ≫ eqToHom (by rw [hA, hB])) :
    i.inv ≫ eqToHom (hP.trans hP') =
      (eqToHom hA ⊗ₘ eqToHom hB) ≫ i'.inv ≫ eqToHom hP' := by
  subst hP hP' hA hB
  obtain rfl : i = i' := Iso.ext (by simpa using h)
  simp

/-- **Evaluation with any colours.** The evaluation of the proofs, for any interpretation of colours
and coupons that respects the coupon moves, is the evaluation of the recoloured diagrams. -/
def recolourIso (hG : RespectsCouponMoves F G) :
    DiagramCategory.evaluation hG ≅ recolour F G ⋙ evalFunctor :=
  NatIso.ofComponents (fun X => eqToIso (endsObject_map_comp _root_.id F X.ends).symm)
    fun {X Y} f => by
      induction f using hom_ind with | h d => ?_
      have h := evalPath_mapColours _root_.id F Canon.RenormalizedInvariant.couponColour
        (couponValue F G) d.isPath
      rw [pullCoupon_couponValue] at h
      exact comp_eqToHom_eq (endsObject_map_comp _root_.id F X.ends).symm
        (endsObject_map_comp _root_.id F Y.ends) h

attribute [local instance] recolourMonoidal

/-- **The tensor structure with any colours.** The isomorphism respects the tensor structures, that
of the proofs on the left and the composite one on the right. -/
theorem isMonoidal_recolourIso (hG : RespectsCouponMoves F G) :
    NatTrans.IsMonoidal (recolourIso hG).hom := by
  refine ⟨?_, fun X Y => ?_⟩
  · exact congrArg (𝟙 (𝟙_ C) ≫ ·)
      (evalFunctor.map_id (𝟙_ (DiagramCategory C (CouponColour C)))).symm
  · have h := inv_comp_eqToHom_eq _ (congrArg evalFunctor.obj (recolour_obj_tensor F G X Y))
      (endsObject_map_comp _root_.id F X.ends).symm (endsObject_map_comp _root_.id F Y.ends).symm
      (tensorListAppendIso_hom_map _root_.id F Y.ends X.ends)
    refine h.trans ?_
    rw [← eqToHom_map evalFunctor (recolour_obj_tensor F G X Y)]
    rfl

/-- **Evaluation with any colours is the functor of Reshetikhin and Turaev.** Colour a sliced
diagram by the objects and the morphisms that its colours and coupons stand for, and take a ribbon
graph with this diagram. The official value of the graph is the value of the diagram. -/
def calculusIso (hG : RespectsCouponMoves F G) (r : TensorCat.RibbonStructure C)
    (hr : ∀ X : C, r.twist.hom.app X = (RibbonCategory.twist X).hom) :
    DiagramCategory.evaluation hG ≅ recolour F G ⋙ (sliceFunctor C).inv ⋙ r.tangleCalculus :=
  recolourIso hG ≪≫ Functor.isoWhiskerLeft (recolour F G)
    ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (sliceFunctor C).asEquivalence.counitIso.symm _ ≪≫
        Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (sliceFunctor C).inv (sliceFunctorCompEvalIso r hr))

/-- **The functor of a reading is the functor of Reshetikhin and Turaev after the change of
colours.** A reading replaces each colour of a ribbon graph by an object of a ribbon category and
each coupon by a morphism. -/
def readingIso {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [RightRigidCategory B]
    (J : RibbonReading B C) (r : TensorCat.RibbonStructure C)
    (hr : ∀ X : C, r.twist.hom.app X = (RibbonCategory.twist X).hom) :
    J.functor ≅ recolour J.up J.boxMap ⋙ (sliceFunctor C).inv ⋙ r.tangleCalculus :=
  calculusIso (respectsCouponMoves J.up J.boxMap) r hr

end Published3.Links.SlicedEvaluation
