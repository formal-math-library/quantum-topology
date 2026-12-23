/-
The endomorphisms of the unit of a linear Gray category and of its monoidal bicategory.
-/
import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided.Choice
import Canon.Lemmas.FurtherNotions.GrayMonoidal.GrayHomomorphism

/-!
# The endomorphisms of the unit of a linear Gray category

The 1-endomorphisms of an object of a linear Gray category form a monoidal bicategory, whose
associator and unitors are equalities.  The braided category of endomorphisms of its unit is that of
the Gray category.

* `AdditionalLemmas.EndUnit.endUnitBraided_monoidalBicategory`
-/

universe w u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace AdditionalLemmas.EndUnit

open Supplements

section

variable {B : Type*} [Bicategory B]

/-- A 2-morphism that is an equality up to transport is an equality. -/
theorem exists_eqToHom_of_sameCell {a b : B} {f g f' g' : a ⟶ b} {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : SameCell η θ) (hθ : ∃ e, θ = eqToHom e) : ∃ e, η = eqToHom e := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e, rfl⟩ := hθ
  exact ⟨e, by simp⟩

/-- Carrying a 2-morphism along an adjoint equivalence and back does nothing. -/
theorem conjugate_whiskerLeft {a b c : B} {r : a ⟶ b} {s : b ⟶ a} (e : s ≫ r ≅ 𝟙 b) {x y : b ⟶ c}
    (t : x ⟶ y) :
    (λ_ x).inv ≫ e.inv ▷ x ≫ (α_ s r x).hom ≫ s ◁ r ◁ t ≫ (α_ s r y).inv ≫ e.hom ▷ y ≫
      (λ_ y).hom = t := by
  have h : (α_ s r x).hom ≫ s ◁ r ◁ t ≫ (α_ s r y).inv = (s ≫ r) ◁ t := by simp
  calc _ = (λ_ x).inv ≫ e.inv ▷ x ≫ ((α_ s r x).hom ≫ s ◁ r ◁ t ≫ (α_ s r y).inv) ≫ e.hom ▷ y ≫
        (λ_ y).hom := by simp only [Category.assoc]
    _ = t := by
      rw [h, whisker_exchange_assoc, inv_hom_whiskerRight_assoc, Bicategory.id_whiskerLeft]
      simp

variable [Bicategory.Strict B]

/-- The square of two equal 1-morphisms in a strict 2-category is an equality. -/
theorem exists_equalityCell {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (φ : a = a') (ψ : b = b')
    (h : HEq f g) : ∃ e, (equalityCell φ ψ h).hom = eqToHom e := by
  subst φ ψ
  obtain rfl := eq_of_heq h
  refine exists_comp_eqToHom ⟨Strict.comp_id f, ?_⟩ (exists_comp_eqToHom ⟨rfl, rfl⟩
    ⟨(Strict.id_comp f).symm, ?_⟩)
  · rw [Strict.rightUnitor_eqToIso]
    rfl
  · rw [Strict.leftUnitor_eqToIso]
    rfl

/-- Equal 2-morphisms on equal objects are equal after composition with the equality. -/
theorem sameCell_of_heq {a b : B} (h : a = b) {f g : a ⟶ a} {f' g' : b ⟶ b} (hf : HEq f f')
    (hg : HEq g g') {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η') :
    SameCell (η ▷ eqToHom h) (eqToHom h ◁ η') := by
  subst h
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hη
  exact (SameCell.whiskerRight_id η).trans (SameCell.id_whiskerLeft η).symm

end

variable {k : Type w} [Field k] {ι : Type} (C : LinearGrayCat.{w, u} k ι) (i : ι)

/-- The square of the right unitor is an equality. -/
theorem exists_rNat {x y : C.hom i i} (f : x ⟶ y) :
    ∃ e, ((C.monoidalBicategory i).tensorUnit.rNat f).hom = eqToHom e :=
  exists_equalityCell _ _ _

/-- The square of the left unitor is an equality. -/
theorem exists_lNat {x y : C.hom i i} (f : x ⟶ y) :
    ∃ e, ((C.monoidalBicategory i).tensorUnit.lNat f).hom = eqToHom e :=
  exists_equalityCell _ _ _

variable (f g : C.unit i ⟶ C.unit i)

/-- The unit constraints of composition are equalities. -/
theorem exists_unitors {x y : C.hom i i} (f : x ⟶ y) :
    (∃ e, (ρ_ f).hom = eqToHom e) ∧ ∃ e, (λ_ f).hom = eqToHom e :=
  ⟨⟨Strict.comp_id f, by rw [Strict.rightUnitor_eqToIso]; rfl⟩,
    ⟨Strict.id_comp f, by rw [Strict.leftUnitor_eqToIso]; rfl⟩⟩

/-- The first reading of the interchange is an equality. -/
theorem exists_endTensorLeftFirst :
    ∃ e, ((C.monoidalBicategory i).tensorUnit.endTensorLeftFirst (Iso.refl _) f g).hom =
      eqToHom e := by
  refine exists_comp_eqToHom (SameCell.associator_inv _ _ _) (exists_comp_eqToHom
    (exists_whiskerRight_eqToHom _ (exists_inv_eqToHom (exists_rNat C i f))) (exists_comp_eqToHom
    (SameCell.associator_hom _ _ _) (exists_comp_eqToHom (exists_whiskerLeft_eqToHom _
    (exists_comp_eqToHom (exists_whiskerRight_eqToHom _ ⟨rfl, rfl⟩) (exists_comp_eqToHom
    (exists_inv_eqToHom (exists_lNat C i g)) (exists_whiskerLeft_eqToHom _ ⟨rfl, rfl⟩))))
    (exists_comp_eqToHom (SameCell.associator_inv _ _ _) (exists_whiskerRight_eqToHom _
    (exists_comp_eqToHom (exists_inv_eqToHom (exists_eqToHom_of_sameCell (C.sameCell_mapComp i
      (f ×ₘ 𝟙 (C.unit i)) (𝟙 (C.unit i) ×ₘ g)) ?_)) (exists_map₂_eqToHom _ (exists_prod_eqToHom
      (exists_unitors C i f).1 (exists_unitors C i g).2))))))))
  exact exists_whiskerLeft_eqToHom _ (exists_whiskerRight_eqToHom _
    ⟨_, C.interchange_id_left (C.unit i) (𝟙 (C.unit i))⟩)

/-- The second reading of the interchange is the interchange of the Gray category. -/
theorem sameCell_endTensorRightFirst :
    SameCell ((C.monoidalBicategory i).tensorUnit.endTensorRightFirst (Iso.refl _) f g).inv
      ((C.interchange f g).hom ▷ (C.monoidalBicategory i).tensorUnit.rApp (C.unit i)) := by
  have h : SameCell ((C.strictTensor i).tensor.mapComp (𝟙 (C.unit i) ×ₘ g) (f ×ₘ 𝟙 (C.unit i))).inv
      (C.interchange f g).inv := by
    refine ((C.sameCell_mapComp i (𝟙 (C.unit i) ×ₘ g) (f ×ₘ 𝟙 (C.unit i))).trans ?_).inv
    exact (SameCell.whiskerLeft ((C.right _).map_id _) ((SameCell.whiskerRight
      ((C.left _).map_id _) (SameCell.refl _)).trans (SameCell.whiskerRight_id _))).trans
        (SameCell.id_whiskerLeft _)
  refine SameCell.inv (j := whiskerRightIso (C.interchange f g).symm _) ?_
  refine (SameCell.isId_comp (SameCell.associator_inv _ _ _)).trans ((SameCell.isId_comp
    (exists_whiskerRight_eqToHom _ (exists_comp_eqToHom (exists_whiskerRight_eqToHom _ ⟨rfl, rfl⟩)
    (exists_comp_eqToHom (exists_inv_eqToHom (exists_lNat C i g))
    (exists_whiskerLeft_eqToHom _ ⟨rfl, rfl⟩))))).trans ((SameCell.isId_comp
    (SameCell.associator_hom _ _ _)).trans ((SameCell.isId_comp (exists_whiskerLeft_eqToHom _
    (exists_inv_eqToHom (exists_rNat C i f)))).trans ((SameCell.isId_comp
    (SameCell.associator_inv _ _ _)).trans (SameCell.whiskerRight rfl ((SameCell.comp_isId
    (exists_map₂_eqToHom _ (exists_prod_eqToHom (exists_unitors C i f).2
      (exists_unitors C i g).1))).trans h))))))

/-- **The interchange of the endomorphisms of the unit** in the monoidal bicategory is that of the
Gray category. -/
theorem endSwap_monoidalBicategory :
    (C.monoidalBicategory i).tensorUnit.endSwap (Iso.refl _) f g =
      (C.grayMonoid i).endUnitBraiding f g := by
  have h : ((C.monoidalBicategory i).tensorUnit.endTensorLeftFirst (Iso.refl _) f g ≪≫
      ((C.monoidalBicategory i).tensorUnit.endTensorRightFirst (Iso.refl _) f g).symm).hom =
        (C.monoidalBicategory i).tensorUnit.rApp (C.unit i) ◁
          ((C.grayMonoid i).endUnitBraiding f g).hom := by
    have h₁ := C.tensor_unit (C.unit i)
    have hf := obj_heq_of_heq h₁ h₁ (C.right_unit _ _) f
    have hg := obj_heq_of_heq h₁ h₁ (C.left_unit _ _) g
    exact SameCell.eq ((SameCell.isId_comp (exists_endTensorLeftFirst C i f g)).trans
      ((sameCell_endTensorRightFirst C i f g).trans (sameCell_of_heq h₁
        (DefectTQFT.Pasting.comp_heq h₁ h₁ h₁ hf hg) (DefectTQFT.Pasting.comp_heq h₁ h₁ h₁ hg hf)
        ((C.grayMonoid i).endUnitBraiding_hom f g).symm)))
  refine Iso.ext (Eq.trans ?_ (conjugate_whiskerLeft
    ((C.monoidalBicategory i).tensorUnit.rCounitIso (C.unit i))
    ((C.grayMonoid i).endUnitBraiding f g).hom))
  rw [← h]
  rfl

/-- **The braiding of the endomorphisms of the unit** in the monoidal bicategory is that of the Gray
category. -/
theorem braiding_monoidalBicategory (f g : C.EndUnit i) :
    (endUnitBraided (C.monoidalBicategory i)).braiding f g = (C.endUnitBraided i).braiding f g :=
  (endUnitBraided_braiding (C.monoidalBicategory i) (Iso.refl _) f g).trans
    (congrArg Iso.symm (endSwap_monoidalBicategory C i g f))

/-- **The endomorphisms of the unit of a linear Gray category** are, as a braided category, those of
the monoidal bicategory of its 1-endomorphisms. -/
theorem endUnitBraided_monoidalBicategory :
    endUnitBraided (C.monoidalBicategory i) = C.endUnitBraided i :=
  @braidedCategory_ext _ _ _ (endUnitBraided (C.monoidalBicategory i)) (C.endUnitBraided i)
    (funext fun f => funext fun g => braiding_monoidalBicategory C i f g)

end AdditionalLemmas.EndUnit
