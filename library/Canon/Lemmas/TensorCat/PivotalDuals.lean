import Canon.Lemmas.CategoryTheory.TwoSidedDualTurn
import Canon.Lemmas.Pivotal.Functors
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalFunctorDual

/-!
# Pivotal functors and two-sided duals

In a pivotal category the dual of an object is a dual on both sides.  A two-sided dual is pivotal if
it agrees with this one.  A monoidal functor is pivotal if and only if it takes pivotal two-sided
duals to pivotal ones, and it is enough to know this for objects that generate the category by
tensor products.

## Main definitions

* `CategoryTheory.TwoSidedDualB.IsPivotal`
* `CategoryTheory.TwoSidedDualB.map`: the image under a monoidal functor.

## Main results

* `TensorCat.isPivotalFunctor_iff_forall_isPivotal`
* `CategoryTheory.TwoSidedDualB.isPivotal_map_tensor`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory.TwoSidedDualB

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {X X' Y Y' : C}

/-- A morphism is balanced if and only if its two mates agree. -/
theorem exists_balanced_iff {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} {f : X ⟶ Y} :
    (∃ g, D.Balanced E f g) ↔
      @Pivotal.MatesAgree C _ _ X X' Y Y' D.right D.left E.right E.left f := by
  let := D.right
  let := D.left
  let := E.right
  let := E.left
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact (CenterInduction.eq_rightMate_of_evaluation X X' Y Y' f g h₁).symm.trans
      (CenterInduction.eq_leftMate_of_evaluation X X' Y Y' f g h₂.symm)
  · intro h
    refine ⟨Pivotal.rightMate X X' Y Y' f, Pivotal.rightMate_evaluation X X' Y Y' f, ?_⟩
    rw [h]
    exact (Pivotal.leftMate_evaluation X X' Y Y' f).symm

/-- The morphism that balances a given one is unique. -/
theorem Balanced.unique {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} {f : X ⟶ Y}
    {g g' : Y' ⟶ X'} (h : D.Balanced E f g) (h' : D.Balanced E f g') : g = g' :=
  @PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq _ _ _ _ _ _ D.right _ _
    (h.1.trans h'.1.symm)

/-- Two two-sided duals that agree are isomorphic. -/
theorem Balanced.exists_iso {D : TwoSidedDualB X X'} {E : TwoSidedDualB X Y'} {g : Y' ⟶ X'}
    (h : D.Balanced E (𝟙 X) g) : ∃ i : Y' ≅ X', i.hom = g := by
  obtain ⟨g', h'⟩ : ∃ g', E.Balanced D (𝟙 X) g' := exists_balanced_iff.2
    (@CenterInduction.matesAgree_id_symm _ _ _ _ _ D.right D.left _ E.right E.left
      (exists_balanced_iff.1 ⟨g, h⟩))
  have h₁ := h'.comp h
  have h₂ := h.comp h'
  rw [Category.comp_id] at h₁ h₂
  exact ⟨⟨g, g', h₁.unique (.id _), h₂.unique (.id _)⟩, rfl⟩

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

variable (X) in
/-- The dual of an object of a pivotal category, as a two-sided dual. -/
def pivotal : TwoSidedDualB X (Xᘁ : C) :=
  ofRightDual PivotalCategoryB.leftDualPairing X

/-- A two-sided dual in a pivotal category *is pivotal* if it agrees with the dual of the pivotal
structure. -/
def IsPivotal (D : TwoSidedDualB X X') : Prop :=
  ∃ g, D.Balanced (pivotal X) (𝟙 X) g

theorem isPivotal_pivotal : (pivotal X).IsPivotal :=
  ⟨_, .id _⟩

/-- A two-sided dual is pivotal if and only if some isomorphism carries its two evaluations to those
of the pivotal structure. -/
theorem isPivotal_iff_exists_iso {D : TwoSidedDualB X X'} :
    D.IsPivotal ↔ ∃ φ : X' ≅ (Xᘁ : C), (pivotal X).Balanced D (𝟙 X) φ.hom := by
  constructor
  · rintro ⟨φ, h⟩
    obtain ⟨i, rfl⟩ := h.exists_iso
    exact ⟨i.symm, Balanced.symm (f := Iso.refl _) h⟩
  · rintro ⟨i, h⟩
    exact ⟨_, Balanced.symm (f := Iso.refl _) h⟩

variable (C) in
theorem isPivotal_unit : (unit C).IsPivotal :=
  exists_balanced_iff.2 PivotalCategoryB.matesAgree_id_unit

/-- Tensor products of pivotal duals are pivotal. -/
theorem IsPivotal.tensor {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} (hD : D.IsPivotal)
    (hE : E.IsPivotal) : (D.tensor E).IsPivotal :=
  exists_balanced_iff.2 (@PivotalCategoryB.matesAgree_id_tensor _ _ _ _ _ _ _ _ _ D.right D.left
    E.right E.left (exists_balanced_iff.1 hD) (exists_balanced_iff.1 hE))

/-- In a pivotal category every morphism is balanced. -/
theorem IsPivotal.exists_balanced {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'}
    (hD : D.IsPivotal) (hE : E.IsPivotal) (f : X ⟶ Y) : ∃ g, D.Balanced E f g :=
  exists_balanced_iff.2 (@PivotalCategoryB.matesAgree_of_matesAgree_id _ _ _ _ _ _ _ _ _ D.right
    D.left E.right E.left (exists_balanced_iff.1 hD) (exists_balanced_iff.1 hE) f)

/-- A two-sided dual is pivotal if an isomorphism to an object with a pivotal dual is balanced. -/
theorem IsPivotal.of_iso {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} (hE : E.IsPivotal)
    (f : X ≅ Y) {g : Y' ⟶ X'} (h : D.Balanced E f.hom g) : D.IsPivotal := by
  obtain ⟨g', h'⟩ := hE.exists_balanced isPivotal_pivotal f.inv
  have := h.comp h'
  rw [Iso.hom_inv_id] at this
  exact ⟨_, this⟩

/-- An object is a pivotal dual of each of its pivotal duals. -/
theorem IsPivotal.flip {D : TwoSidedDualB X X'} (hD : D.IsPivotal) : D.flip.IsPivotal := by
  obtain ⟨g, hg⟩ := hD
  obtain ⟨i, rfl⟩ := hg.exists_iso
  have h : (pivotal X).flip.IsPivotal :=
    exists_balanced_iff.2 (PivotalCategoryB.matesAgree_id_rightDual X)
  exact h.of_iso i.symm (Balanced.symm (g := Iso.refl X) hg.flip)

end Pivotal

variable {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The image of a two-sided dual under a monoidal functor. -/
def map (D : TwoSidedDualB X X') (F : C ⥤ B) [F.Monoidal] :
    TwoSidedDualB (F.obj X) (F.obj X') where
  right := @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ X X' D.right
  left := @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ X' X D.left

variable (F : C ⥤ B) [F.Monoidal]

/-- A monoidal functor takes balanced morphisms to balanced morphisms. -/
theorem Balanced.map {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} {f : X ⟶ Y} {g : Y' ⟶ X'}
    (h : D.Balanced E f g) : (D.map F).Balanced (E.map F) (F.map f) (F.map g) := by
  constructor
  · change F.map g ▷ F.obj X ≫ μ F X' X ≫ F.map D.right.evaluation' ≫ η F =
      F.obj Y' ◁ F.map f ≫ μ F Y' Y ≫ F.map E.right.evaluation' ≫ η F
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp_assoc, ← F.map_comp_assoc, h.1]
  · change F.map f ▷ F.obj Y' ≫ μ F Y Y' ≫ F.map E.left.evaluation' ≫ η F =
      F.obj X ◁ F.map g ≫ μ F X X' ≫ F.map D.left.evaluation' ≫ η F
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp_assoc, ← F.map_comp_assoc, h.2]

/-- The comparison of a monoidal functor with the unit objects is balanced. -/
theorem balanced_ε : (unit B).Balanced ((unit C).map F) (ε F) (η F) := by
  constructor
  · change _ ≫ (ρ_ (𝟙_ B)).hom = _ ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (ρ_ (𝟙_ C)).hom ≫ η F
    rw [← Functor.LaxMonoidal.right_unitality_assoc, rightUnitor_naturality]
  · change _ ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (ρ_ (𝟙_ C)).hom ≫ η F = _ ≫ (ρ_ (𝟙_ B)).hom
    rw [← unitors_equal, ← unitors_equal, ← Functor.LaxMonoidal.left_unitality_assoc,
      leftUnitor_naturality]

/-- The comparison of a monoidal functor with tensor products is balanced. -/
theorem balanced_μ (D : TwoSidedDualB X X') (E : TwoSidedDualB Y Y') :
    ((D.map F).tensor (E.map F)).Balanced ((D.tensor E).map F) (μ F X Y) (δ F Y' X') := by
  constructor
  · refine Eq.trans ?_ (congrArg (F.obj (Y' ⊗ X') ◁ μ F X Y ≫ ·)
      (@Functor.map_tensor_evaluation _ _ _ _ _ _ F _ X Y X' Y' D.right E.right)).symm
    simp only [MonoidalCategory.tensorHom_def', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  · refine (congrArg (μ F X Y ▷ F.obj (Y' ⊗ X') ≫ ·)
      (@Functor.map_tensor_evaluation _ _ _ _ _ _ F _ Y' X' Y X E.left D.left)).trans ?_
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp]
    rfl

section Pivotal

variable [RightRigidCategory B] [PivotalCategoryB B]

theorem isPivotal_map_unit : ((unit C).map F).IsPivotal :=
  (isPivotal_unit B).of_iso (Functor.Monoidal.εIso F).symm
    (Balanced.symm (f := Functor.Monoidal.εIso F) (g := (Functor.Monoidal.εIso F).symm)
      (balanced_ε F))

variable {F} in
/-- If a monoidal functor takes two two-sided duals to pivotal ones, then also their tensor
product. -/
theorem isPivotal_map_tensor {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'}
    (hD : (D.map F).IsPivotal) (hE : (E.map F).IsPivotal) : ((D.tensor E).map F).IsPivotal :=
  (hD.tensor hE).of_iso (Functor.Monoidal.μIso F X Y).symm
    (Balanced.symm (f := Functor.Monoidal.μIso F X Y) (g := (Functor.Monoidal.μIso F Y' X').symm)
      (balanced_μ F D E))

end Pivotal

end CategoryTheory.TwoSidedDualB

namespace TensorCat

open TwoSidedDualB

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [RightRigidCategory B]
  [PivotalCategoryB B] {F : C ⥤ B} [F.Monoidal]

/-- A monoidal functor is pivotal if and only if it takes the duals of the pivotal structure to
pivotal ones. -/
theorem isPivotalFunctor_iff_forall_isPivotal :
    IsPivotalFunctor F ↔ ∀ X : C, ((pivotal X).map F).IsPivotal := by
  refine forall_congr' fun X => ?_
  have h : (∃ φ, (pivotal (F.obj X)).Balanced ((pivotal X).map F) (𝟙 _) φ) ↔
      ((pivotal X).map F).IsPivotal := by
    refine Iff.trans ⟨fun ⟨φ, h⟩ => ?_, fun ⟨φ, h⟩ => ⟨_, h⟩⟩ isPivotal_iff_exists_iso.symm
    obtain ⟨i, rfl⟩ := h.exists_iso
    exact ⟨i, h⟩
  refine Iff.trans (exists_congr fun φ => ?_) h
  rw [TwoSidedDualB.Balanced, MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight,
    Category.id_comp, eq_comm (b := F.obj X ◁ φ ≫ _)]
  rfl

/-- A pivotal functor takes pivotal two-sided duals to pivotal ones. -/
theorem IsPivotalFunctor.isPivotal_map (hF : IsPivotalFunctor F) {X X' : C}
    {D : TwoSidedDualB X X'} (hD : D.IsPivotal) : (D.map F).IsPivotal := by
  obtain ⟨g, hg⟩ := hD
  exact (isPivotalFunctor_iff_forall_isPivotal.1 hF X).of_iso (F.mapIso (Iso.refl X)) (hg.map F)

end TensorCat
