/-
The half-braiding of a central structure as an exchange of a left and a right action.
-/
import Canon.Published5.CentralStructure

/-!
# Half-braidings and actions

The half-braiding `F X ⊗ Y ≅ Y ⊗ F X` of a central structure on `F : B ⥤ C` is natural in both
objects and compatible with tensor products and units in both, and at the values of `F` it is the
image of the braiding of `B`.

So it exchanges the action `F X ⊗ Y` of `B` on `C` with the action `Y ⊗ F X`: it carries the
constraints of the first one, made into an action on the other side by the reversed braiding of `B`,
to the constraints of the second.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] {F : B ⥤ C} [F.Monoidal]
  (s : CentralStructure F)

attribute [local instance] BraidedCategory.CentralFunctor.braided
  CentralStructure.isMonoidal_iso

/-- The identification with the values of `F` is natural. -/
theorem objIso_naturality {X X' : B} (f : X ⟶ X') :
    (s.centralFunctor.toCenter.map f).f ≫ (s.objIso X').hom = (s.objIso X).hom ≫ F.map f :=
  s.iso.hom.naturality f

/-- The isomorphism of the underlying functor carries the half-braiding of the centre to that of the
central structure. -/
@[reassoc]
theorem objIso_halfBraiding (X : B) (Y : C) :
    (s.objIso X).hom ▷ Y ≫ (s.halfBraiding X Y).hom =
      ((s.centralFunctor.toCenter.obj X).2.β Y).hom ≫ Y ◁ (s.objIso X).hom := by
  simp [halfBraiding]

/-- The half-braiding is natural in the object of `C`. -/
@[reassoc]
theorem halfBraiding_naturality_right (X : B) {Y Y' : C} (f : Y ⟶ Y') :
    F.obj X ◁ f ≫ (s.halfBraiding X Y').hom = (s.halfBraiding X Y).hom ≫ f ▷ F.obj X := by
  rw [← cancel_epi ((s.objIso X).hom ▷ Y), ← whisker_exchange_assoc, objIso_halfBraiding,
    objIso_halfBraiding_assoc, HalfBraiding.naturality_assoc, whisker_exchange]

/-- The half-braiding is natural in the object of `B`. -/
@[reassoc]
theorem halfBraiding_naturality_left {X X' : B} (f : X ⟶ X') (Y : C) :
    F.map f ▷ Y ≫ (s.halfBraiding X' Y).hom = (s.halfBraiding X Y).hom ≫ Y ◁ F.map f := by
  rw [← cancel_epi ((s.objIso X).hom ▷ Y), ← comp_whiskerRight_assoc, ← objIso_naturality,
    comp_whiskerRight_assoc, objIso_halfBraiding, objIso_halfBraiding_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← objIso_naturality, MonoidalCategory.whiskerLeft_comp,
    Center.Hom.comm_assoc]

/-- The half-braiding at a tensor product of `C`. -/
theorem halfBraiding_tensor (X : B) (Y Z : C) :
    (s.halfBraiding X (Y ⊗ Z)).hom =
      (α_ (F.obj X) Y Z).inv ≫ (s.halfBraiding X Y).hom ▷ Z ≫ (α_ Y (F.obj X) Z).hom ≫
        Y ◁ (s.halfBraiding X Z).hom ≫ (α_ Y Z (F.obj X)).inv := by
  rw [← cancel_epi ((s.objIso X).hom ▷ (Y ⊗ Z)), objIso_halfBraiding, HalfBraiding.monoidal]
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, objIso_halfBraiding,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc Y, objIso_halfBraiding,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- The tensorator of the underlying functor of a central functor. -/
theorem exists_objIso_μ (X X' : B) :
    ∃ m : (s.centralFunctor.toCenter.obj X).1 ⊗ (s.centralFunctor.toCenter.obj X').1 ⟶
        (s.centralFunctor.toCenter.obj (X ⊗ X')).1,
      m = (μ s.centralFunctor.toCenter X X').f ∧
        m ≫ (s.objIso (X ⊗ X')).hom = ((s.objIso X).hom ⊗ₘ (s.objIso X').hom) ≫ μ F X X' :=
  ⟨_, rfl, (congrArg (· ≫ _) (Category.id_comp _).symm).trans
    (NatTrans.IsMonoidal.tensor (τ := s.iso.hom) X X')⟩

/-- The half-braiding of a tensor product of `B`. -/
@[reassoc]
theorem μ_halfBraiding (X X' : B) (Y : C) :
    μ F X X' ▷ Y ≫ (s.halfBraiding (X ⊗ X') Y).hom =
      (α_ (F.obj X) (F.obj X') Y).hom ≫ F.obj X ◁ (s.halfBraiding X' Y).hom ≫
        (α_ (F.obj X) Y (F.obj X')).inv ≫ (s.halfBraiding X Y).hom ▷ F.obj X' ≫
          (α_ Y (F.obj X) (F.obj X')).hom ≫ Y ◁ μ F X X' := by
  let Φ := s.centralFunctor.toCenter
  obtain ⟨m, hm, h'⟩ := s.exists_objIso_μ X X'
  have h : m ▷ Y ≫ ((Φ.obj (X ⊗ X')).2.β Y).hom =
      ((α_ _ _ _).hom ≫ _ ◁ ((Φ.obj X').2.β Y).hom ≫ (α_ _ _ _).inv ≫
        ((Φ.obj X).2.β Y).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ Y ◁ m := by
    subst hm
    exact (μ Φ X X').comm Y
  rw [← cancel_epi (((s.objIso X).hom ⊗ₘ (s.objIso X').hom) ▷ Y), ← comp_whiskerRight_assoc, ← h',
    comp_whiskerRight_assoc, objIso_halfBraiding, reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp,
    h', tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight]
  simp only [Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj X),
    objIso_halfBraiding, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, objIso_halfBraiding,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc]

/-- The half-braiding of the unit of `B`. -/
@[reassoc]
theorem ε_halfBraiding (Y : C) :
    ε F ▷ Y ≫ (s.halfBraiding (𝟙_ B) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ε F := by
  let Φ := s.centralFunctor.toCenter
  obtain ⟨e, he⟩ : ∃ e : 𝟙_ C ⟶ (Φ.obj (𝟙_ B)).1, e = (ε Φ).f := ⟨_, rfl⟩
  have h : e ▷ Y ≫ ((Φ.obj (𝟙_ B)).2.β Y).hom = ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ Y ◁ e := by
    subst he
    exact (ε Φ).comm Y
  have h' : e ≫ (s.objIso (𝟙_ B)).hom = ε F := by
    subst he
    exact (congrArg (· ≫ _) (Category.id_comp _).symm).trans
      (NatTrans.IsMonoidal.unit (τ := s.iso.hom))
  rw [← h', comp_whiskerRight_assoc, objIso_halfBraiding, reassoc_of% h,
    MonoidalCategory.whiskerLeft_comp]

/-- The half-braiding at the image of `B` is the image of the braiding. -/
theorem halfBraiding_μ (X X' : B) :
    (s.halfBraiding X (F.obj X')).hom ≫ μ F X' X = μ F X X' ≫ F.map (β_ X X').hom := by
  let Φ := s.centralFunctor.toCenter
  obtain ⟨m, hm, h⟩ := s.exists_objIso_μ X X'
  obtain ⟨m', hm', h'⟩ := s.exists_objIso_μ X' X
  have hβ : m ≫ (Φ.map (β_ X X').hom).f = ((Φ.obj X).2.β (Φ.obj X').1).hom ≫ m' := by
    subst hm hm'
    exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := Φ) X X')
  rw [← cancel_epi ((s.objIso X).hom ⊗ₘ (s.objIso X').hom), ← reassoc_of% h, ← objIso_naturality,
    reassoc_of% hβ, h', tensorHom_def, Category.assoc, halfBraiding_naturality_right_assoc,
    objIso_halfBraiding_assoc, tensorHom_def', Category.assoc]

/-- The half-braiding at the image of `B`, written with the tensorators. -/
theorem halfBraiding_obj (X X' : B) :
    (s.halfBraiding X (F.obj X')).hom = μ F X X' ≫ F.map (β_ X X').hom ≫ δ F X' X := by
  rw [← cancel_mono (μ F X' X), halfBraiding_μ]
  simp

/-- Acting on the right by a tensor product. -/
theorem halfBraiding_assoc (Y : C) (X X' : B) :
    (s.halfBraiding (X ⊗ X') Y).hom ≫ Y ◁ δ F X X' ≫ (α_ Y (F.obj X) (F.obj X')).inv =
      (F.map (β_ X' X).inv ▷ Y ≫ δ F X' X ▷ Y ≫ (α_ (F.obj X') (F.obj X) Y).hom) ≫
        (s.halfBraiding X' (F.obj X ⊗ Y)).hom ≫ (s.halfBraiding X Y).hom ▷ F.obj X' := by
  have h : F.map (β_ X' X).inv ≫ δ F X' X ≫ (s.halfBraiding X' (F.obj X)).hom = δ F X X' := by
    simp [halfBraiding_obj, ← Functor.map_comp_assoc]
  have h' := congrArg (· ▷ Y) h
  simp only [comp_whiskerRight] at h'
  rw [← cancel_epi (μ F X X' ▷ Y), μ_halfBraiding_assoc, halfBraiding_tensor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h']
  simp

/-- Acting on the right commutes with acting on the left. -/
theorem halfBraiding_middle (X : B) (Y : C) (X' : B) :
    ((α_ (F.obj X') (F.obj X) Y).inv ≫ μ F X' X ▷ Y ≫ F.map (β_ X' X).hom ▷ Y ≫ δ F X X' ▷ Y ≫
        (α_ (F.obj X) (F.obj X') Y).hom) ≫ F.obj X ◁ (s.halfBraiding X' Y).hom =
      (s.halfBraiding X' (F.obj X ⊗ Y)).hom ≫ (α_ (F.obj X) Y (F.obj X')).hom := by
  simp [halfBraiding_tensor, halfBraiding_obj]

/-- Acting on the right commutes with acting on the left, for the inverse half-braiding. -/
theorem halfBraiding_middle_inv (X : B) (Y : C) (X' : B) :
    (α_ (F.obj X) Y (F.obj X')).hom ≫ F.obj X ◁ (s.halfBraiding X' Y).inv =
      (s.halfBraiding X' (F.obj X ⊗ Y)).inv ≫ (α_ (F.obj X') (F.obj X) Y).inv ≫ μ F X' X ▷ Y ≫
        F.map (β_ X' X).hom ▷ Y ≫ δ F X X' ▷ Y ≫ (α_ (F.obj X) (F.obj X') Y).hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← halfBraiding_middle]
  simp

/-- Acting on the right by the unit. -/
theorem halfBraiding_unit (Y : C) :
    (s.halfBraiding (𝟙_ B) Y).hom ≫ Y ◁ η F ≫ (ρ_ Y).hom = η F ▷ Y ≫ (λ_ Y).hom := by
  rw [← cancel_epi (ε F ▷ Y), ε_halfBraiding_assoc]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- Moving an acting object from the first factor of a tensor product to the second commutes with
acting on the left. -/
theorem halfBraiding_balancing (X X' : B) (Y Z : C) :
    ((s.halfBraiding X' (F.obj X ⊗ Y)).hom ▷ Z ≫ (α_ (F.obj X ⊗ Y) (F.obj X') Z).hom) ≫
        (α_ (F.obj X) Y (F.obj X' ⊗ Z)).hom =
      (((α_ (F.obj X') (F.obj X) Y).inv ≫ μ F X' X ▷ Y) ≫ F.map (β_ X' X).hom ▷ Y ≫
          δ F X X' ▷ Y ≫ (α_ (F.obj X) (F.obj X') Y).hom) ▷ Z ≫
        (α_ (F.obj X) (F.obj X' ⊗ Y) Z).hom ≫
          F.obj X ◁ ((s.halfBraiding X' Y).hom ▷ Z ≫ (α_ Y (F.obj X') Z).hom) := by
  have h := congrArg (· ▷ Z) (s.halfBraiding_middle X Y X')
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp] at h ⊢
  rw [← associator_naturality_middle_assoc, reassoc_of% h, pentagon]

/-- The inverse half-braiding at a tensor product of `C`. -/
theorem halfBraiding_tensor_inv (X : B) (Y Z : C) :
    (s.halfBraiding X (Y ⊗ Z)).inv =
      (α_ Y Z (F.obj X)).hom ≫ Y ◁ (s.halfBraiding X Z).inv ≫ (α_ Y (F.obj X) Z).inv ≫
        (s.halfBraiding X Y).inv ▷ Z ≫ (α_ (F.obj X) Y Z).hom := by
  rw [← cancel_epi (s.halfBraiding X (Y ⊗ Z)).hom, Iso.hom_inv_id, halfBraiding_tensor]
  simp

/-- The associator of three factors carries the exchange in the first two to that in the first. -/
theorem halfBraiding_assoc_first (X : B) (Y Z W : C) :
    ((s.halfBraiding X Y).hom ▷ Z ≫ (α_ Y (F.obj X) Z).hom) ▷ W ≫
        (α_ Y (F.obj X ⊗ Z) W).hom ≫ Y ◁ (α_ (F.obj X) Z W).hom =
      (α_ (F.obj X ⊗ Y) Z W).hom ≫
        (s.halfBraiding X Y).hom ▷ (Z ⊗ W) ≫ (α_ Y (F.obj X) (Z ⊗ W)).hom := by
  simp

/-- The associator of three factors carries the exchange of the last two. -/
theorem halfBraiding_assoc_middle (X : B) (Y Z W : C) :
    (((α_ Y (F.obj X) Z).inv ≫ (s.halfBraiding X Y).inv ▷ Z) ≫ (α_ (F.obj X) Y Z).hom) ▷ W ≫
        ((s.halfBraiding X (Y ⊗ Z)).hom ▷ W ≫ (α_ (Y ⊗ Z) (F.obj X) W).hom) ≫
          (α_ Y Z (F.obj X ⊗ W)).hom =
      (α_ Y (F.obj X ⊗ Z) W).hom ≫
        Y ◁ ((s.halfBraiding X Z).hom ▷ W ≫ (α_ Z (F.obj X) W).hom) := by
  simp [halfBraiding_tensor]

/-- The associator of three factors commutes with acting on the right. -/
theorem halfBraiding_assoc_last (X : B) (Y Z W : C) :
    (((α_ (Y ⊗ Z) (F.obj X) W).inv ≫ (s.halfBraiding X (Y ⊗ Z)).inv ▷ W) ≫
          (α_ (F.obj X) (Y ⊗ Z) W).hom) ≫ F.obj X ◁ (α_ Y Z W).hom =
      (α_ Y Z (F.obj X ⊗ W)).hom ≫
        Y ◁ (((α_ Z (F.obj X) W).inv ≫ (s.halfBraiding X Z).inv ▷ W) ≫ (α_ (F.obj X) Z W).hom) ≫
          ((α_ Y (F.obj X) (Z ⊗ W)).inv ≫ (s.halfBraiding X Y).inv ▷ (Z ⊗ W)) ≫
            (α_ (F.obj X) Y (Z ⊗ W)).hom := by
  simp [halfBraiding_tensor_inv]

/-- The inverse half-braiding commutes with the tensorator. -/
@[reassoc]
theorem halfBraiding_inv_δ (X Y Z : B) :
    (s.halfBraiding Z (F.obj (X ⊗ Y))).inv ≫ F.obj Z ◁ δ F X Y =
      δ F X Y ▷ F.obj Z ≫ (s.halfBraiding Z (F.obj X ⊗ F.obj Y)).inv := by
  rw [Iso.inv_comp_eq, ← halfBraiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The tensorator, with the inverse half-braiding, carries the associator of `B` to the exchange of
the left and the right action. -/
theorem δ_halfBraiding (X Y Z : B) :
    F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) ≫
        F.obj X ◁ (δ F Y Z ≫ (s.halfBraiding Z (F.obj Y)).inv) =
      (δ F (X ⊗ Y) Z ≫ (s.halfBraiding Z (F.obj (X ⊗ Y))).inv) ≫ F.obj Z ◁ δ F X Y ≫
        ((α_ (F.obj Z) (F.obj X) (F.obj Y)).inv ≫ μ F Z X ▷ F.obj Y) ≫
          F.map (β_ Z X).hom ▷ F.obj Y ≫ δ F X Z ▷ F.obj Y ≫
            (α_ (F.obj X) (F.obj Z) (F.obj Y)).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, ← Functor.OplaxMonoidal.associativity_assoc,
    halfBraiding_middle_inv, Category.assoc, halfBraiding_inv_δ_assoc, Category.assoc]

/-- The half-braiding is natural in both objects. -/
theorem whisker_halfBraiding {X X' : B} {Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.obj X ◁ g ≫ F.map f ▷ Y') ≫ (s.halfBraiding X' Y').hom =
      (s.halfBraiding X Y).hom ≫ g ▷ F.obj X ≫ Y' ◁ F.map f := by
  rw [Category.assoc, halfBraiding_naturality_left, halfBraiding_naturality_right_assoc]

/-- The inverse half-braiding with the image of `B` undoes the exchange of the left and the right
action. -/
theorem exchange_halfBraiding_inv (X X' : B) (Y : C) :
    F.obj X ◁ 𝟙 (F.obj X' ⊗ Y) =
      (((α_ (F.obj X) (F.obj X') Y).inv ≫ μ F X X' ▷ Y) ≫ F.map (β_ X X').hom ▷ Y ≫
        δ F X' X ▷ Y ≫ (α_ (F.obj X') (F.obj X) Y).hom) ≫ 𝟙 _ ≫
          ((α_ (F.obj X') (F.obj X) Y).inv ≫ (s.halfBraiding X (F.obj X')).inv ▷ Y) ≫
            (α_ (F.obj X) (F.obj X') Y).hom := by
  have h := congrArg (· ▷ Y) (s.halfBraiding_obj X X')
  simp only [comp_whiskerRight] at h
  simp [← reassoc_of% h]

/-- The half-braiding of a tensor product of `B`, in terms of the right action. -/
theorem halfBraiding_δ (Y : C) (X X' : B) :
    (s.halfBraiding (X ⊗ X') Y).hom ≫ Y ◁ δ F X X' =
      (F.map (β_ X' X).inv ▷ Y ≫ δ F X' X ▷ Y ≫ (α_ (F.obj X') (F.obj X) Y).hom) ≫
        (s.halfBraiding X' (F.obj X ⊗ Y)).hom ≫ (s.halfBraiding X Y).hom ▷ F.obj X' ≫
          (α_ Y (F.obj X) (F.obj X')).hom := by
  have h := s.halfBraiding_assoc Y X X' =≫ (α_ Y (F.obj X) (F.obj X')).hom
  simpa using h

/-- The half-braiding commutes with acting on the right. -/
theorem halfBraiding_right (Y : C) (X X' : B) :
    (F.map (β_ X' X).inv ▷ Y ≫ δ F X' X ▷ Y ≫ (α_ (F.obj X') (F.obj X) Y).hom) ≫
        F.obj X' ◁ (s.halfBraiding X Y).hom =
      (s.halfBraiding (X ⊗ X') Y).hom ≫ Y ◁ (δ F X X' ≫ (s.halfBraiding X' (F.obj X)).inv) ≫
        ((α_ Y (F.obj X') (F.obj X)).inv ≫ (s.halfBraiding X' Y).inv ▷ F.obj X) ≫
          (α_ (F.obj X') Y (F.obj X)).hom := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% s.halfBraiding_δ, ← halfBraiding_naturality_right_assoc, halfBraiding_tensor]
  simp

end Published5.CentralStructure

end
