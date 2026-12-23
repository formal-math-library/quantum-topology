import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.TensorCat.ComponentCategory
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.TensorCat.DrinfeldCenter

/-!
# Restriction of the Drinfeld centre to a diagonal component

Let `U` be a direct summand of the unit object of a monoidal category `M`, with idempotent `p`.
For an object `X` of the Drinfeld centre, the left and the right action of `p` on `X` agree,
so `X ⊗ U` lies in the diagonal component of `U`, and the half-braiding of `X` restricts to a
half-braiding of it there.  This is a braided monoidal functor
`TensorCat.componentCenter R : Z(M) ⟶ Z(M_pp)`, the comparison of Etingof–Gelaki–Nikshych–Ostrik
between the centre of a multifusion category and that of a component.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat

namespace ComponentCenter

open DrinfeldCenter

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {U : M} (R : Retract U (𝟙_ M))

/-- The idempotent endomorphism of an object given by the right action of the idempotent of
`U`. -/
def act (X : M) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ (R.r ≫ R.i) ≫ (ρ_ X).hom

/-- The inclusion of `X ⊗ U` in `X`. -/
def incl (X : M) : X ⊗ U ⟶ X :=
  X ◁ R.i ≫ (ρ_ X).hom

/-- The projection of `X` to `X ⊗ U`. -/
def proj (X : M) : X ⟶ X ⊗ U :=
  (ρ_ X).inv ≫ X ◁ R.r

/-- `X ⊗ U` is a retract of `X`. -/
@[reassoc (attr := simp)]
theorem incl_proj (X : M) : incl R X ≫ proj R X = 𝟙 (X ⊗ U) := by
  simp [incl, proj, ← MonoidalCategory.whiskerLeft_comp]

/-- The idempotent of the retract `X ⊗ U` of `X`. -/
@[reassoc]
theorem proj_incl (X : M) : proj R X ≫ incl R X = act R X := by
  simp [incl, proj, act]

/-- The inclusion absorbs the idempotent. -/
@[reassoc (attr := simp)]
theorem incl_act (X : M) : incl R X ≫ act R X = incl R X := by
  rw [← proj_incl, incl_proj_assoc]

/-- The projection absorbs the idempotent. -/
@[reassoc (attr := simp)]
theorem act_proj (X : M) : act R X ≫ proj R X = proj R X := by
  rw [← proj_incl, Category.assoc, incl_proj, Category.comp_id]

/-- The inclusion is natural. -/
@[reassoc]
theorem incl_naturality {X Y : M} (f : X ⟶ Y) : f ▷ U ≫ incl R Y = incl R X ≫ f := by
  simp only [incl, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

/-- The projection is natural. -/
@[reassoc]
theorem proj_naturality {X Y : M} (f : X ⟶ Y) : f ≫ proj R Y = proj R X ≫ f ▷ U := by
  simp only [proj, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, whisker_exchange]

/-- The idempotent of a tensor product acts on the second factor. -/
theorem act_tensor (X Y : M) : act R (X ⊗ Y) = X ◁ act R Y := by
  simp only [act]
  monoidal

/-- The idempotent at the first factor of a product, moved to the left of the second. -/
theorem act_whiskerRight (X Y : M) :
    act R X ▷ Y = X ◁ ((λ_ Y).inv ≫ (R.r ≫ R.i) ▷ Y ≫ (λ_ Y).hom) :=
  (whiskerLeft_leftUnitor_conj _ _ _).symm

/-- The idempotent of the unit object is that of `U`. -/
theorem act_unit : act R (𝟙_ M) = R.r ≫ R.i := by
  simp only [act]
  rw [id_whiskerLeft, unitors_equal, unitors_inv_equal]
  simp

/-- The inclusion of `U` in the unit object absorbs the idempotent. -/
@[reassoc]
theorem i_act : R.i ≫ act R (𝟙_ M) = R.i := by
  rw [act_unit, R.retract_assoc]

/-- The inclusions of two factors commute with a morphism in the first one. -/
@[reassoc]
theorem incl_tensor_left {X X' : M} (f : X ⟶ X') (Y : M) :
    (f ▷ U) ▷ (Y ⊗ U) ≫ (incl R X' ⊗ₘ incl R Y) = (incl R X ⊗ₘ incl R Y) ≫ f ▷ Y := by
  rw [← tensorHom_id, ← tensorHom_id f Y, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    incl_naturality, Category.id_comp, Category.comp_id]

/-- The inclusions of two factors commute with a morphism in the second one. -/
@[reassoc]
theorem incl_tensor_right {X X' : M} (Y : M) (f : X ⟶ X') :
    (Y ⊗ U) ◁ (f ▷ U) ≫ (incl R Y ⊗ₘ incl R X') = (incl R Y ⊗ₘ incl R X) ≫ Y ◁ f := by
  rw [← id_tensorHom, ← id_tensorHom Y f, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    incl_naturality, Category.id_comp, Category.comp_id]

variable (X : DrinfeldCenter M)

/-- On a central object the idempotent acts in the same way from the left and from the
right. -/
theorem act_central :
    act R ((forget M).obj X) = (λ_ ((forget M).obj X)).inv ≫
      (R.r ≫ R.i) ▷ (forget M).obj X ≫ (λ_ ((forget M).obj X)).hom := by
  have h := halfBraiding_naturality X (R.r ≫ R.i)
  have h1 : (halfBraiding X (𝟙_ M)).hom =
      (ρ_ ((forget M).obj X)).hom ≫ (λ_ ((forget M).obj X)).inv :=
    HalfBraiding.β_unit_hom (Sigma.snd (show Center M from X))
  rw [h1] at h
  have key : ∀ (Z : M) (p : 𝟙_ M ⟶ 𝟙_ M),
      Z ◁ p ≫ (ρ_ Z).hom ≫ (λ_ Z).inv = ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ p ▷ Z →
        (ρ_ Z).inv ≫ Z ◁ p ≫ (ρ_ Z).hom = (λ_ Z).inv ≫ p ▷ Z ≫ (λ_ Z).hom := by
    intro Z p hp
    rw [← cancel_mono (λ_ Z).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact key _ _ h

variable {R}

/-- The idempotent of a central object is invisible on the right of an object of the
component. -/
theorem act_whiskerRight_eq_id (Z : M) {Y : M}
    (hY : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) Y) : act R Z ▷ Y = 𝟙 _ := by
  rw [act_whiskerRight, ((componentSubcategory_iff_unitor Y).1 hY).1,
    MonoidalCategory.whiskerLeft_id]

/-- The idempotent of a central object is invisible on the left of an object of the
component. -/
theorem whiskerLeft_act_eq_id {Y : M}
    (hY : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) Y) :
    Y ◁ act R ((forget M).obj X) = 𝟙 _ := by
  rw [act_central, whiskerLeft_leftUnitor_conj, ((componentSubcategory_iff_unitor Y).1 hY).2,
    id_whiskerRight]

variable (R)

/-- A central object times `U` lies in the diagonal component. -/
theorem mem_component :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) ((forget M).obj X ⊗ U) := by
  rw [componentSubcategory_iff_unitor]
  constructor
  · have h : (λ_ ((forget M).obj X ⊗ U)).inv ≫ (R.r ≫ R.i) ▷ ((forget M).obj X ⊗ U) ≫
        (λ_ ((forget M).obj X ⊗ U)).hom = act R ((forget M).obj X) ▷ U := by
      rw [act_central]
      simp only [comp_whiskerRight]
      monoidal
    rw [h, act_whiskerRight_eq_id _ (componentSubcategory_retract R)]
  · have h := whiskerLeft_leftUnitor_conj (R.r ≫ R.i) ((forget M).obj X) U
    have h' := componentSubcategory_iff_unitor U |>.1 (componentSubcategory_retract R)
    have h2 : (ρ_ ((forget M).obj X ⊗ U)).inv ≫ ((forget M).obj X ⊗ U) ◁ (R.r ≫ R.i) ≫
        (ρ_ ((forget M).obj X ⊗ U)).hom =
        (forget M).obj X ◁ ((ρ_ U).inv ≫ U ◁ (R.r ≫ R.i) ≫ (ρ_ U).hom) := by
      simp only [MonoidalCategory.whiskerLeft_comp]
      monoidal
    rw [h2, h'.2, MonoidalCategory.whiskerLeft_id]

/-- The restriction of a central object to the component. -/
abbrev obj : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  ⟨(forget M).obj X ⊗ U, mem_component R X⟩

/-- The restricted half-braiding at an object of the component. -/
@[simps]
def βIso (Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    ((forget M).obj X ⊗ U) ⊗ Y.obj ≅ Y.obj ⊗ ((forget M).obj X ⊗ U) where
  hom := incl R _ ▷ Y.obj ≫ (halfBraiding X Y.obj).hom ≫ Y.obj ◁ proj R _
  inv := Y.obj ◁ incl R _ ≫ (halfBraiding X Y.obj).inv ≫ proj R _ ▷ Y.obj
  hom_inv_id := by
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, proj_incl, whiskerLeft_act_eq_id X Y.property,
      Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, incl_proj, id_whiskerRight]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, proj_incl, act_whiskerRight_eq_id _ Y.property,
      Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, incl_proj,
      MonoidalCategory.whiskerLeft_id]

/-- The restricted half-braiding of a central object. -/
def halfBraidingComponent : HalfBraiding (obj R X) where
  β Y := ObjectProperty.isoMk _ (βIso R X Y)
  monoidal Y Y' := by
    apply ObjectProperty.hom_ext
    change incl R ((forget M).obj X) ▷ (Y.obj ⊗ Y'.obj) ≫ (halfBraiding X (Y.obj ⊗ Y'.obj)).hom ≫
        (Y.obj ⊗ Y'.obj) ◁ proj R ((forget M).obj X) =
      (α_ _ _ _).inv ≫ (incl R _ ▷ Y.obj ≫ (halfBraiding X Y.obj).hom ≫ Y.obj ◁ proj R _) ▷ Y'.obj ≫
        (α_ _ _ _).hom ≫
          Y.obj ◁ (incl R _ ▷ Y'.obj ≫ (halfBraiding X Y'.obj).hom ≫ Y'.obj ◁ proj R _) ≫
            (α_ _ _ _).inv
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← comp_whiskerRight, proj_incl, act_whiskerRight_eq_id _ Y'.property,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, halfBraiding_tensor]
    simp only [Category.assoc, tensor_whiskerLeft, whiskerRight_tensor, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc]
  naturality {Y Y'} f := by
    apply ObjectProperty.hom_ext
    change ((forget M).obj X ⊗ U) ◁ f.hom ≫
        (incl R _ ▷ Y'.obj ≫ (halfBraiding X Y'.obj).hom ≫ Y'.obj ◁ proj R _) =
      (incl R _ ▷ Y.obj ≫ (halfBraiding X Y.obj).hom ≫ Y.obj ◁ proj R _) ≫
        f.hom ▷ ((forget M).obj X ⊗ U)
    rw [whisker_exchange_assoc, halfBraiding_naturality_assoc, Category.assoc, Category.assoc,
      whisker_exchange]

/-- The underlying functor of the restriction to the component. -/
@[simps]
def restrict : DrinfeldCenter M ⥤ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
    where
  obj X := obj R X
  map f := ObjectProperty.homMk ((forget M).map f ▷ U)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp f g := ObjectProperty.hom_ext _ (by simp)

/-- The unit comparison of the restriction. -/
@[simps]
def εIsoM : U ≅ (forget M).obj (𝟙_ (DrinfeldCenter M)) ⊗ U where
  hom := R.i ≫ proj R (𝟙_ M)
  inv := incl R (𝟙_ M) ≫ R.r
  hom_inv_id := by
    change (R.i ≫ proj R (𝟙_ M)) ≫ incl R (𝟙_ M) ≫ R.r = 𝟙 U
    rw [Category.assoc, proj_incl_assoc, i_act_assoc, R.retract]
  inv_hom_id := by
    change (incl R (𝟙_ M) ≫ R.r) ≫ R.i ≫ proj R (𝟙_ M) = 𝟙 (𝟙_ M ⊗ U)
    rw [Category.assoc, ← Category.assoc R.r, ← act_unit, act_proj, incl_proj]

/-- The tensor comparison of the restriction. -/
@[simps]
def μIsoM (Y : DrinfeldCenter M) :
    ((forget M).obj X ⊗ U) ⊗ ((forget M).obj Y ⊗ U) ≅ (forget M).obj (X ⊗ Y) ⊗ U where
  hom := (incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)
  inv := incl R ((forget M).obj X ⊗ (forget M).obj Y) ≫ (proj R _ ⊗ₘ proj R _)
  hom_inv_id := by
    change ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)) ≫
      incl R ((forget M).obj X ⊗ (forget M).obj Y) ≫ (proj R _ ⊗ₘ proj R _) = 𝟙 _
    rw [Category.assoc, proj_incl_assoc, act_tensor, tensorHom_def' (incl R _) (incl R _), Category.assoc,
      ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, incl_act,
      ← tensorHom_def'_assoc, tensorHom_comp_tensorHom, incl_proj, incl_proj,
      MonoidalCategory.id_tensorHom_id]
  inv_hom_id := by
    change (incl R ((forget M).obj X ⊗ (forget M).obj Y) ≫ (proj R _ ⊗ₘ proj R _)) ≫
      (incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y) =
        𝟙 (((forget M).obj X ⊗ (forget M).obj Y) ⊗ U)
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, proj_incl, proj_incl, tensorHom_def,
      act_whiskerRight, ← act_central, ← act_tensor, Category.assoc, act_proj, act_proj, incl_proj]

/-- The restriction to the component, with its monoidal structure. -/
instance restrictMonoidal : (restrict R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (εIsoM R)
      μIso := fun X Y => ObjectProperty.isoMk _ (μIsoM R X Y)
      μIso_hom_natural_left := fun {X X'} f Y => ObjectProperty.hom_ext _ (by
        change ((forget M).map f ▷ U) ▷ ((forget M).obj Y ⊗ U) ≫
            (incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X' ⊗ (forget M).obj Y) =
          ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)) ≫
            ((forget M).map f ▷ (forget M).obj Y) ▷ U
        rw [Category.assoc, ← proj_naturality, incl_tensor_left_assoc])
      μIso_hom_natural_right := fun {X X'} Y f => ObjectProperty.hom_ext _ (by
        change ((forget M).obj Y ⊗ U) ◁ ((forget M).map f ▷ U) ≫
            (incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj Y ⊗ (forget M).obj X') =
          ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj Y ⊗ (forget M).obj X)) ≫
            ((forget M).obj Y ◁ (forget M).map f) ▷ U
        rw [Category.assoc, ← proj_naturality, incl_tensor_right_assoc])
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)) ▷
              ((forget M).obj Z ⊗ U) ≫
            ((incl R _ ⊗ₘ incl R _) ≫
              proj R (((forget M).obj X ⊗ (forget M).obj Y) ⊗ (forget M).obj Z)) ≫
              (α_ ((forget M).obj X) ((forget M).obj Y) ((forget M).obj Z)).hom ▷ U =
          (α_ _ _ _).hom ≫ ((forget M).obj X ⊗ U) ◁
              ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj Y ⊗ (forget M).obj Z)) ≫
            (incl R _ ⊗ₘ incl R _) ≫
              proj R ((forget M).obj X ⊗ ((forget M).obj Y ⊗ (forget M).obj Z))
        simp only [Category.assoc, ← proj_naturality]
        rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, proj_incl, proj_incl,
          Category.id_comp, Category.id_comp]
        have e1 : (incl R ((forget M).obj X) ⊗ₘ incl R ((forget M).obj Y)) ≫
            act R ((forget M).obj X ⊗ (forget M).obj Y) =
              incl R ((forget M).obj X) ⊗ₘ incl R ((forget M).obj Y) := by
          rw [act_tensor, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, incl_act]
        have e2 : (incl R ((forget M).obj Y) ⊗ₘ incl R ((forget M).obj Z)) ≫
            act R ((forget M).obj Y ⊗ (forget M).obj Z) =
              incl R ((forget M).obj Y) ⊗ₘ incl R ((forget M).obj Z) := by
          rw [act_tensor, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, incl_act]
        rw [e1, e2, ← associator_naturality_assoc])
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change R.i ▷ ((forget M).obj X ⊗ U) ≫ (λ_ _).hom =
          (R.i ≫ proj R (𝟙_ M)) ▷ ((forget M).obj X ⊗ U) ≫
            ((incl R _ ⊗ₘ incl R _) ≫ proj R (𝟙_ M ⊗ (forget M).obj X)) ≫
              (λ_ ((forget M).obj X)).hom ▷ U
        rw [Category.assoc, ← proj_naturality, tensorHom_def, Category.assoc,
          ← comp_whiskerRight_assoc, Category.assoc, proj_incl]
        rw [i_act, leftUnitor_naturality_assoc, incl_proj, Category.comp_id])
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change ((forget M).obj X ⊗ U) ◁ R.i ≫ (ρ_ _).hom =
          ((forget M).obj X ⊗ U) ◁ (R.i ≫ proj R (𝟙_ M)) ≫
            ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ 𝟙_ M)) ≫
              (ρ_ ((forget M).obj X)).hom ▷ U
        rw [Category.assoc, ← proj_naturality, tensorHom_def', Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, proj_incl]
        rw [i_act, rightUnitor_naturality_assoc, incl_proj, Category.comp_id]) }

/-- The half-braidings commute with the restricted morphisms. -/
private theorem restrict_comm {X Y : DrinfeldCenter M} (f : X ⟶ Y)
    (W : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (restrict R).map f ▷ W ≫ ((halfBraidingComponent R Y).β W).hom =
      ((halfBraidingComponent R X).β W).hom ≫ W ◁ (restrict R).map f := by
  apply ObjectProperty.hom_ext
  change ((forget M).map f ▷ U) ▷ W.obj ≫
      (incl R _ ▷ W.obj ≫ (halfBraiding Y W.obj).hom ≫ W.obj ◁ proj R _) =
    (incl R _ ▷ W.obj ≫ (halfBraiding X W.obj).hom ≫ W.obj ◁ proj R _) ≫
      W.obj ◁ ((forget M).map f ▷ U)
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, incl_naturality, comp_whiskerRight_assoc,
    halfBraiding_comm_assoc, ← MonoidalCategory.whiskerLeft_comp, proj_naturality,
    MonoidalCategory.whiskerLeft_comp]

/-- The half-braidings are compatible with the unit comparison. -/
private theorem restrict_ε
    (W : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    Functor.LaxMonoidal.ε (restrict R) ▷ W ≫
        ((halfBraidingComponent R (𝟙_ (DrinfeldCenter M))).β W).hom =
      ((𝟙_ (Center (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)).2.β W).hom ≫
        W ◁ Functor.LaxMonoidal.ε (restrict R) := by
  apply ObjectProperty.hom_ext
  change (R.i ≫ proj R (𝟙_ M)) ▷ W.obj ≫ (incl R (𝟙_ M) ▷ W.obj ≫
      (halfBraiding (𝟙_ (DrinfeldCenter M)) W.obj).hom ≫ W.obj ◁ proj R (𝟙_ M)) =
    ((R.i ▷ W.obj ≫ (λ_ W.obj).hom) ≫ (ρ_ W.obj).inv ≫ W.obj ◁ R.r) ≫
      W.obj ◁ (R.i ≫ proj R (𝟙_ M))
  simp only [Category.assoc]
  have e : R.r ≫ R.i ≫ proj R (𝟙_ M) = proj R (𝟙_ M) := by
    rw [← Category.assoc, ← act_unit, act_proj]
  rw [← comp_whiskerRight_assoc, Category.assoc, proj_incl, i_act,
    ← MonoidalCategory.whiskerLeft_comp, e]
  exact congrArg (R.i ▷ W.obj ≫ ·) (Category.assoc (λ_ W.obj).hom (ρ_ W.obj).inv _)

/-- The half-braidings are compatible with the tensor comparisons. -/
private theorem restrict_μ (X Y : DrinfeldCenter M)
    (W : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    Functor.LaxMonoidal.μ (restrict R) X Y ▷ W ≫
        ((halfBraidingComponent R (X ⊗ Y)).β W).hom =
      ((α_ ((restrict R).obj X) ((restrict R).obj Y) W).hom ≫
        (restrict R).obj X ◁ ((halfBraidingComponent R Y).β W).hom ≫
          (α_ ((restrict R).obj X) W ((restrict R).obj Y)).inv ≫
            ((halfBraidingComponent R X).β W).hom ▷ (restrict R).obj Y ≫
              (α_ W ((restrict R).obj X) ((restrict R).obj Y)).hom) ≫
        W ◁ Functor.LaxMonoidal.μ (restrict R) X Y := by
  apply ObjectProperty.hom_ext
  change ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)) ▷ W.obj ≫
      (incl R ((forget M).obj X ⊗ (forget M).obj Y) ▷ W.obj ≫
        ((α_ _ _ _).hom ≫ (forget M).obj X ◁ (halfBraiding Y W.obj).hom ≫ (α_ _ _ _).inv ≫
          (halfBraiding X W.obj).hom ▷ (forget M).obj Y ≫ (α_ _ _ _).hom) ≫
        W.obj ◁ proj R ((forget M).obj X ⊗ (forget M).obj Y)) =
    ((α_ _ _ _).hom ≫
      ((forget M).obj X ⊗ U) ◁
          (incl R _ ▷ W.obj ≫ (halfBraiding Y W.obj).hom ≫ W.obj ◁ proj R _) ≫
        (α_ _ _ _).inv ≫
          (incl R _ ▷ W.obj ≫ (halfBraiding X W.obj).hom ≫ W.obj ◁ proj R _) ▷
              ((forget M).obj Y ⊗ U) ≫
            (α_ _ _ _).hom) ≫
      W.obj ◁ ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y))
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, Category.assoc, proj_incl, act_tensor, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, incl_act]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [tensorHom_def (incl R ((forget M).obj X)) (incl R ((forget M).obj Y)),
    MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc W.obj (incl R ((forget M).obj X)),
    ← comp_whiskerRight_assoc (W.obj ◁ proj R ((forget M).obj X)),
    ← MonoidalCategory.whiskerLeft_comp, proj_incl, whiskerLeft_act_eq_id X W.property,
    id_whiskerRight, Category.id_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc (incl R ((forget M).obj X) ▷ W.obj),
    ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc ((forget M).obj X ⊗ U)
      (W.obj ◁ proj R ((forget M).obj Y)),
    ← MonoidalCategory.whiskerLeft_comp, proj_incl, whiskerLeft_act_eq_id Y W.property,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc]

/-- The restriction takes the braiding of the centre to the restricted half-braidings. -/
private theorem restrict_braided (X Y : DrinfeldCenter M) :
    Functor.LaxMonoidal.μ (restrict R) X Y ≫ (restrict R).map (β_ X Y).hom =
      ((halfBraidingComponent R X).β ((restrict R).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (restrict R) Y X := by
  apply ObjectProperty.hom_ext
  change ((incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj X ⊗ (forget M).obj Y)) ≫
      (halfBraiding X ((forget M).obj Y)).hom ▷ U =
    (incl R _ ▷ ((forget M).obj Y ⊗ U) ≫ (halfBraiding X ((forget M).obj Y ⊗ U)).hom ≫
        ((forget M).obj Y ⊗ U) ◁ proj R _) ≫
      (incl R _ ⊗ₘ incl R _) ≫ proj R ((forget M).obj Y ⊗ (forget M).obj X)
  simp only [Category.assoc]
  rw [← proj_naturality, tensorHom_def, Category.assoc, halfBraiding_naturality_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, proj_incl, tensorHom_def,
    Category.assoc, ← act_tensor, act_proj]

end ComponentCenter

/-- The restriction of the Drinfeld centre of `M` to the diagonal component of a direct summand
of the unit object. -/
def componentCenter {M : Type u} [Category.{v} M] [MonoidalCategory M] {U : M}
    (R : Retract U (𝟙_ M)) :
    DrinfeldCenter M ⥤
      DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  Center.liftFunctor (ComponentCenter.restrict R)
    (fun X => ComponentCenter.halfBraidingComponent R X) (ComponentCenter.restrict_comm R)

/-- The restriction to a component is monoidal. -/
instance componentCenterMonoidal {M : Type u} [Category.{v} M] [MonoidalCategory M] {U : M}
    (R : Retract U (𝟙_ M)) : (componentCenter R).Monoidal :=
  Center.liftFunctorMonoidal (ComponentCenter.restrict R)
    (fun X => ComponentCenter.halfBraidingComponent R X) (ComponentCenter.restrict_comm R)
    (ComponentCenter.restrict_ε R) (ComponentCenter.restrict_μ R)

/-- The restriction to a component is braided. -/
instance componentCenterBraided {M : Type u} [Category.{v} M] [MonoidalCategory M] {U : M}
    (R : Retract U (𝟙_ M)) : (componentCenter R).Braided :=
  Center.liftFunctorBraided (ComponentCenter.restrict R)
    (fun X => ComponentCenter.halfBraidingComponent R X) (ComponentCenter.restrict_comm R)
    (ComponentCenter.restrict_ε R) (ComponentCenter.restrict_μ R)
    (ComponentCenter.restrict_braided R)

/-- The restriction to a component is additive. -/
instance componentCenter_additive {M : Type u} [Category.{v} M] [MonoidalCategory M]
    [Preadditive M] [MonoidalPreadditive M] {U : M} (R : Retract U (𝟙_ M)) :
    (componentCenter R).Additive where
  map_add {X Y f g} := DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ (by
    change (DrinfeldCenter.forget M).map (f + g) ▷ U =
      (DrinfeldCenter.forget M).map f ▷ U + (DrinfeldCenter.forget M).map g ▷ U
    rw [Functor.map_add, MonoidalPreadditive.add_whiskerRight]))

/-- The restriction to a component is linear. -/
instance componentCenter_linear {M : Type u} [Category.{v} M] [MonoidalCategory M]
    [Preadditive M] [MonoidalPreadditive M] (k : Type w) [Semiring k] [Linear k M]
    [MonoidalLinear k M] {U : M} (R : Retract U (𝟙_ M)) :
    (componentCenter R).Linear k where
  map_smul {X Y} f c := DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ (by
    change (DrinfeldCenter.forget M).map (c • f) ▷ U =
      c • ((DrinfeldCenter.forget M).map f ▷ U)
    rw [Functor.map_smul, MonoidalLinear.smul_whiskerRight]))

end TensorCat

end
