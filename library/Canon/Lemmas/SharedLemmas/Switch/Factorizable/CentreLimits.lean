/-
The forgetful functor from the Drinfeld centre creates the limits and colimits that the tensor
product preserves.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Limits and colimits in the Drinfeld centre

If tensoring with every object on either side preserves limits of some shape, then the forgetful
functor from the Drinfeld centre creates them: the half-braidings of a diagram induce one on its
limit. The same holds for colimits. So the centre of an abelian rigid category is abelian, with
kernels and cokernels computed in the category.

* `SharedLemmas.Factorizable.createsLimitsForget`, `createsColimitsForget`: the two constructions.
* `SharedLemmas.Factorizable.exists_abelian_and_exact_forget`: the centre of an abelian rigid
  category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.DrinfeldCenter

universe w w' v u

namespace SharedLemmas.Factorizable

variable {J : Type w} [Category.{w'} J] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braidings of a diagram in the centre, as an isomorphism of diagrams. -/
def diagramBraiding (K : J ⥤ DrinfeldCenter C) (U : C) :
    (K ⋙ forget C) ⋙ tensorRight U ≅ (K ⋙ forget C) ⋙ tensorLeft U :=
  NatIso.ofComponents (fun j => halfBraiding (K.obj j) U) fun f => halfBraiding_comm (K.map f) U

section Limits

/-- Morphisms into `U ⊗ X` for a limit `X` that `U ⊗ -` preserves are determined by their
components. -/
theorem whiskerLeft_hom_ext {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) {U W : C}
    [PreservesLimit F (tensorLeft U)] {f g : W ⟶ U ⊗ c.pt}
    (h : ∀ j, f ≫ U ◁ c.π.app j = g ≫ U ◁ c.π.app j) : f = g :=
  (isLimitOfPreserves (tensorLeft U) hc).hom_ext h

variable [∀ U : C, PreservesLimitsOfShape J (tensorLeft U)]
  [∀ U : C, PreservesLimitsOfShape J (tensorRight U)]

/-- The isomorphism `X ⊗ U ≅ U ⊗ X` for the limit `X` of a diagram in the centre. -/
def limitBraiding (K : J ⥤ DrinfeldCenter C) {c : Cone (K ⋙ forget C)} (hc : IsLimit c) (U : C) :
    c.pt ⊗ U ≅ U ⊗ c.pt :=
  (isLimitOfPreserves (tensorRight U) hc).conePointsIsoOfNatIso
    (isLimitOfPreserves (tensorLeft U) hc) (diagramBraiding K U)

/-- The isomorphism for the limit lies over the half-braidings of the diagram. -/
@[reassoc]
theorem limitBraiding_comp (K : J ⥤ DrinfeldCenter C) {c : Cone (K ⋙ forget C)} (hc : IsLimit c)
    (U : C) (j : J) : (limitBraiding K hc U).hom ≫ U ◁ c.π.app j =
      c.π.app j ▷ U ≫ (halfBraiding (K.obj j) U).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp (isLimitOfPreserves (tensorRight U) hc)
    (isLimitOfPreserves (tensorLeft U) hc) (diagramBraiding K U) j

/-- A morphism into the limit commutes with the half-braidings if its components do. -/
theorem comp_limitBraiding (K : J ⥤ DrinfeldCenter C) {c : Cone (K ⋙ forget C)} (hc : IsLimit c)
    {Z : DrinfeldCenter C} (p : ∀ j, Z ⟶ K.obj j) {l : (forget C).obj Z ⟶ c.pt}
    (hl : ∀ j, l ≫ c.π.app j = (forget C).map (p j)) (U : C) :
    l ▷ U ≫ (limitBraiding K hc U).hom = (halfBraiding Z U).hom ≫ U ◁ l :=
  whiskerLeft_hom_ext hc fun j => by
    rw [Category.assoc, limitBraiding_comp, ← comp_whiskerRight_assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hl]
    exact halfBraiding_comm (p j) U

/-- The limit of a diagram in the centre, with its half-braiding. -/
def limitObj (K : J ⥤ DrinfeldCenter C) {c : Cone (K ⋙ forget C)} (hc : IsLimit c) :
    DrinfeldCenter C :=
  mk c.pt
    { β := limitBraiding K hc
      monoidal := fun U U' => whiskerLeft_hom_ext hc fun j => by
        simp only [Category.assoc, ← associator_inv_naturality_right, limitBraiding_comp,
          halfBraiding_tensor, ← whiskerLeft_comp_assoc]
        rw [whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, limitBraiding_comp, comp_whiskerRight_assoc]
        dsimp only [Functor.comp_obj]
        rw [associator_inv_naturality_left_assoc]
        rfl
      naturality := fun {U U'} f => whiskerLeft_hom_ext hc fun j => by
        have h : (K ⋙ forget C).obj j ◁ f ≫ (halfBraiding (K.obj j) U').hom =
          (halfBraiding (K.obj j) U).hom ≫ f ▷ (K ⋙ forget C).obj j :=
          halfBraiding_naturality (K.obj j) f
        rw [Category.assoc, Category.assoc, limitBraiding_comp, whisker_exchange_assoc, h,
          ← whisker_exchange, limitBraiding_comp_assoc] }

/-- The cone over a diagram in the centre that lies over a limit cone. -/
def limitCone (K : J ⥤ DrinfeldCenter C) {c : Cone (K ⋙ forget C)} (hc : IsLimit c) : Cone K where
  pt := limitObj K hc
  π :=
    { app := fun j => homMk (c.π.app j) fun U => (limitBraiding_comp K hc U j).symm
      naturality := fun _ _ f => hom_ext (c.π.naturality f) }

variable (C J) in
/-- The forgetful functor creates the limits that tensoring preserves. -/
@[instance_reducible]
def createsLimitsForget : CreatesLimitsOfShape J (forget C) where
  CreatesLimit {K} := createsLimitOfReflectsIso fun _ hc =>
    { liftedCone := limitCone K hc
      validLift := Iso.refl _
      makesLimit :=
        { lift := fun s => homMk (hc.lift ((forget C).mapCone s))
            (comp_limitBraiding K hc s.π.app fun j => hc.fac ((forget C).mapCone s) j)
          fac := fun _ j => hom_ext (hc.fac _ j)
          uniq := fun s _ hm => hom_ext (hc.uniq ((forget C).mapCone s) _ fun j =>
            congrArg (forget C).map (hm j)) } }

end Limits

section Colimits

/-- Morphisms out of `X ⊗ U` for a colimit `X` that `- ⊗ U` preserves are determined by their
components. -/
theorem whiskerRight_hom_ext {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) {U W : C}
    [PreservesColimit F (tensorRight U)] {f g : c.pt ⊗ U ⟶ W}
    (h : ∀ j, c.ι.app j ▷ U ≫ f = c.ι.app j ▷ U ≫ g) : f = g :=
  (isColimitOfPreserves (tensorRight U) hc).hom_ext h

variable [∀ U : C, PreservesColimitsOfShape J (tensorLeft U)]
  [∀ U : C, PreservesColimitsOfShape J (tensorRight U)]

/-- The isomorphism `X ⊗ U ≅ U ⊗ X` for the colimit `X` of a diagram in the centre. -/
def colimitBraiding (K : J ⥤ DrinfeldCenter C) {c : Cocone (K ⋙ forget C)} (hc : IsColimit c)
    (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  (isColimitOfPreserves (tensorRight U) hc).coconePointsIsoOfNatIso
    (isColimitOfPreserves (tensorLeft U) hc) (diagramBraiding K U)

/-- The isomorphism for the colimit lies under the half-braidings of the diagram. -/
@[reassoc]
theorem comp_colimitBraiding (K : J ⥤ DrinfeldCenter C) {c : Cocone (K ⋙ forget C)}
    (hc : IsColimit c) (U : C) (j : J) : c.ι.app j ▷ U ≫ (colimitBraiding K hc U).hom =
      (halfBraiding (K.obj j) U).hom ≫ U ◁ c.ι.app j :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves (tensorRight U) hc)
    (isColimitOfPreserves (tensorLeft U) hc) (diagramBraiding K U) j

/-- A morphism out of the colimit commutes with the half-braidings if its components do. -/
theorem colimitBraiding_comp (K : J ⥤ DrinfeldCenter C) {c : Cocone (K ⋙ forget C)}
    (hc : IsColimit c) {Z : DrinfeldCenter C} (p : ∀ j, K.obj j ⟶ Z) {l : c.pt ⟶ (forget C).obj Z}
    (hl : ∀ j, c.ι.app j ≫ l = (forget C).map (p j)) (U : C) :
    l ▷ U ≫ (halfBraiding Z U).hom = (colimitBraiding K hc U).hom ≫ U ◁ l :=
  whiskerRight_hom_ext hc fun j => by
    rw [comp_colimitBraiding_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hl]
    exact halfBraiding_comm (p j) U

/-- The colimit of a diagram in the centre, with its half-braiding. -/
def colimitObj (K : J ⥤ DrinfeldCenter C) {c : Cocone (K ⋙ forget C)} (hc : IsColimit c) :
    DrinfeldCenter C :=
  mk c.pt
    { β := colimitBraiding K hc
      monoidal := fun U U' => whiskerRight_hom_ext hc fun j => by
        have h := comp_colimitBraiding K hc
        dsimp only [Functor.const_obj_obj, Functor.comp_obj] at h ⊢
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h U,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← whiskerLeft_comp_assoc, h U', whiskerLeft_comp_assoc,
          associator_inv_naturality_right, h, halfBraiding_tensor]
        simp only [Category.assoc]
      naturality := fun {U U'} f => whiskerRight_hom_ext hc fun j => by
        have h := comp_colimitBraiding K hc
        dsimp only [Functor.const_obj_obj, Functor.comp_obj] at h ⊢
        rw [← whisker_exchange_assoc, h, halfBraiding_naturality_assoc, ← whisker_exchange,
          reassoc_of% h] }

/-- The cocone under a diagram in the centre that lies over a colimit cocone. -/
def colimitCocone (K : J ⥤ DrinfeldCenter C) {c : Cocone (K ⋙ forget C)} (hc : IsColimit c) :
    Cocone K where
  pt := colimitObj K hc
  ι :=
    { app := fun j => homMk (c.ι.app j) fun U => comp_colimitBraiding K hc U j
      naturality := fun _ _ f => hom_ext (c.ι.naturality f) }

variable (C J) in
/-- The forgetful functor creates the colimits that tensoring preserves. -/
@[instance_reducible]
def createsColimitsForget : CreatesColimitsOfShape J (forget C) where
  CreatesColimit {K} := createsColimitOfReflectsIso fun _ hc =>
    { liftedCocone := colimitCocone K hc
      validLift := Iso.refl _
      makesColimit :=
        { desc := fun s => homMk (hc.desc ((forget C).mapCocone s))
            (colimitBraiding_comp K hc s.ι.app fun j => hc.fac ((forget C).mapCocone s) j)
          fac := fun _ j => hom_ext (hc.fac _ j)
          uniq := fun s _ hm => hom_ext (hc.uniq ((forget C).mapCocone s) _ fun j =>
            congrArg (forget C).map (hm j)) } }

end Colimits

/-- The centre of an abelian rigid category, with the addition of the category, is abelian, and
the forgetful functor is exact. -/
theorem exists_abelian_and_exact_forget (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] :
    (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = instPreadditive) ∧
      PreservesFiniteLimits (forget C) ∧ PreservesFiniteColimits (forget C) := by
  have hl : ∀ U : C, (tensorLeft U).IsLeftAdjoint ∧ (tensorLeft U).IsRightAdjoint := fun U =>
    ⟨(tensorLeftAdjunction (ᘁU) U).isLeftAdjoint, (tensorLeftAdjunction U Uᘁ).isRightAdjoint⟩
  have hr : ∀ U : C, (tensorRight U).IsLeftAdjoint ∧ (tensorRight U).IsRightAdjoint := fun U =>
    ⟨(tensorRightAdjunction U Uᘁ).isLeftAdjoint, (tensorRightAdjunction (ᘁU) U).isRightAdjoint⟩
  have := fun U => (hl U).1
  have := fun U => (hl U).2
  have := fun U => (hr U).1
  have := fun U => (hr U).2
  let cl : ∀ (J : Type) [SmallCategory J], CreatesLimitsOfShape J (forget C) :=
    fun J _ => createsLimitsForget J C
  let cc : ∀ (J : Type) [SmallCategory J], CreatesColimitsOfShape J (forget C) :=
    fun J _ => createsColimitsForget J C
  have : HasFiniteLimits (DrinfeldCenter C) := ⟨fun J _ _ =>
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget C)⟩
  have : HasFiniteColimits (DrinfeldCenter C) := ⟨fun J _ _ =>
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget C)⟩
  have hfl : PreservesFiniteLimits (forget C) := ⟨fun J _ _ => inferInstance⟩
  have hfc : PreservesFiniteColimits (forget C) := ⟨fun J _ _ => inferInstance⟩
  have : ∀ {X Y : DrinfeldCenter C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun f => by
      have := IsIso.of_isIso_fac_right
        (Abelian.PreservesCoimage.hom_coimageImageComparison (forget C) f).symm
      exact isIso_of_reflects_iso _ (forget C)
  exact ⟨⟨Abelian.ofCoimageImageComparisonIsIso, rfl⟩, hfl, hfc⟩

end SharedLemmas.Factorizable
