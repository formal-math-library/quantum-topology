import Canon.Lemmas.TensorCat.ComponentCenter

/-!
# Central direct summands of the unit object

Let `U` be a direct summand of the unit object of a monoidal category `C` whose idempotent acts
in the same way from the left and from the right on every object. Then `X ↦ X ⊗ U` is a monoidal
functor from `C` to the diagonal component of `U`; if `C` is preadditive with binary biproducts
and `U'` is a second such summand with `p + p' = 1` and `p ≫ p' = 0`, the two functors together
are a monoidal equivalence of `C` with the product of the two components.

* `TensorCat.CentralSummand.project`: the monoidal functor;
* `TensorCat.CentralSummand.isEquivalence_prod`: the splitting.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat.CentralSummand

open ComponentCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The idempotent of a summand of the unit object acts in the same way from both sides. -/
def IsCentral : Prop :=
  ∀ X : C, act R X = (λ_ X).inv ≫ (R.r ≫ R.i) ▷ X ≫ (λ_ X).hom

variable {R} (hR : IsCentral R)

include hR in
/-- The product of any object with a central summand lies in the diagonal component. -/
theorem mem_component (X : C) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (X ⊗ U) := by
  have hr : (X ⊗ U) ◁ (R.r ≫ R.i) = 𝟙 _ := by
    rw [tensor_whiskerLeft, (componentSubcategory_retract R).2]; simp
  have h1 : (ρ_ (X ⊗ U)).inv ≫ (X ⊗ U) ◁ (R.r ≫ R.i) ≫ (ρ_ (X ⊗ U)).hom = 𝟙 _ := by
    rw [hr]; simp
  rw [componentSubcategory_iff_unitor]
  exact ⟨(hR (X ⊗ U)).symm.trans h1, h1⟩

/-- The projection to the component of a central summand. -/
@[simps]
def project : C ⥤ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  obj X := ⟨X ⊗ U, mem_component hR X⟩
  map f := ObjectProperty.homMk (f ▷ U)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp f g := ObjectProperty.hom_ext _ (by simp)

/-- The unit comparison of the projection. -/
@[simps]
def εIsoC : U ≅ 𝟙_ C ⊗ U where
  hom := R.i ≫ proj R (𝟙_ C)
  inv := incl R (𝟙_ C) ≫ R.r
  hom_inv_id := by rw [Category.assoc, proj_incl_assoc, i_act_assoc, R.retract]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc R.r, ← act_unit, act_proj, incl_proj]

/-- The tensor comparison of the projection. -/
@[simps]
def μIsoC (X Y : C) : (X ⊗ U) ⊗ (Y ⊗ U) ≅ (X ⊗ Y) ⊗ U where
  hom := (incl R X ⊗ₘ incl R Y) ≫ proj R (X ⊗ Y)
  inv := incl R (X ⊗ Y) ≫ (proj R X ⊗ₘ proj R Y)
  hom_inv_id := by
    rw [Category.assoc, proj_incl_assoc, act_tensor, tensorHom_def' (incl R _) (incl R _),
      Category.assoc, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      incl_act, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom, incl_proj, incl_proj,
      MonoidalCategory.id_tensorHom_id]
  inv_hom_id := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, proj_incl, proj_incl, tensorHom_def,
      act_whiskerRight, ← hR Y, ← act_tensor, Category.assoc, act_proj, act_proj, incl_proj]

/-- The projection to the component of a central summand is monoidal. -/
instance projectMonoidal : (project hR).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (εIsoC (R := R))
      μIso := fun X Y => ObjectProperty.isoMk _ (μIsoC hR X Y)
      μIso_hom_natural_left := fun {X X'} f Y => ObjectProperty.hom_ext _ (by
        change (f ▷ U) ▷ (Y ⊗ U) ≫ (incl R _ ⊗ₘ incl R _) ≫ proj R (X' ⊗ Y) =
          ((incl R _ ⊗ₘ incl R _) ≫ proj R (X ⊗ Y)) ≫ (f ▷ Y) ▷ U
        rw [Category.assoc, ← proj_naturality, incl_tensor_left_assoc])
      μIso_hom_natural_right := fun {X X'} Y f => ObjectProperty.hom_ext _ (by
        change (Y ⊗ U) ◁ (f ▷ U) ≫ (incl R _ ⊗ₘ incl R _) ≫ proj R (Y ⊗ X') =
          ((incl R _ ⊗ₘ incl R _) ≫ proj R (Y ⊗ X)) ≫ (Y ◁ f) ▷ U
        rw [Category.assoc, ← proj_naturality, incl_tensor_right_assoc])
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change ((incl R _ ⊗ₘ incl R _) ≫ proj R (X ⊗ Y)) ▷ (Z ⊗ U) ≫
            ((incl R _ ⊗ₘ incl R _) ≫ proj R ((X ⊗ Y) ⊗ Z)) ≫ (α_ X Y Z).hom ▷ U =
          (α_ _ _ _).hom ≫ (X ⊗ U) ◁ ((incl R _ ⊗ₘ incl R _) ≫ proj R (Y ⊗ Z)) ≫
            (incl R _ ⊗ₘ incl R _) ≫ proj R (X ⊗ (Y ⊗ Z))
        simp only [Category.assoc, ← proj_naturality]
        rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, proj_incl, proj_incl,
          Category.id_comp, Category.id_comp]
        have e1 : (incl R X ⊗ₘ incl R Y) ≫ act R (X ⊗ Y) = incl R X ⊗ₘ incl R Y := by
          rw [act_tensor, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, incl_act]
        have e2 : (incl R Y ⊗ₘ incl R Z) ≫ act R (Y ⊗ Z) = incl R Y ⊗ₘ incl R Z := by
          rw [act_tensor, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, incl_act]
        rw [e1, e2, ← associator_naturality_assoc])
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change R.i ▷ (X ⊗ U) ≫ (λ_ _).hom =
          (R.i ≫ proj R (𝟙_ C)) ▷ (X ⊗ U) ≫
            ((incl R _ ⊗ₘ incl R _) ≫ proj R (𝟙_ C ⊗ X)) ≫ (λ_ X).hom ▷ U
        rw [Category.assoc, ← proj_naturality, tensorHom_def, Category.assoc,
          ← comp_whiskerRight_assoc, Category.assoc, proj_incl]
        rw [i_act, leftUnitor_naturality_assoc, incl_proj, Category.comp_id])
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change (X ⊗ U) ◁ R.i ≫ (ρ_ _).hom =
          (X ⊗ U) ◁ (R.i ≫ proj R (𝟙_ C)) ≫
            ((incl R _ ⊗ₘ incl R _) ≫ proj R (X ⊗ 𝟙_ C)) ≫ (ρ_ X).hom ▷ U
        rw [Category.assoc, ← proj_naturality, tensorHom_def', Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, proj_incl]
        rw [i_act, rightUnitor_naturality_assoc, incl_proj, Category.comp_id]) }

variable {U' : C} {R' : Retract U' (𝟙_ C)} (hR' : IsCentral R') [Preadditive C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C]
  (hsum : R.r ≫ R.i + R'.r ≫ R'.i = 𝟙 (𝟙_ C)) (h0 : R.i ≫ R'.r = 0) (h0' : R'.i ≫ R.r = 0)

omit [HasBinaryBiproducts C] in
include hsum in
/-- Complementary idempotents act with sum the identity. -/
theorem act_add_act (X : C) : act R X + act R' X = 𝟙 X := by
  simp only [act]
  rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← MonoidalPreadditive.whiskerLeft_add,
    hsum]
  simp

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] in
/-- Whiskering by the summand in terms of the inclusion and the projection. -/
theorem whiskerRight_eq {X Y : C} (f : X ⟶ Y) : f ▷ U = incl R X ≫ f ≫ proj R Y := by
  rw [proj_naturality, incl_proj_assoc]

omit [HasBinaryBiproducts C] in
include h0 in
/-- The inclusion of one summand followed by the projection to an orthogonal one is zero. -/
theorem incl_proj_eq_zero (X : C) : incl R X ≫ proj R' X = 0 := by
  simp [incl, proj, ← MonoidalCategory.whiskerLeft_comp, h0]

include hR hR' hsum h0 h0' in
/-- **A central summand and its complement split the category.** -/
theorem isEquivalence_prod : ((project hR).prod' (project hR')).IsEquivalence := by
  have hZ : ∀ X, incl R X ≫ proj R' X = 0 := incl_proj_eq_zero h0
  have hZ' : ∀ X, incl R' X ≫ proj R X = 0 := incl_proj_eq_zero h0'
  let F := (project hR).prod' (project hR')
  have : F.Faithful := ⟨fun {X Y f g} h => by
    have h1 : f ▷ U = g ▷ U := congrArg (fun q => q.1.hom) h
    have h2 : f ▷ U' = g ▷ U' := congrArg (fun q => q.2.hom) h
    rw [← Category.comp_id f, ← Category.comp_id g, ← act_add_act (R := R) (R' := R') hsum Y,
      Preadditive.comp_add, Preadditive.comp_add, ← proj_incl, ← proj_incl,
      proj_naturality_assoc, proj_naturality_assoc, proj_naturality_assoc,
      proj_naturality_assoc, h1, h2]⟩
  have : F.Full := ⟨fun {X Y} g => by
    obtain ⟨a, b⟩ := g
    let h : X ⟶ Y := proj R X ≫ a.hom ≫ incl R Y + proj R' X ≫ b.hom ≫ incl R' Y
    have ha : h ▷ U = a.hom := by
      rw [whiskerRight_eq (R := R), Preadditive.add_comp, Preadditive.comp_add]
      simp [reassoc_of% hZ X]
      exact (Category.assoc _ _ _).trans
        ((congrArg (a.hom ≫ ·) (incl_proj R Y)).trans (Category.comp_id _))
    have hb : h ▷ U' = b.hom := by
      rw [whiskerRight_eq (R := R'), Preadditive.add_comp, Preadditive.comp_add]
      simp [reassoc_of% hZ' X]
      exact (Category.assoc _ _ _).trans
        ((congrArg (b.hom ≫ ·) (incl_proj R' Y)).trans (Category.comp_id _))
    exact ⟨h, Prod.ext (ObjectProperty.hom_ext _ ha) (ObjectProperty.hom_ext _ hb)⟩⟩
  have : F.EssSurj := ⟨fun Z => by
    obtain ⟨A, B⟩ := Z
    have hA : act R A.obj = 𝟙 _ := ((componentSubcategory_iff_unitor _).1 A.property).2
    have hB : act R' B.obj = 𝟙 _ := ((componentSubcategory_iff_unitor _).1 B.property).2
    have hA' : proj R' A.obj = 0 := by
      rw [← Category.id_comp (proj R' A.obj), ← hA, ← proj_incl, Category.assoc, hZ, comp_zero]
    have hB' : proj R B.obj = 0 := by
      rw [← Category.id_comp (proj R B.obj), ← hB, ← proj_incl, Category.assoc, hZ', comp_zero]
    let eA : (A.obj ⊞ B.obj) ⊗ U ≅ A.obj :=
      { hom := incl R _ ≫ biprod.fst
        inv := biprod.inl ≫ proj R _
        hom_inv_id := by
          have h : biprod.fst ≫ biprod.inl = 𝟙 (A.obj ⊞ B.obj) - biprod.snd ≫ biprod.inr :=
            eq_sub_of_add_eq biprod.total
          have h2 : biprod.inr ≫ proj R (A.obj ⊞ B.obj) = 0 := by
            rw [proj_naturality, hB', zero_comp]
          rw [Category.assoc, reassoc_of% h, Preadditive.sub_comp, Category.id_comp,
            Category.assoc, h2, comp_zero, sub_zero, incl_proj]
        inv_hom_id := by
          rw [Category.assoc, proj_incl_assoc, ← Category.comp_id (act R _ ≫ biprod.fst),
            Category.assoc]
          rw [← proj_incl, Category.assoc, proj_naturality_assoc, ← incl_naturality_assoc]
          simp [← comp_whiskerRight_assoc, proj_incl, hA] }
    let eB : (A.obj ⊞ B.obj) ⊗ U' ≅ B.obj :=
      { hom := incl R' _ ≫ biprod.snd
        inv := biprod.inr ≫ proj R' _
        hom_inv_id := by
          have h : biprod.snd ≫ biprod.inr = 𝟙 (A.obj ⊞ B.obj) - biprod.fst ≫ biprod.inl :=
            eq_sub_of_add_eq' biprod.total
          have h2 : biprod.inl ≫ proj R' (A.obj ⊞ B.obj) = 0 := by
            rw [proj_naturality, hA', zero_comp]
          rw [Category.assoc, reassoc_of% h, Preadditive.sub_comp, Category.id_comp,
            Category.assoc, h2, comp_zero, sub_zero, incl_proj]
        inv_hom_id := by
          rw [Category.assoc, proj_incl_assoc, ← Category.comp_id (act R' _ ≫ biprod.snd),
            Category.assoc]
          rw [← proj_incl, Category.assoc, proj_naturality_assoc, ← incl_naturality_assoc]
          simp [← comp_whiskerRight_assoc, proj_incl, hB] }
    exact ⟨A.obj ⊞ B.obj, ⟨Iso.prod (ObjectProperty.isoMk _ eA) (ObjectProperty.isoMk _ eB)⟩⟩⟩
  exact { }

end TensorCat.CentralSummand
