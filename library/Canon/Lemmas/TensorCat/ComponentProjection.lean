/-
The projection of a braided category onto the component of a direct summand of its unit object.
-/
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# A braided category is the direct sum of its components

Let `U` be a direct summand of the unit object of a braided monoidal category `C`.  The objects `X`
with `U ⊗ X ≅ X` by the inclusion of `U` form the component of `U`, a braided monoidal category with
unit object `U`, and `X ↦ U ⊗ X` is a functor from `C` onto it.

* `TensorCat.ComponentProjection.functor R`, `TensorCat.ComponentProjection.braided R`: the
  projection onto the component and its structure of a braided monoidal functor.
* `TensorCat.ComponentProjection.twist R θ`: the restriction of a twist to the component, which the
  projection preserves (`TensorCat.ComponentProjection.preservesTwist_functor`).
* `TensorCat.ComponentProjection.family S`: the projections onto the components of several summands,
  as a functor to the product of the components.  It is an equivalence of categories when the unit
  object is the direct sum of these summands: see `faithful_family`, `full_family` and
  `essSurj_family`.
-/

universe v u

namespace TensorCat.ComponentProjection

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The inclusion `U ⊗ X ⟶ X`. -/
def incl (X : C) : U ⊗ X ⟶ X :=
  R.i ▷ X ≫ (λ_ X).hom

/-- The projection `X ⟶ U ⊗ X`. -/
def proj (X : C) : X ⟶ U ⊗ X :=
  (λ_ X).inv ≫ R.r ▷ X

/-- The idempotent of `U`, acting on `X` from the left. -/
def idem (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ (R.r ≫ R.i) ▷ X ≫ (λ_ X).hom

/-- The projection is a retraction of the inclusion. -/
@[reassoc (attr := simp)]
theorem incl_proj (X : C) : incl R X ≫ proj R X = 𝟙 (U ⊗ X) :=
  componentSubcategory_leftUnitor_hom_inv R X

/-- The other composite is the idempotent of `U`. -/
@[reassoc]
theorem proj_incl (X : C) : proj R X ≫ incl R X = idem R X := by
  simp [proj, incl, idem]

/-- The inclusion absorbs the idempotent of `U`. -/
@[reassoc (attr := simp)]
theorem incl_idem (X : C) : incl R X ≫ idem R X = incl R X := by
  rw [← proj_incl, incl_proj_assoc]

/-- The projection absorbs the idempotent of `U`. -/
@[reassoc (attr := simp)]
theorem idem_proj (X : C) : idem R X ≫ proj R X = proj R X := by
  rw [← proj_incl, Category.assoc, incl_proj, Category.comp_id]

/-- The idempotent of `U` commutes with every morphism. -/
@[reassoc]
theorem idem_naturality {X Y : C} (f : X ⟶ Y) : f ≫ idem R Y = idem R X ≫ f :=
  (leftUnitor_conj_naturality (R.r ≫ R.i) f).symm

/-- The inclusion is natural. -/
@[reassoc]
theorem incl_naturality {X Y : C} (f : X ⟶ Y) : U ◁ f ≫ incl R Y = incl R X ≫ f := by
  simp [incl, whisker_exchange_assoc]

/-- The idempotent of `U` acts on a tensor product through the first tensor factor. -/
theorem idem_tensor_right (X Y : C) : idem R (X ⊗ Y) = idem R X ▷ Y := by
  simp only [idem, comp_whiskerRight]
  monoidal

/-- The idempotent of `U` is the identity on `U ⊗ X`. -/
theorem idem_tensor_self (X : C) : idem R (U ⊗ X) = 𝟙 (U ⊗ X) := by
  rw [← Category.id_comp (idem R (U ⊗ X)), ← incl_proj R X, Category.assoc, idem_naturality,
    idem_proj]

variable [BraidedCategory C]

/-- In a braided category the idempotent of `U` acts on a tensor product through the second tensor
factor as well. -/
theorem idem_tensor_left (X Y : C) : idem R (X ⊗ Y) = X ◁ idem R Y := by
  rw [← cancel_mono (β_ X Y).hom, ← idem_naturality, idem_tensor_right,
    BraidedCategory.braiding_naturality_right]

/-- In a braided category the idempotent acts from the right as it does from the left. -/
theorem idem_eq_right (X : C) :
    idem R X = (ρ_ X).inv ≫ X ◁ (R.r ≫ R.i) ≫ (ρ_ X).hom := by
  rw [Iso.eq_inv_comp, ← braiding_leftUnitor, Category.assoc, idem, Iso.hom_inv_id_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

/-- The objects `U ⊗ X` lie in the component of `U`. -/
theorem mem_component (X : C) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (U ⊗ X) := by
  rw [componentSubcategory_iff_unitor]
  exact ⟨idem_tensor_self R X, (idem_eq_right R (U ⊗ X)).symm.trans (idem_tensor_self R X)⟩

/-- The component of a direct summand of the unit object of a braided category is braided. -/
@[implicit_reducible]
def braidedCategory :
    BraidedCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  braiding X Y := ObjectProperty.isoMk _ (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

/-- The projection `X ↦ U ⊗ X` onto the component of `U`. -/
def functor : C ⥤ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  obj X := ⟨U ⊗ X, mem_component R X⟩
  map f := ObjectProperty.homMk (U ◁ f)
  map_id X := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id U X)
  map_comp f g := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_comp U f g)

/-- The projection of a tensor product is the tensor product of the projections. -/
def tensorIso (X Y : C) : (U ⊗ X) ⊗ (U ⊗ Y) ≅ U ⊗ (X ⊗ Y) where
  hom := (incl R X ⊗ₘ incl R Y) ≫ proj R (X ⊗ Y)
  inv := incl R (X ⊗ Y) ≫ (proj R X ⊗ₘ proj R Y)
  hom_inv_id := by
    rw [Category.assoc, proj_incl_assoc, idem_tensor_right, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  inv_hom_id := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, proj_incl, proj_incl, tensorHom_def,
      ← idem_tensor_right, ← idem_tensor_left]
    simp

/-- The isomorphism `(U ⊗ X) ⊗ (U ⊗ Y) ≅ U ⊗ (X ⊗ Y)` commutes with the inclusions into `X ⊗ Y`. -/
theorem tensorIso_hom_incl (X Y : C) :
    (tensorIso R X Y).hom ≫ incl R (X ⊗ Y) = incl R X ⊗ₘ incl R Y := by
  rw [tensorIso, Category.assoc, proj_incl, idem_tensor_right, ← tensorHom_id,
    tensorHom_comp_tensorHom]
  simp

instance mono_incl (X : C) : Mono (incl R X) :=
  (SplitMono.mk (proj R X) (incl_proj R X)).mono

omit [BraidedCategory C] in
/-- The inclusion of `U ⊗ 𝟙_ C` is that of `U`. -/
theorem unit_incl : (ρ_ U).inv ≫ incl R (𝟙_ C) = R.i := by
  rw [incl, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The projection onto a component is monoidal. -/
def coreMonoidal : (functor R).CoreMonoidal where
  εIso := ObjectProperty.isoMk _ (ρ_ U).symm
  μIso X Y := ObjectProperty.isoMk _ (tensorIso R X Y)
  μIso_hom_natural_left {X Y} f X' := ObjectProperty.hom_ext _ (by
    change (U ◁ f) ▷ (U ⊗ X') ≫ (tensorIso R Y X').hom = (tensorIso R X X').hom ≫ U ◁ f ▷ X'
    rw [← cancel_mono (incl R (Y ⊗ X')), Category.assoc, Category.assoc, tensorIso_hom_incl,
      incl_naturality, ← Category.assoc (tensorIso R X X').hom, tensorIso_hom_incl, ← tensorHom_id,
      ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, incl_naturality,
      Category.id_comp, Category.comp_id])
  μIso_hom_natural_right {X Y} X' f := ObjectProperty.hom_ext _ (by
    change (U ⊗ X') ◁ (U ◁ f) ≫ (tensorIso R X' Y).hom = (tensorIso R X' X).hom ≫ U ◁ X' ◁ f
    rw [← cancel_mono (incl R (X' ⊗ Y)), Category.assoc, Category.assoc, tensorIso_hom_incl,
      incl_naturality, ← Category.assoc (tensorIso R X' X).hom, tensorIso_hom_incl,
      ← id_tensorHom X' f, ← id_tensorHom (U ⊗ X'), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, incl_naturality, Category.id_comp, Category.comp_id])
  associativity X Y Z := ObjectProperty.hom_ext _ (by
    change (tensorIso R X Y).hom ▷ (U ⊗ Z) ≫ (tensorIso R (X ⊗ Y) Z).hom ≫ U ◁ (α_ X Y Z).hom =
      (α_ (U ⊗ X) (U ⊗ Y) (U ⊗ Z)).hom ≫ (U ⊗ X) ◁ (tensorIso R Y Z).hom ≫
        (tensorIso R X (Y ⊗ Z)).hom
    rw [← cancel_mono (incl R (X ⊗ Y ⊗ Z))]
    simp only [Category.assoc]
    rw [incl_naturality, ← Category.assoc (tensorIso R (X ⊗ Y) Z).hom, tensorIso_hom_incl,
      tensorIso_hom_incl, ← tensorHom_id, ← id_tensorHom (U ⊗ X), tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, tensorIso_hom_incl, tensorIso_hom_incl, Category.id_comp,
      Category.id_comp, associator_naturality])
  left_unitality X := ObjectProperty.hom_ext _ (by
    change R.i ▷ (U ⊗ X) ≫ (λ_ (U ⊗ X)).hom =
      (ρ_ U).inv ▷ (U ⊗ X) ≫ (tensorIso R (𝟙_ C) X).hom ≫ U ◁ (λ_ X).hom
    rw [← cancel_mono (incl R X)]
    simp only [Category.assoc]
    rw [incl_naturality, ← Category.assoc (tensorIso R (𝟙_ C) X).hom, tensorIso_hom_incl,
      ← tensorHom_id (ρ_ U).inv, tensorHom_comp_tensorHom_assoc, unit_incl, Category.id_comp,
      tensorHom_def, Category.assoc, leftUnitor_naturality])
  right_unitality X := ObjectProperty.hom_ext _ (by
    change (U ⊗ X) ◁ R.i ≫ (ρ_ (U ⊗ X)).hom =
      (U ⊗ X) ◁ (ρ_ U).inv ≫ (tensorIso R X (𝟙_ C)).hom ≫ U ◁ (ρ_ X).hom
    rw [← cancel_mono (incl R X)]
    simp only [Category.assoc]
    rw [incl_naturality, ← Category.assoc (tensorIso R X (𝟙_ C)).hom, tensorIso_hom_incl,
      ← id_tensorHom (U ⊗ X) (ρ_ U).inv, tensorHom_comp_tensorHom_assoc, unit_incl,
      Category.id_comp, tensorHom_def', Category.assoc, rightUnitor_naturality])

attribute [local instance] braidedCategory

/-- The projection onto a component is braided. -/
@[implicit_reducible]
def braided : (functor R).Braided where
  toMonoidal := (coreMonoidal R).toMonoidal
  braided X Y := by
    apply ObjectProperty.hom_ext
    change (tensorIso R X Y).hom ≫ U ◁ (β_ X Y).hom =
      (β_ (U ⊗ X) (U ⊗ Y)).hom ≫ (tensorIso R Y X).hom
    rw [← cancel_mono (incl R (Y ⊗ X)), Category.assoc, Category.assoc, tensorIso_hom_incl,
      incl_naturality, ← Category.assoc (tensorIso R X Y).hom, tensorIso_hom_incl,
      BraidedCategory.braiding_naturality]

/-- A component has the right duals of the ambient category. -/
@[implicit_reducible]
def rightRigid [RightRigidCategory C] :
    RightRigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩
      exact := componentExactPairing R X
        ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩ }

/-- The restriction of an automorphism of the identity functor to a component. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (θ.app X.obj))
    fun f => ObjectProperty.hom_ext _ (θ.hom.naturality f.hom)

/-- The projection onto a component preserves every automorphism of the identity functor. -/
theorem preservesTwist_functor (θ : 𝟭 C ≅ 𝟭 C) :
    letI := braided R
    PreservesTwist (functor R) θ (twist R θ) := fun X => ObjectProperty.hom_ext _ (by
  change U ◁ θ.hom.app X = θ.hom.app (U ⊗ X)
  rw [← cancel_mono (incl R X), incl_naturality]
  exact θ.hom.naturality (incl R X))

section Splitting

variable {J : Type} [Fintype J] [Preadditive C] [MonoidalPreadditive C] {V : J → C}
  (S : ∀ j, Retract (V j) (𝟙_ C))

omit [BraidedCategory C] [Fintype J] in
/-- Orthogonal summands of the unit object give orthogonal summands of every object. -/
theorem incl_proj_of_ne (h₀ : ∀ i j, i ≠ j → (S i).i ≫ (S j).r = 0) {i j : J} (h : i ≠ j) (X : C) :
    incl (S i) X ≫ proj (S j) X = 0 := by
  rw [incl, proj, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h₀ i j h,
    MonoidalPreadditive.zero_whiskerRight]

omit [BraidedCategory C] in
/-- When the unit object is the direct sum of the `V j`, every object `X` is the direct sum of the
objects `V j ⊗ X`. -/
theorem sum_proj_incl (h₁ : ∑ j, (S j).r ≫ (S j).i = 𝟙 (𝟙_ C)) (X : C) :
    ∑ j, proj (S j) X ≫ incl (S j) X = 𝟙 X := by
  simp only [proj_incl, idem]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, h₁]
  simp

/-- The projections onto the components of the direct summands of the unit object. -/
abbrev family :
    C ⥤ ∀ j, (componentSubcategory ((S j).r ≫ (S j).i) ((S j).r ≫ (S j).i)).FullSubcategory :=
  Functor.pi' fun j => functor (S j)

variable (h₀ : ∀ i j, i ≠ j → (S i).i ≫ (S j).r = 0) (h₁ : ∑ j, (S j).r ≫ (S j).i = 𝟙 (𝟙_ C))

include h₁ in
/-- A morphism is determined by its projections when the unit object is the sum of the summands. -/
theorem faithful_family : (family S).Faithful where
  map_injective {X Y} f g hfg := by
    have hj (j : J) : V j ◁ f = V j ◁ g :=
      congrArg (fun t : (functor (S j)).obj X ⟶ (functor (S j)).obj Y => t.hom) (congrFun hfg j)
    rw [← Category.id_comp f, ← Category.id_comp g, ← sum_proj_incl S h₁ X]
    simp only [Preadditive.sum_comp, Category.assoc, ← incl_naturality, hj]

omit [BraidedCategory C] in
include h₀ in
/-- Morphisms between the summands of `X` and of `Y` are the projections of their sum. -/
theorem whiskerLeft_sum {X Y : C} (g : ∀ j, V j ⊗ X ⟶ V j ⊗ Y) (i : J) :
    V i ◁ (∑ j, proj (S j) X ≫ g j ≫ incl (S j) Y) = g i := by
  have hm : Mono (incl (S i) Y) := (SplitMono.mk (proj (S i) Y) (incl_proj (S i) Y)).mono
  rw [← cancel_mono (incl (S i) Y), incl_naturality, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [incl_proj_assoc]
  · intro j _ hj
    rw [← Category.assoc, incl_proj_of_ne S h₀ (Ne.symm hj), zero_comp]
  · exact fun h => absurd (Finset.mem_univ i) h

include h₀ in
/-- Every family of morphisms between projections is the family of projections of a morphism when
the summands of the unit object are orthogonal. -/
theorem full_family : (family S).Full where
  map_surjective {X Y} g := ⟨∑ j, proj (S j) X ≫ (g j).hom ≫ incl (S j) Y, funext fun i =>
    ObjectProperty.hom_ext _ (whiskerLeft_sum S h₀ (fun j => (g j).hom) i)⟩

omit [BraidedCategory C] in
include h₀ in
/-- A direct sum of objects of the components projects to its members. -/
theorem nonempty_iso_biproduct [HasFiniteBiproducts C] (Z : J → C)
    (hZ : ∀ j, idem (S j) (Z j) = 𝟙 (Z j)) (i : J) : Nonempty (V i ⊗ (⨁ Z) ≅ Z i) := by
  classical
  refine ⟨⟨incl (S i) _ ≫ biproduct.π Z i, biproduct.ι Z i ≫ proj (S i) _, ?_, ?_⟩⟩
  · have h : ∀ j ≠ i, incl (S i) (⨁ Z) ≫ biproduct.π Z j = 0 := fun j hj => by
      rw [← Category.comp_id (biproduct.π Z j), ← hZ j, ← proj_incl, ← incl_naturality_assoc,
        ← Category.assoc (incl (S i) (Z j)), incl_proj_of_ne S h₀ (Ne.symm hj), zero_comp,
        comp_zero]
    calc _ = ∑ j, incl (S i) (⨁ Z) ≫ (biproduct.π Z j ≫ biproduct.ι Z j) ≫ proj (S i) _ := by
          rw [Finset.sum_eq_single i]
          · simp only [Category.assoc]
          · intro j _ hj
            rw [Category.assoc, ← Category.assoc (incl (S i) (⨁ Z)), h j hj, zero_comp]
          · exact fun h => absurd (Finset.mem_univ i) h
      _ = _ := by
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
            incl_proj]
  · rw [Category.assoc, proj_incl_assoc, idem_naturality_assoc, hZ, Category.id_comp,
      biproduct.ι_π_self]

include h₀ in
/-- Every family of objects of the components is, up to isomorphism, the family of projections of an
object: of the direct sum of its members. -/
theorem essSurj_family [HasFiniteBiproducts C] : (family S).EssSurj where
  mem_essImage Z := ⟨⨁ fun j => (Z j).obj, ⟨Pi.isoMk fun i => ObjectProperty.isoMk _
    (nonempty_iso_biproduct S h₀ (fun j => (Z j).obj)
      (fun j => ((componentSubcategory_iff_unitor _).1 (Z j).property).1) i).some⟩⟩

end Splitting

end TensorCat.ComponentProjection
