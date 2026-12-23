/-
The components of an extension with central structure as module categories.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data

/-!
# Components of an extension with central structure

A central structure lets an object of the trivial component pass an object of any degree, so the
bimodule category of a component is the one of its left action through the reversed braiding.

* `TensorCat.GradedExtension.componentModule`: a component as a module category.
* `TensorCat.GradedExtension.CentralStructure.move`: `ι c ⊗ x ≅ x ⊗ ι c`.
* `TensorCat.GradedExtension.CentralStructure.toComponent`: the bimodule functor from the
  bimodule category of the module category to the component.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

theorem isSemisimple_component (g : G) : IsSemisimple (E.component g).carrier := by
  have := E.isFusion
  have := E.isStableUnderRetracts g
  exact SemisimpleAbelian.isSemisimple_fullSubcategory k (E.grading.component g)

/-- A component as a module category by the left action of `C`. -/
def componentModule (g : G) : SemisimpleModuleCat k C where
  carrier := (E.grading.component g).FullSubcategory
  leftAction := E.componentLeftAction g
  isFiniteAbelian := E.isFiniteAbelian_component g
  isSemisimple := E.isSemisimple_component g
  leftAction_bilinear := (E.component g).leftAction_bilinear

variable {E} [BraidedCategory C.carrier]

namespace CentralStructure

variable (κ : E.CentralStructure)

/-- An object of `C` passes an object of the extension. -/
def move (c : C.carrier) (x : E.total.carrier) : E.incl.obj c ⊗ x ≅ x ⊗ E.incl.obj c :=
  ((κ.σ x).β (E.incl.obj c) (E.incl_obj_mem c)).symm

theorem move_naturality_left {c c' : C.carrier} (f : c ⟶ c') (x : E.total.carrier) :
    E.incl.map f ▷ x ≫ (κ.move c' x).hom = (κ.move c x).hom ≫ x ◁ E.incl.map f :=
  (κ.σ x).inv_naturality (E.incl_obj_mem c) (E.incl_obj_mem c') (E.incl.map f)

theorem move_naturality_right (c : C.carrier) {x y : E.total.carrier} (f : x ⟶ y) :
    E.incl.obj c ◁ f ≫ (κ.move c y).hom = (κ.move c x).hom ≫ f ▷ E.incl.obj c := by
  change _ ≫ ((κ.σ y).β _ _).inv = ((κ.σ x).β _ _).inv ≫ _
  rw [Iso.comp_inv_eq, Category.assoc, κ.naturality, Iso.inv_hom_id_assoc]

/-- Passing a tensor product is passing the two factors. -/
theorem move_tensor (c : C.carrier) (x y : E.total.carrier) :
    (κ.move c (x ⊗ y)).hom = (α_ (E.incl.obj c) x y).inv ≫ (κ.move c x).hom ▷ y ≫
      (α_ x (E.incl.obj c) y).hom ≫ x ◁ (κ.move c y).hom ≫ (α_ x y (E.incl.obj c)).inv := by
  change ((κ.σ (x ⊗ y)).β _ _).inv = _ ≫ ((κ.σ x).β _ _).inv ▷ y ≫ _ ≫
    x ◁ ((κ.σ y).β _ _).inv ≫ _
  apply Iso.inv_ext
  rw [κ.tensor]
  simp

/-- A tensor product passes as its two factors do. -/
theorem move_tensorObj (c c' : C.carrier) (x : E.total.carrier) :
    (κ.move (c ⊗ c') x).hom ≫ x ◁ δ E.incl c c' ≫
        (α_ x (E.incl.obj c) (E.incl.obj c')).inv =
      δ E.incl c c' ▷ x ≫ (α_ _ _ x).hom ≫ E.incl.obj c ◁ (κ.move c' x).hom ≫
        (α_ (E.incl.obj c) x (E.incl.obj c')).inv ≫ (κ.move c x).hom ▷ E.incl.obj c' := by
  have h : E.grading.component 1 (E.incl.obj c ⊗ E.incl.obj c') :=
    E.incl_tensor_mem c (E.incl_obj_mem c')
  have hn := (κ.σ x).inv_naturality (E.incl_obj_mem (c ⊗ c')) h (δ E.incl c c')
  change ((κ.σ x).β _ _).inv ≫ _ = _ ≫ _ ≫ _ ◁ ((κ.σ x).β _ _).inv ≫ _ ≫
    ((κ.σ x).β _ _).inv ▷ _
  rw [← Category.assoc ((κ.σ x).β _ _).inv, ← hn, Category.assoc,
    (κ.σ x).inv_tensor _ _ (E.incl_obj_mem c) (E.incl_obj_mem c') h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The unit of `C` passes by the unit constraints. -/
theorem move_unit (x : E.total.carrier) :
    (κ.move (𝟙_ C.carrier) x).hom ≫ x ◁ η E.incl ≫ (ρ_ x).hom =
      η E.incl ▷ x ≫ (λ_ x).hom := by
  have h : E.grading.component 1 (𝟙_ E.total.carrier) := E.grading.unit_mem
  have hn := (κ.σ x).inv_naturality (E.incl_obj_mem (𝟙_ C.carrier)) h (η E.incl)
  change ((κ.σ x).β _ _).inv ≫ _ = _
  rw [← Category.assoc ((κ.σ x).β _ _).inv, ← hn, Category.assoc, (κ.σ x).inv_unit h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Objects of `C` pass each other by the braiding. -/
theorem move_incl (b a : C.carrier) :
    (κ.move b (E.incl.obj a)).hom =
      μ E.incl b a ≫ E.incl.map (β_ b a).hom ≫ δ E.incl a b := by
  change ((κ.σ (E.incl.obj a)).β _ _).inv = _
  apply Iso.inv_ext
  rw [κ.braiding]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.Monoidal.μ_δ]

/-- The braiding, undone and redone. -/
theorem braiding_cancel (b a : C.carrier) :
    E.incl.map (β_ b a).inv ≫ δ E.incl b a ≫ μ E.incl b a ≫ E.incl.map (β_ b a).hom ≫
      δ E.incl a b = δ E.incl a b := by
  rw [Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Passing two objects one after the other is passing their product, exchanged. -/
theorem move_assoc (c c' : C.carrier) (x : E.total.carrier) :
    (κ.move (c ⊗ c') x).hom ≫ x ◁ δ E.incl c c' ≫ (α_ x _ _).inv =
      (E.incl.map (β_ c' c).inv ▷ x ≫ δ E.incl c' c ▷ x ≫ (α_ _ _ x).hom) ≫
        (κ.move c' (E.incl.obj c ⊗ x)).hom ≫ (κ.move c x).hom ▷ E.incl.obj c' := by
  rw [κ.move_tensorObj, κ.move_tensor, κ.move_incl]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
  rw [braiding_cancel]

variable (g : G)

/-- The identity functor, to the component. -/
def toComponentFunctor : (E.componentModule g).revBimod.carrier ⥤ (E.component g).carrier :=
  𝟭 (E.grading.component g).FullSubcategory

/-- The identity functor, from the component. -/
def fromComponentFunctor : (E.component g).carrier ⥤ (E.componentModule g).revBimod.carrier :=
  𝟭 (E.grading.component g).FullSubcategory

/-- The right lineator `ι c ⊗ x ≅ x ⊗ ι c` of the identity. -/
@[reducible]
def toComponentRightLinear :
    (toComponentFunctor (E := E) g).RightLinear C.carrier :=
  rightLinearOfLineator (toComponentFunctor g)
    (fun x c => (E.grading.component g).isoMk (κ.move c x.obj))
    (fun x _ _ f => ObjectProperty.hom_ext _ (κ.move_naturality_left f x.obj))
    (fun {_ _} f c => ObjectProperty.hom_ext _ (κ.move_naturality_right c f.hom))
    (fun x c c' => ObjectProperty.hom_ext _ (κ.move_assoc c c' x.obj))
    (fun x => ObjectProperty.hom_ext _ (κ.move_unit x.obj))

/-- The inverse right lineator. -/
@[reducible]
def fromComponentRightLinear :
    (fromComponentFunctor (E := E) g).RightLinear C.carrier :=
  rightLinearOfLineator (fromComponentFunctor g)
    (fun x c => (E.grading.component g).isoMk (κ.move c x.obj).symm)
    (fun x _ _ f => ObjectProperty.hom_ext _ (by
      change x.obj ◁ E.incl.map f ≫ (κ.move _ x.obj).inv =
        (κ.move _ x.obj).inv ≫ E.incl.map f ▷ x.obj
      rw [Iso.comp_inv_eq, Category.assoc, κ.move_naturality_left, Iso.inv_hom_id_assoc]))
    (fun {x y} f c => ObjectProperty.hom_ext _ (by
      change f.hom ▷ E.incl.obj c ≫ (κ.move c y.obj).inv =
        (κ.move c x.obj).inv ≫ E.incl.obj c ◁ f.hom
      rw [Iso.comp_inv_eq, Category.assoc, κ.move_naturality_right, Iso.inv_hom_id_assoc]))
    (fun x c c' => ObjectProperty.hom_ext _ (by
      change (κ.move (c ⊗ c') x.obj).inv ≫ E.incl.map (β_ c' c).inv ▷ x.obj ≫
          δ E.incl c' c ▷ x.obj ≫ (α_ _ _ x.obj).hom =
        (x.obj ◁ δ E.incl c c' ≫ (α_ x.obj _ _).inv) ≫ (κ.move c' (x.obj ⊗ E.incl.obj c)).inv ≫
          E.incl.obj c' ◁ (κ.move c x.obj).inv
      have hn := κ.move_naturality_right c' (κ.move c x.obj).inv
      have hn' : (κ.move c' (x.obj ⊗ E.incl.obj c)).inv ≫ E.incl.obj c' ◁ (κ.move c x.obj).inv =
          (κ.move c x.obj).inv ▷ E.incl.obj c' ≫ (κ.move c' (E.incl.obj c ⊗ x.obj)).inv := by
        rw [Iso.inv_comp_eq, ← cancel_mono (κ.move c' (E.incl.obj c ⊗ x.obj)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hn
      rw [hn', Iso.inv_comp_eq, ← cancel_mono ((κ.move c' (E.incl.obj c ⊗ x.obj)).hom ≫
        (κ.move c x.obj).hom ▷ E.incl.obj c')]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id,
        κ.move_assoc]
      simp only [Category.assoc]))
    (fun x => ObjectProperty.hom_ext _ (by
      change (κ.move (𝟙_ C.carrier) x.obj).inv ≫ η E.incl ▷ x.obj ≫ (λ_ x.obj).hom =
        x.obj ◁ η E.incl ≫ (ρ_ x.obj).hom
      rw [Iso.inv_comp_eq, κ.move_unit]))

/-- The identity functor from the bimodule category of the module category to the component, as
a bimodule functor. -/
def toComponent : (E.componentModule g).revBimod ⟶ E.component g where
  toFunctor := toComponentFunctor g
  leftLinear := leftLinearOfLineator (toComponentFunctor g)
    (fun c x => Iso.refl (c ⊙ₗ x))
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' x => ObjectProperty.hom_ext _ (by
      change 𝟙 (E.incl.obj (c ⊗ c') ⊗ x.obj) ≫ δ E.incl c c' ▷ x.obj ≫ (α_ _ _ x.obj).hom =
        (δ E.incl c c' ▷ x.obj ≫ (α_ _ _ x.obj).hom) ≫ 𝟙 _ ≫ E.incl.obj c ◁ 𝟙 _
      simp))
    (fun _ => Category.id_comp _)
  rightLinear := κ.toComponentRightLinear g
  isRightExactLinear := isRightExactLinear_id
  middle c x d := ObjectProperty.hom_ext _ (by
    change (((α_ (E.incl.obj d) (E.incl.obj c) x.obj).inv ≫ μ E.incl d c ▷ x.obj) ≫
        E.incl.map (β_ d c).hom ▷ x.obj ≫ (δ E.incl c d ▷ x.obj ≫ (α_ _ _ x.obj).hom)) ≫
          𝟙 _ ≫ E.incl.obj c ◁ (κ.move d x.obj).hom =
      (κ.move d (E.incl.obj c ⊗ x.obj)).hom ≫ 𝟙 _ ▷ E.incl.obj d ≫ (α_ _ x.obj _).hom
    rw [κ.move_tensor, κ.move_incl]
    simp)

end CentralStructure

end GradedExtension

end TensorCat

end
