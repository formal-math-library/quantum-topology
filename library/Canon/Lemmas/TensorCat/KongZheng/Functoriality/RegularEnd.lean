/-
The bimodule endofunctors of the regular bimodule category given by objects of the centre.
-/
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Central objects as bimodule endofunctors of the regular bimodule

An object `z` of the Drinfeld centre of `C` makes `z ⊗ -` commute with both actions of `C` on
itself: with the left one through the half-braiding, with the right one through the
associator.  A morphism of the centre gives a bimodule transformation.

* `TensorCat.RegularEnd.swapIso`: the isomorphism `z ⊗ (c ⊗ m) ≅ c ⊗ (z ⊗ m)`.
* `TensorCat.RegularEnd.ofCenter`: the functor from the centre to the bimodule endofunctors
  of the regular bimodule category.
-/

noncomputable section

namespace TensorCat.RegularEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `z ⊗ (c ⊗ m) ≅ c ⊗ (z ⊗ m)` given by the half-braiding of `z` at `c`. -/
def swapIso (z : DrinfeldCenter C) (c m : C) :
    (forget C).obj z ⊗ (c ⊗ m) ≅ c ⊗ ((forget C).obj z ⊗ m) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (halfBraiding z c) m ≪≫ α_ _ _ _

/-- The exchange is the half-braiding between the associators. -/
theorem swapIso_hom (z : DrinfeldCenter C) (c m : C) :
    (swapIso z c m).hom =
      (α_ _ _ _).inv ≫ (halfBraiding z c).hom ▷ m ≫ (α_ _ _ _).hom :=
  rfl

/-- The swap is natural in the object that is moved across. -/
@[reassoc]
theorem swapIso_naturality_left (z : DrinfeldCenter C) {c c' : C} (f : c ⟶ c') (m : C) :
    (forget C).obj z ◁ (f ▷ m) ≫ (swapIso z c' m).hom =
      (swapIso z c m).hom ≫ f ▷ ((forget C).obj z ⊗ m) := by
  simp only [swapIso_hom, associator_inv_naturality_middle_assoc, Category.assoc]
  rw [← comp_whiskerRight_assoc, halfBraiding_naturality, comp_whiskerRight_assoc,
    associator_naturality_left]

/-- The swap is natural in the passenger. -/
@[reassoc]
theorem swapIso_naturality_right (z : DrinfeldCenter C) (c : C) {m m' : C} (f : m ⟶ m') :
    (forget C).obj z ◁ (c ◁ f) ≫ (swapIso z c m').hom =
      (swapIso z c m).hom ≫ c ◁ ((forget C).obj z ◁ f) := by
  simp only [swapIso_hom, associator_inv_naturality_right_assoc, Category.assoc]
  rw [whisker_exchange_assoc]
  simp

/-- Moving `z` across `c ⊗ c'` is moving it across `c` and then across `c'`. -/
theorem swapIso_tensor (z : DrinfeldCenter C) (c c' m : C) :
    (forget C).obj z ◁ (α_ c c' m).hom ≫ (swapIso z c (c' ⊗ m)).hom ≫
        c ◁ (swapIso z c' m).hom =
      (swapIso z (c ⊗ c') m).hom ≫ (α_ c c' ((forget C).obj z ⊗ m)).hom := by
  simp only [swapIso_hom, halfBraiding_tensor, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  monoidal

/-- The half-braiding at the unit object is made of the unit constraints. -/
theorem halfBraiding_at_unit (z : DrinfeldCenter C) :
    (halfBraiding z (𝟙_ C)).hom = (ρ_ ((forget C).obj z)).hom ≫ (λ_ ((forget C).obj z)).inv :=
  halfBraiding_unit_hom (Sigma.snd (show Center C from z))

/-- The swap across the unit object is trivial. -/
theorem swapIso_unit (z : DrinfeldCenter C) (m : C) :
    (swapIso z (𝟙_ C) m).hom ≫ (λ_ ((forget C).obj z ⊗ m)).hom =
      (forget C).obj z ◁ (λ_ m).hom := by
  rw [swapIso_hom, halfBraiding_at_unit]
  monoidal

/-- `z ⊗ -` commutes with the left regular action through the half-braiding of `z`. -/
@[instance_reducible]
def leftLinearTensorLeft (z : DrinfeldCenter C) :
    (tensorLeft ((forget C).obj z)).LeftLinear C where
  μₗ c m := (swapIso z c m).inv
  δₗ c m := (swapIso z c m).hom
  μₗ_naturality_left {c c'} f m := by
    change f ▷ _ ≫ (swapIso z c' m).inv = (swapIso z c m).inv ≫ _ ◁ (f ▷ m)
    rw [Iso.comp_inv_eq, Category.assoc, swapIso_naturality_left, Iso.inv_hom_id_assoc]
  μₗ_naturality_right c {m m'} f := by
    change c ◁ (_ ◁ f) ≫ (swapIso z c m').inv = (swapIso z c m).inv ≫ _ ◁ (c ◁ f)
    rw [Iso.comp_inv_eq, Category.assoc, swapIso_naturality_right, Iso.inv_hom_id_assoc]
  μₗ_associativity c c' m := by
    change (swapIso z (c ⊗ c') m).inv ≫ _ ◁ (α_ c c' m).hom =
      (α_ c c' _).hom ≫ c ◁ (swapIso z c' m).inv ≫ (swapIso z c (c' ⊗ m)).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← swapIso_tensor]
    simp
  μₗ_unitality m := by
    change (λ_ _).hom = (swapIso z (𝟙_ C) m).inv ≫ _ ◁ (λ_ m).hom
    rw [← swapIso_unit, Iso.inv_hom_id_assoc]
  δₗ_naturality_left f m := swapIso_naturality_left z f m
  δₗ_naturality_right c _ _ f := swapIso_naturality_right z c f
  δₗ_associativity c c' m := (swapIso_tensor z c c' m).symm
  δₗ_unitality_inv m := by
    change (λ_ _).inv = _ ◁ (λ_ m).inv ≫ (swapIso z (𝟙_ C) m).hom
    rw [← cancel_mono (λ_ _).hom, Category.assoc, swapIso_unit]
    simp
  μₗ_comp_δₗ c m := (swapIso z c m).inv_hom_id
  δₗ_comp_μₗ c m := (swapIso z c m).hom_inv_id

/-- `X ⊗ -` commutes with the right regular action through the associator. -/
@[instance_reducible]
def rightLinearTensorLeft (X : C) : (tensorLeft X).RightLinear C where
  μᵣ m d := (α_ X m d).hom
  δᵣ m d := (α_ X m d).inv
  μᵣ_naturality_left := by intros; simp
  μᵣ_naturality_right := by intros; simp
  μᵣ_associativity := by intros; simp
  μᵣ_unitality := by intros; simp
  δᵣ_naturality_left := by intros; simp
  δᵣ_naturality_right := by intros; simp
  δᵣ_associativity := by intros; simp
  δᵣ_unitality_inv := by intros; simp
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

/-- The bimodule endofunctor `z ⊗ -` of the regular bimodule category. -/
def centerMul (z : DrinfeldCenter C) : BimoduleFunctor k C C C C where
  toFunctor := tensorLeft ((forget C).obj z)
  leftLinear := leftLinearTensorLeft z
  rightLinear := rightLinearTensorLeft _
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    change _ ◁ (α_ c m d).hom ≫ (swapIso z c (m ⊗ d)).hom ≫ c ◁ (α_ _ m d).inv =
      (α_ _ (c ⊗ m) d).inv ≫ (swapIso z c m).hom ▷ d ≫ (α_ c _ d).hom
    simp only [swapIso_hom, comp_whiskerRight, Category.assoc]
    monoidal

/-- The bimodule transformation `f ▷ -` given by a morphism `f` of the centre. -/
def centerMulMap {z z' : DrinfeldCenter C} (f : z ⟶ z') : centerMul k z ⟶ centerMul k z' :=
  ⟨{ app := fun m => (forget C).map f ▷ m
     naturality := fun m m' g => whisker_exchange ((forget C).map f) g }, by
    constructor
    · intro c m
      change (swapIso z c m).hom ≫ c ◁ ((forget C).map f ▷ m) =
        (forget C).map f ▷ (c ⊗ m) ≫ (swapIso z' c m).hom
      simp only [swapIso_hom, associator_inv_naturality_left_assoc, Category.assoc]
      rw [← comp_whiskerRight_assoc _ (halfBraiding z' c).hom, halfBraiding_comm,
        comp_whiskerRight_assoc, ← associator_naturality_middle]
    · intro m d
      change (α_ _ m d).inv ≫ ((forget C).map f ▷ m) ▷ d =
        (forget C).map f ▷ (m ⊗ d) ≫ (α_ _ m d).inv
      simp⟩

/-- The functor `z ↦ z ⊗ -` from the centre to the bimodule endofunctors of the regular
bimodule category. -/
def ofCenter : DrinfeldCenter C ⥤ BimoduleFunctor k C C C C where
  obj := centerMul k
  map := centerMulMap k
  map_id z := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => by
    change (forget C).map (𝟙 z) ▷ m = 𝟙 _
    simp))
  map_comp f g := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => by
    change (forget C).map (f ≫ g) ▷ m = (forget C).map f ▷ m ≫ (forget C).map g ▷ m
    simp))

end TensorCat.RegularEnd
