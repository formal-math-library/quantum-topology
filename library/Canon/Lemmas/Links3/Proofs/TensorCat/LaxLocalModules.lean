import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Lax braided functors and local modules

A lax braided functor `S : P ⥤ Q` takes the unit object of `P` to a commutative algebra `S 𝟙`, and
every object of `P` to a local module over it.

## Main definitions

* `toLocalMod S`: the functor from `P` to the local modules over `S 𝟙`, which is lax braided.
* `tensorator S`, `unitIso S`: its tensorator, and the isomorphism between the unit objects.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal (ε μ)
open scoped Obj

universe v₁ v₂ u₁ u₂

namespace Published3.Links.LaxLocalModules

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]
  {Q : Type u₂} [Category.{v₂} Q] [MonoidalCategory Q] [BraidedCategory Q] (S : P ⥤ Q)
  [S.LaxBraided]

/-- The algebra `S 𝟙` acts on the values of a lax braided functor `S`. -/
def act (Y : P) : S.obj Y ⊗ S.obj (𝟙_ P) ⟶ S.obj Y :=
  μ S Y (𝟙_ P) ≫ S.map (ρ_ Y).hom

/-- On the left the algebra `S 𝟙` acts by the tensorator of `S`. -/
theorem braiding_act (Y : P) :
    (β_ (S.obj (𝟙_ P)) (S.obj Y)).hom ≫ act S Y = μ S (𝟙_ P) Y ≫ S.map (λ_ Y).hom := by
  rw [act, ← Functor.LaxBraided.braided_assoc, ← S.map_comp]
  simp

/-- The tensorator of `S` does not see on which factor the algebra acts. -/
theorem act_μ (Y Z : P) : act S Y ▷ S.obj Z ≫ μ S Y Z =
    (α_ (S.obj Y) (S.obj (𝟙_ P)) (S.obj Z)).hom ≫
      S.obj Y ◁ ((β_ (S.obj (𝟙_ P)) (S.obj Z)).hom ≫ act S Z) ≫ μ S Y Z := by
  rw [braiding_act, act]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.LaxMonoidal.μ_natural_right, Functor.LaxMonoidal.μ_natural_left]
  rw [← Functor.LaxMonoidal.associativity_assoc]
  simp [← S.map_comp]

/-- The tensorator of `S` is a module map. -/
theorem μ_act (Y Z : P) : μ S Y Z ▷ S.obj (𝟙_ P) ≫ act S (Y ⊗ Z) =
    (α_ (S.obj Y) (S.obj Z) (S.obj (𝟙_ P))).hom ≫ S.obj Y ◁ act S Z ≫ μ S Y Z := by
  rw [act, act, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right, ← Functor.LaxMonoidal.associativity_assoc, ← S.map_comp]
  simp

/-- The functor to the local modules over the algebra `S 𝟙` given by a lax braided functor `S`. -/
def toLocalMod : P ⥤ LocalMod (S.obj (𝟙_ P)) where
  obj Y :=
    { X := S.obj Y
      act := act S Y
      act_one := by simp [act]
      act_mul := by
        simp only [act, Functor.obj.μ_def, comp_whiskerRight, Category.assoc,
          MonoidalCategory.whiskerLeft_comp, Functor.LaxMonoidal.μ_natural_right_assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc]
        rw [← Functor.LaxMonoidal.associativity_inv_assoc, ← S.map_comp, ← S.map_comp,
          ← S.map_comp]
        congr 3
        change Y ◁ (λ_ (𝟙_ P)).hom ≫ _ = _
        monoidal
      act_local := by
        rw [act, ← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc,
          ← S.map_comp, ← S.map_comp]
        simp }
  map f := ⟨S.map f, by
    change (μ S _ _ ≫ S.map _) ≫ _ = _ ≫ μ S _ _ ≫ S.map _
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, Category.assoc, ← S.map_comp, ← S.map_comp,
      rightUnitor_naturality]⟩

/-- The tensorator of `S`, between the underlying objects of local modules. -/
def mul (Y Z : P) : ((toLocalMod S).obj Y).X ⊗ ((toLocalMod S).obj Z).X ⟶
    ((toLocalMod S).obj (Y ⊗ Z)).X :=
  μ S Y Z

theorem mul_condition (Y Z : P) : ((toLocalMod S).obj Y).act ▷ ((toLocalMod S).obj Z).X ≫
      mul S Y Z = (α_ ((toLocalMod S).obj Y).X (S.obj (𝟙_ P)) ((toLocalMod S).obj Z).X).hom ≫
      ((toLocalMod S).obj Y).X ◁ ((β_ (S.obj (𝟙_ P)) ((toLocalMod S).obj Z).X).hom ≫
        ((toLocalMod S).obj Z).act) ≫ mul S Y Z :=
  act_μ S Y Z

theorem mul_act (Y Z : P) : mul S Y Z ▷ S.obj (𝟙_ P) ≫ ((toLocalMod S).obj (Y ⊗ Z)).act =
    (α_ ((toLocalMod S).obj Y).X ((toLocalMod S).obj Z).X (S.obj (𝟙_ P))).hom ≫
      ((toLocalMod S).obj Y).X ◁ ((toLocalMod S).obj Z).act ≫ mul S Y Z :=
  μ_act S Y Z

theorem mul_natural_left {Y Y' : P} (f : Y ⟶ Y') (Z : P) :
    ((toLocalMod S).map f).1 ▷ ((toLocalMod S).obj Z).X ≫ mul S Y' Z =
      mul S Y Z ≫ ((toLocalMod S).map (f ▷ Z)).1 :=
  Functor.LaxMonoidal.μ_natural_left S f Z

theorem mul_natural_right (Y : P) {Z Z' : P} (f : Z ⟶ Z') :
    ((toLocalMod S).obj Y).X ◁ ((toLocalMod S).map f).1 ≫ mul S Y Z' =
      mul S Y Z ≫ ((toLocalMod S).map (Y ◁ f)).1 :=
  Functor.LaxMonoidal.μ_natural_right S Y f

theorem mul_assoc (X Y Z : P) : mul S X Y ▷ ((toLocalMod S).obj Z).X ≫ mul S (X ⊗ Y) Z ≫
      ((toLocalMod S).map (α_ X Y Z).hom).1 =
    (α_ ((toLocalMod S).obj X).X ((toLocalMod S).obj Y).X ((toLocalMod S).obj Z).X).hom ≫
      ((toLocalMod S).obj X).X ◁ mul S Y Z ≫ mul S X (Y ⊗ Z) :=
  Functor.LaxMonoidal.associativity S X Y Z

variable [HasCoequalizers Q] [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensorator of `S` on the tensor product over the algebra. -/
noncomputable def tensorator (Y Z : P) :
    (toLocalMod S).obj Y ⊗ (toLocalMod S).obj Z ⟶ (toLocalMod S).obj (Y ⊗ Z) :=
  ⟨LocalMod.tensorDesc (mul S Y Z) (mul_condition S Y Z), by
    rw [← cancel_epi (LocalMod.tensorπ _ _ ▷ _), LocalMod.tensorπ_act_assoc, LocalMod.tensorπ_desc,
      ← comp_whiskerRight_assoc, LocalMod.tensorπ_desc, mul_act]⟩

@[reassoc (attr := simp)]
theorem tensorπ_tensorator (Y Z : P) :
    LocalMod.tensorπ ((toLocalMod S).obj Y) ((toLocalMod S).obj Z) ≫ (tensorator S Y Z).1 =
      mul S Y Z :=
  LocalMod.tensorπ_desc _ (mul_condition S Y Z)

/-- The value of the functor at the unit object is the unit local module. -/
noncomputable def unitIso : 𝟙_ (LocalMod (S.obj (𝟙_ P))) ≅ (toLocalMod S).obj (𝟙_ P) :=
  LocalMod.isoMk (Iso.refl (S.obj (𝟙_ P))) (by
    change (μ S _ _ ≫ S.map _) ≫ 𝟙 _ = 𝟙 _ ▷ _ ≫ μ S _ _ ≫ S.map _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, ← unitors_equal]
    rfl)

theorem unitIso_left (X : P) : (unitIso S).hom.1 ▷ ((toLocalMod S).obj X).X ≫ mul S (𝟙_ P) X ≫
      ((toLocalMod S).map (λ_ X).hom).1 =
    (β_ (S.obj (𝟙_ P)) ((toLocalMod S).obj X).X).hom ≫ ((toLocalMod S).obj X).act :=
  ((congrArg (· ≫ μ S (𝟙_ P) X ≫ S.map (λ_ X).hom) (id_whiskerRight _ _)).trans
    (Category.id_comp _)).trans (braiding_act S X).symm

theorem unitIso_right (X : P) : ((toLocalMod S).obj X).X ◁ (unitIso S).hom.1 ≫ mul S X (𝟙_ P) ≫
      ((toLocalMod S).map (ρ_ X).hom).1 = ((toLocalMod S).obj X).act :=
  (congrArg (· ≫ μ S X (𝟙_ P) ≫ S.map (ρ_ X).hom) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.id_comp _)

/-- The functor to the local modules is lax monoidal. -/
noncomputable instance : (toLocalMod S).LaxMonoidal where
  ε := (unitIso S).hom
  μ := tensorator S
  μ_natural_left f Z := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ _ _), LocalMod.comp_val, LocalMod.comp_val,
      LocalMod.tensorπ_whiskerRight_assoc, tensorπ_tensorator, tensorπ_tensorator_assoc,
      mul_natural_left]
  μ_natural_right Y f := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ _ _), LocalMod.comp_val, LocalMod.comp_val,
      LocalMod.tensorπ_whiskerLeft_assoc, tensorπ_tensorator, tensorπ_tensorator_assoc,
      mul_natural_right]
  associativity X Y Z := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ _ _), ← cancel_epi (LocalMod.tensorπ _ _ ▷ _)]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerRight_assoc, LocalMod.tensorπ_associator_assoc,
      LocalMod.tensorπ_whiskerLeft_assoc, tensorπ_tensorator, tensorπ_tensorator_assoc,
      ← comp_whiskerRight_assoc, tensorπ_tensorator, mul_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_tensorator]
  left_unitality X := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ _ _)]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerRight_assoc, tensorπ_tensorator_assoc, unitIso_left]
    exact LocalMod.tensorπ_leftUnitor _
  right_unitality X := by
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ _ _)]
    simp only [LocalMod.comp_val]
    rw [LocalMod.tensorπ_whiskerLeft_assoc, tensorπ_tensorator_assoc, unitIso_right]
    exact LocalMod.tensorπ_rightUnitor _

/-- The functor to the local modules respects the braidings. -/
noncomputable instance : (toLocalMod S).LaxBraided where
  braided Y Z := by
    apply LocalMod.hom_ext
    have hβ : LocalMod.tensorπ ((toLocalMod S).obj Y) ((toLocalMod S).obj Z) ≫
        (β_ ((toLocalMod S).obj Y) ((toLocalMod S).obj Z)).hom.1 =
        (β_ ((toLocalMod S).obj Y).X ((toLocalMod S).obj Z).X).hom ≫
          LocalMod.tensorπ ((toLocalMod S).obj Z) ((toLocalMod S).obj Y) :=
      LocalMod.tensorπ_braiding _ _
    rw [← cancel_epi (LocalMod.tensorπ _ _), LocalMod.comp_val, LocalMod.comp_val, reassoc_of% hβ]
    refine (tensorπ_tensorator_assoc S Y Z _).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (tensorπ_tensorator S Z Y).symm))
    exact Functor.LaxBraided.braided Y Z

end Published3.Links.LaxLocalModules
