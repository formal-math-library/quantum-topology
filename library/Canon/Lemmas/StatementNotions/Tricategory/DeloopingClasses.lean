/-
The monoidal homotopy category of a dicategory object, as classes of morphisms of its delooping.
-/
import Canon.Lemmas.StatementNotions.Tricategory.HomotopyTwoCategory
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Delooping
import Canon.Lemmas.StatementNotions.Dicategory.Squares
import Canon.StatementNotions.Dicategory.SymmetricMonoidal
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The homotopy category of a dicategory object through its delooping

The objects of a dicategory object in symmetric monoidal categories and the classes of its
1-morphisms form a monoidal category, its homotopy category. They are also the 1-morphisms and the
classes of 2-morphisms of its delooping.

## Main definitions

* `StatementNotions.DeloopingClasses C`: the monoidal category of the delooping.
* `StatementNotions.HoCat.toDelooping C`: the functor from the homotopy category.

## Main results

* `StatementNotions.HoCat.nonempty_monoidal_toDelooping`: this functor is monoidal.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions

open HomBicategory HomotopyOneCategory HomotopyTwoCategory

/-- The classes of 1-morphisms in the homotopy category are those in the homotopy 2-category. -/
def HoCat.classes {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    HoCat C ⥤ HomotopyOneCategory (HomotopyTwoCategory C) where
  obj a := ⟨⟨a.cell⟩⟩
  map {a b} := Quot.lift
    (fun D => homMk (⟨D⟩ : (⟨a.cell⟩ : HomotopyTwoCategory C) ⟶ ⟨b.cell⟩))
    fun _ _ e => homMk_eq_iff.2 (HoCat.oneClass_eq_iff.1 (Quot.sound e))
  map_id _ := rfl
  map_comp := Quot.ind fun _ => Quot.ind fun _ => rfl

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-- The monoidal category of classes of objects and 1-morphisms of the delooping. -/
abbrev DeloopingClasses (C : Dicategory smc.{u, v}) : Type u :=
  (⟨⟨⟩⟩ : TricategoryClasses (delooping C)) ⟶ ⟨⟨⟩⟩

/-- It is the homotopy category, with its tensor products. -/
def HoCat.toDelooping (C : Dicategory smc.{u, v}) : HoCat C ⥤ DeloopingClasses C :=
  HoCat.classes C

theorem HoCat.nonempty_monoidal_toDelooping (C : Dicategory smc.{u, v}) :
    Nonempty (HoCat.toDelooping C).Monoidal :=
  ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => (Iso.refl ((HoCat.classes C).obj (X ⊗ Y)) : _)
      μIso_hom_natural_left := fun {X Y} => Quot.ind fun D Z =>
        (Category.comp_id (obj := HomotopyOneCategory (HomotopyTwoCategory C)) _).trans
          (Category.id_comp (obj := HomotopyOneCategory (HomotopyTwoCategory C)) _).symm
      μIso_hom_natural_right := fun {X Y} Z => Quot.ind fun D =>
        (Category.comp_id (obj := HomotopyOneCategory (HomotopyTwoCategory C)) _).trans
          (Category.id_comp (obj := HomotopyOneCategory (HomotopyTwoCategory C)) _).symm
      associativity := fun X Y Z => by
        let F := (HoCat.toDelooping C).obj
        change 𝟙 (F X ⊗ F Y) ▷ F Z ≫ 𝟙 ((F X ⊗ F Y) ⊗ F Z) ≫ (α_ (F X) (F Y) (F Z)).hom =
          (α_ (F X) (F Y) (F Z)).hom ≫ F X ◁ 𝟙 (F Y ⊗ F Z) ≫ 𝟙 (F X ⊗ F Y ⊗ F Z)
        simp
      left_unitality := fun X => by
        let F := (HoCat.toDelooping C).obj
        change (λ_ (F X)).hom = 𝟙 (𝟙_ (DeloopingClasses C)) ▷ F X ≫
          𝟙 (𝟙_ (DeloopingClasses C) ⊗ F X) ≫ (λ_ (F X)).hom
        simp
      right_unitality := fun X => by
        let F := (HoCat.toDelooping C).obj
        change (ρ_ (F X)).hom = F X ◁ 𝟙 (𝟙_ (DeloopingClasses C)) ≫
          𝟙 (F X ⊗ 𝟙_ (DeloopingClasses C)) ≫ (ρ_ (F X)).hom
        simp }⟩

end StatementNotions
