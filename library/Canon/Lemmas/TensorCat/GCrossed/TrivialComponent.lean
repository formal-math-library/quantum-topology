/-
The component of degree one of a braided G-crossed category is a braided category.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.GroupAction

/-!
# The trivial component of a braided `G`-crossed category is braided

Let `S` be a braided `G`-crossed structure on a linear monoidal category `C`, with action
`T` and crossed braiding `c`.  For `X` of degree `1` the crossed braiding
`c_{X,Y} : X ⊗ Y ≅ T_1(Y) ⊗ X`, followed by the unit isomorphism `T_1 ≅ 𝟭` of the action, is an
isomorphism `X ⊗ Y ≅ Y ⊗ X` (`TensorCat.BraidedGCrossed.trivialBraiding`).  It is natural in
both arguments and satisfies the two hexagon identities, so the component of degree `1` is a
braided category (`TensorCat.BraidedGCrossed.nonempty_braidedCategory_component_one`).
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The braiding of an object `X` of degree `1` of a braided `G`-crossed category with any
object: the crossed braiding followed by the unit isomorphism of the action. -/
noncomputable def trivialBraiding (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  S.braiding 1 X hX Y ≪≫ whiskerRightIso (S.action.unitIso.app Y) X

/-- The braiding of an object of degree `1`, written out. -/
theorem trivialBraiding_hom (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y : C) :
    (S.trivialBraiding X hX Y).hom =
      (S.braiding 1 X hX Y).hom ≫ S.action.unitIso.hom.app Y ▷ X := rfl

/-- The crossed braidings at two equal degrees agree, up to the identification of the functors
of the two degrees. -/
theorem braiding_comp_eqToHom (S : BraidedGCrossed k G C) {g g' : G} (h : g = g') (X : C)
    (hX : S.grading.component g X) (hX' : S.grading.component g' X) (Y : C) :
    (S.braiding g X hX Y).hom ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj Y) h) ▷ X =
      (S.braiding g' X hX' Y).hom := by
  subst h
  simp

/-- The braiding of the objects of degree `1` is natural in its first argument. -/
theorem trivialBraiding_naturality_left (S : BraidedGCrossed k G C) {X X' : C}
    (hX : S.grading.component 1 X) (hX' : S.grading.component 1 X') (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (S.trivialBraiding X' hX' Y).hom = (S.trivialBraiding X hX Y).hom ≫ Y ◁ f := by
  rw [trivialBraiding_hom, trivialBraiding_hom,
    reassoc_of% S.braiding_naturality_left 1 hX hX' f Y, Category.assoc, whisker_exchange]
  rfl

/-- The braiding of an object of degree `1` is natural in its second argument. -/
theorem trivialBraiding_naturality_right (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (S.trivialBraiding X hX Y').hom = (S.trivialBraiding X hX Y).hom ≫ f ▷ X := by
  have h := S.action.unitIso.hom.naturality f
  rw [Functor.id_map] at h
  rw [trivialBraiding_hom, trivialBraiding_hom,
    reassoc_of% S.braiding_naturality_right 1 X hX f, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, h]

/-- The unit isomorphism of the action at a tensor product. -/
theorem unitIso_hom_app_tensorObj (S : BraidedGCrossed k G C) (Y Z : C) :
    S.action.unitIso.hom.app (Y ⊗ Z) =
      δ (S.action.F 1) Y Z ≫ (S.action.unitIso.hom.app Y ⊗ₘ S.action.unitIso.hom.app Z) := by
  have h := NatTrans.IsMonoidal.tensor (τ := S.action.unitIso.hom) Y Z
  rw [← cancel_epi (μ (S.action.F 1) Y Z), h, Functor.Monoidal.μ_δ_assoc]
  simp

/-- The first hexagon identity for the braiding of an object of degree `1`. -/
theorem trivialBraiding_hexagon_forward (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (S.trivialBraiding X hX (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (S.trivialBraiding X hX Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (S.trivialBraiding X hX Z).hom := by
  have hf := S.hexagon_forward 1 X hX Y Z
  have e1 : (S.action.unitIso.hom.app Y ⊗ₘ S.action.unitIso.hom.app Z) ▷ X ≫ (α_ Y Z X).hom =
      (α_ ((S.action.F 1).obj Y) ((S.action.F 1).obj Z) X).hom ≫
        S.action.unitIso.hom.app Y ▷ ((S.action.F 1).obj Z ⊗ X) ≫
          Y ◁ S.action.unitIso.hom.app Z ▷ X := by
    simp [MonoidalCategory.tensorHom_def]
  rw [trivialBraiding_hom, trivialBraiding_hom, trivialBraiding_hom, unitIso_hom_app_tensorObj]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [e1, reassoc_of% hf, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  rfl

/-- The second hexagon identity for the braiding of objects of degree `1`. -/
theorem trivialBraiding_hexagon_reverse (S : BraidedGCrossed k G C) (X Y : C)
    (hX : S.grading.component 1 X) (hY : S.grading.component 1 Y)
    (hXY : S.grading.component 1 (X ⊗ Y)) (Z : C) :
    (α_ X Y Z).inv ≫ (S.trivialBraiding (X ⊗ Y) hXY Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (S.trivialBraiding Y hY Z).hom ≫ (α_ X Z Y).inv ≫
        (S.trivialBraiding X hX Z).hom ▷ Y := by
  have hr := S.hexagon_reverse 1 1 X Y hX hY Z
  have hc := S.braiding_comp_eqToHom (one_mul 1) (X ⊗ Y) (S.grading.tensor_mem hX hY) hXY Z
  have hu := S.action.unitIso_hom_app_F 1 Z
  have hn := S.trivialBraiding_naturality_right X hX (S.action.unitIso.hom.app Z)
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj Z) (one_mul 1)) =
      (S.action.γ 1 1).inv.app Z ≫ S.action.unitIso.hom.app ((S.action.F 1).obj Z) := by
    rw [hu, Iso.inv_hom_id_app_assoc]
  rw [key] at hc
  dsimp only [Functor.id_obj, Functor.comp_obj] at hc hn hr ⊢
  rw [trivialBraiding_hom S (X ⊗ Y), ← hc]
  simp only [comp_whiskerRight, Category.assoc]
  have a1 := associator_inv_naturality_left (S.action.unitIso.hom.app Z) X Y
  have a2 := associator_inv_naturality_left
    (S.action.unitIso.hom.app ((S.action.F 1).obj Z)) X Y
  dsimp only [Functor.id_obj] at a1 a2
  have a3 := associator_inv_naturality_middle X (S.action.unitIso.hom.app Z) Y
  dsimp only [Functor.id_obj] at a3
  have hn' : (S.braiding 1 X hX ((S.action.F 1).obj Z)).hom ▷ Y ≫
      S.action.unitIso.hom.app ((S.action.F 1).obj Z) ▷ X ▷ Y ≫
        S.action.unitIso.hom.app Z ▷ X ▷ Y =
      (X ◁ S.action.unitIso.hom.app Z) ▷ Y ≫ (S.trivialBraiding X hX Z).hom ▷ Y := by
    rw [← comp_whiskerRight (X ◁ S.action.unitIso.hom.app Z) _ Y, hn, trivialBraiding_hom,
      Category.assoc, comp_whiskerRight, comp_whiskerRight]
  rw [a1, reassoc_of% a2, reassoc_of% hr, hn', ← reassoc_of% a3, trivialBraiding_hom S Y,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The component of degree `1` of a braided `G`-crossed category is a braided category: its
braiding is the crossed braiding followed by the unit isomorphism of the action. -/
theorem nonempty_braidedCategory_component_one (S : BraidedGCrossed k G C) :
    Nonempty (BraidedCategory (S.grading.component 1).FullSubcategory) := by
  refine ⟨{ braiding := fun X Y =>
              (S.grading.component 1).isoMk (S.trivialBraiding X.obj X.property Y.obj)
            braiding_naturality_right := fun X {Y Z} f => ?_
            braiding_naturality_left := fun {X Y} f Z => ?_
            hexagon_forward := fun X Y Z => ?_
            hexagon_reverse := fun X Y Z => ?_ }⟩
  · exact ObjectProperty.hom_ext _ (S.trivialBraiding_naturality_right X.obj X.property f.hom)
  · exact ObjectProperty.hom_ext _
      (S.trivialBraiding_naturality_left X.property Y.property f.hom Z.obj)
  · exact ObjectProperty.hom_ext _
      (S.trivialBraiding_hexagon_forward X.obj X.property Y.obj Z.obj)
  · exact ObjectProperty.hom_ext _
      (S.trivialBraiding_hexagon_reverse X.obj Y.obj X.property Y.property (X ⊗ Y).property
        Z.obj)

end BraidedGCrossed

end TensorCat
