/-
The double braiding of an object of degree one with a homogeneous object.
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# The double braiding with the trivial component

For `U` of degree `1` and `X` of degree `g` in a braided `G`-crossed category, braiding `U` past `X`
and then `X` past `U` is an isomorphism `U ⊗ X ≅ T_g(U) ⊗ X`.

* `TensorCat.BraidedGCrossed.doubleBraidingOne`: this isomorphism.
* `TensorCat.BraidedGCrossed.doubleBraidingOne_tensor`: at a product in the first variable.
* `TensorCat.BraidedGCrossed.doubleBraidingOne_mul`, `doubleBraidingOne_action`: at a product in
  the second variable.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C)

/-- An object of degree `1` braided past a homogeneous object and back. -/
def doubleBraidingOne (g : G) (U : C) (hU : S.grading.component 1 U) (X : C)
    (hX : S.grading.component g X) : U ⊗ X ≅ (S.action.F g).obj U ⊗ X :=
  S.trivialBraiding U hU X ≪≫ S.braiding g X hX U

@[reassoc]
theorem doubleBraidingOne_naturality_left (g : G) {U V : C} (hU : S.grading.component 1 U)
    (hV : S.grading.component 1 V) (f : U ⟶ V) (X : C) (hX : S.grading.component g X) :
    f ▷ X ≫ (S.doubleBraidingOne g V hV X hX).hom =
      (S.doubleBraidingOne g U hU X hX).hom ≫ (S.action.F g).map f ▷ X := by
  simp only [doubleBraidingOne, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% S.trivialBraiding_naturality_left hU hV f X,
    S.braiding_naturality_right g X hX f]

@[reassoc]
theorem doubleBraidingOne_naturality_right (g : G) (U : C) (hU : S.grading.component 1 U)
    {X Y : C} (hX : S.grading.component g X) (hY : S.grading.component g Y) (f : X ⟶ Y) :
    U ◁ f ≫ (S.doubleBraidingOne g U hU Y hY).hom =
      (S.doubleBraidingOne g U hU X hX).hom ≫ (S.action.F g).obj U ◁ f := by
  simp only [doubleBraidingOne, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% S.trivialBraiding_naturality_right U hU f,
    S.braiding_naturality_left g hX hY f U]

/-- The braiding of an object of degree one with a product. -/
theorem trivialBraiding_hom_tensorObj (U : C) (hU : S.grading.component 1 U) (X Y : C) :
    (S.trivialBraiding U hU (X ⊗ Y)).hom =
      (α_ U X Y).inv ≫ (S.trivialBraiding U hU X).hom ▷ Y ≫ (α_ X U Y).hom ≫
        X ◁ (S.trivialBraiding U hU Y).hom ≫ (α_ X Y U).inv := by
  rw [← cancel_epi (α_ U X Y).hom, ← cancel_mono (α_ X Y U).hom]
  simpa using S.trivialBraiding_hexagon_forward U hU X Y

/-- The double braiding of a product of two objects of degree one. -/
theorem doubleBraidingOne_tensor (g : G) (U V : C) (hU : S.grading.component 1 U)
    (hV : S.grading.component 1 V) (hUV : S.grading.component 1 (U ⊗ V)) (X : C)
    (hX : S.grading.component g X) :
    (S.doubleBraidingOne g (U ⊗ V) hUV X hX).hom =
      (S.trivialBraiding V hV U).inv ▷ X ≫ (α_ V U X).hom ≫
        V ◁ (S.doubleBraidingOne g U hU X hX).hom ≫ (α_ V ((S.action.F g).obj U) X).inv ≫
          (S.trivialBraiding V hV ((S.action.F g).obj U)).hom ▷ X ≫
            (α_ ((S.action.F g).obj U) V X).hom ≫
              (S.action.F g).obj U ◁ (S.doubleBraidingOne g V hV X hX).hom ≫
                (α_ _ _ X).inv ≫ μ (S.action.F g) U V ▷ X := by
  have hf : (S.braiding g X hX (U ⊗ V)).hom =
      (α_ X U V).inv ≫ (S.braiding g X hX U).hom ▷ V ≫ (α_ _ X V).hom ≫
        (S.action.F g).obj U ◁ (S.braiding g X hX V).hom ≫ (α_ _ _ X).inv ≫
          μ (S.action.F g) U V ▷ X := by
    rw [← cancel_epi (α_ X U V).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% S.hexagon_forward g X hX U V, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.comp_id]
  have hr : (S.trivialBraiding (U ⊗ V) hUV X).hom =
      (α_ U V X).hom ≫ U ◁ (S.trivialBraiding V hV X).hom ≫ (α_ U X V).inv ≫
        (S.trivialBraiding U hU X).hom ▷ V ≫ (α_ X U V).hom := by
    rw [← cancel_epi (α_ U V X).inv, ← cancel_mono (α_ X U V).inv]
    simpa using S.trivialBraiding_hexagon_reverse U V hU hV hUV X
  have hn := S.trivialBraiding_naturality_right V hV (S.doubleBraidingOne g U hU X hX).hom
  rw [S.trivialBraiding_hom_tensorObj, S.trivialBraiding_hom_tensorObj,
    ← cancel_mono (α_ ((S.action.F g).obj U) X V).hom] at hn
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hn
  simp only [doubleBraidingOne, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] at hn ⊢
  rw [reassoc_of% hn, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, hr, hf]
  simp

/-- The double braiding with a product of two homogeneous objects. -/
theorem doubleBraidingOne_mul {g h f : G} (e : g * h = f) (U : C)
    (hU : S.grading.component 1 U) (X Y : C) (hX : S.grading.component g X)
    (hY : S.grading.component h Y) (hXY : S.grading.component f (X ⊗ Y)) :
    (S.doubleBraidingOne f U hU (X ⊗ Y) hXY).hom =
      (α_ U X Y).inv ≫ (S.trivialBraiding U hU X).hom ▷ Y ≫ (α_ X U Y).hom ≫
        X ◁ (S.doubleBraidingOne h U hU Y hY).hom ≫ (α_ X ((S.action.F h).obj U) Y).inv ≫
          (S.braiding g X hX ((S.action.F h).obj U)).hom ▷ Y ≫ (α_ _ X Y).hom ≫
            ((S.action.γ g h).hom.app U ≫
              eqToHom (congrArg (fun m => (S.action.F m).obj U) e)) ▷ (X ⊗ Y) := by
  subst e
  have hr := S.hexagon_reverse g h X Y hX hY U
  simp only [doubleBraidingOne, Iso.trans_hom, S.trivialBraiding_hom_tensorObj,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, eqToHom_refl, Category.comp_id]
  rw [← reassoc_of% hr, Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id_app,
    id_whiskerRight, Category.comp_id]

/-- The double braiding with a product whose first factor has degree one. -/
theorem doubleBraidingOne_action (g : G) (U A X : C) (hU : S.grading.component 1 U)
    (hA : S.grading.component 1 A) (hX : S.grading.component g X)
    (hAX : S.grading.component g (A ⊗ X)) :
    (S.doubleBraidingOne g U hU (A ⊗ X) hAX).hom =
      (α_ U A X).inv ≫ (S.trivialBraiding U hU A).hom ▷ X ≫ (α_ A U X).hom ≫
        A ◁ (S.doubleBraidingOne g U hU X hX).hom ≫ (α_ A ((S.action.F g).obj U) X).inv ≫
          (S.trivialBraiding A hA ((S.action.F g).obj U)).hom ▷ X ≫ (α_ _ A X).hom := by
  rw [S.doubleBraidingOne_mul (one_mul g) U hU A X hA hX hAX, ← S.action.unitIso_hom_app_F,
    S.trivialBraiding_hom A hA, comp_whiskerRight _ _ X, Category.assoc]
  congr 6
  exact (associator_naturality_left _ A X).symm

end BraidedGCrossed

end TensorCat

end
