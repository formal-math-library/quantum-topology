/-
The curl of a strand on its left is a full twist.
-/
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# The curl of a strand on its left

In the category of framed tangles, a minimum to the left of a strand, a crossing and a maximum make
a curl of the strand with the blackboard framing.

## Main results

* `TangleB.FT.leftCurl_eq_fullTwist`: the curl is the straight ribbon with one full turn.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleB.FT

private theorem comp_ids {C : Type*} [Category C] {X Y Z W : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : Z ⟶ W) : a ≫ b ≫ c = 𝟙 X ≫ a ≫ 𝟙 Y ≫ b ≫ 𝟙 Z ≫ c ≫ 𝟙 W := by
  simp

/-- The curl of a strand on its left is the straight ribbon with one full turn. -/
theorem leftCurl_eq_fullTwist :
    ((FramedHom.cup false : of [] ⟶ of [false, true]) ⊗ₘ 𝟙 (of [true]) :
        of [true] ⟶ of [false, true, true]) ≫
      (𝟙 (of [false]) ⊗ₘ (β_ (of [true]) (of [true])).hom :
        of [false, true, true] ⟶ of [false, true, true]) ≫
      ((FramedHom.cap true : of [false, true] ⟶ of []) ⊗ₘ 𝟙 (of [true]) :
        of [false, true, true] ⟶ of [true]) = fullTwist := by
  refine Eq.trans ?_ ((congrArg classFunctor.map (RibbonCat.curlL_pos true)).trans
    (classFunctor_map_twistPt true))
  rw [RibbonCat.curlL_true]
  have e : classFunctor.map (((RibbonCat.cup' true ▷ RibbonCat.pt true :
      RibbonCat.ofList [true] ⟶ RibbonCat.ofList [false, true, true]) ≫
      (RibbonCat.pt false ◁ (β_ (RibbonCat.pt true) (RibbonCat.pt true)).hom :
        RibbonCat.ofList [false, true, true] ⟶ RibbonCat.ofList [false, true, true]) ≫
      (RibbonCat.cap true ▷ RibbonCat.pt true :
        RibbonCat.ofList [false, true, true] ⟶ RibbonCat.ofList [true]))) = _ :=
    congrArg classFunctor.map (comp_ids _ _ _)
  refine Eq.trans ?_ e
  refine Eq.trans (congrArg₂ (· ≫ ·) ?_ (Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_)
    (classFunctor.map_comp _ _).symm)) (classFunctor.map_comp _ _).symm
  · exact (tensorHom_id _ _).trans ((classFunctor_map_whiskerRight _ _).trans
      (congrArg (· ▷ of [true]) (classFunctor_map_cup' true))).symm
  · exact (id_tensorHom _ _).trans ((classFunctor_map_whiskerLeft _ _).trans
      (congrArg (of [false] ◁ ·) (classFunctor_map_braiding_hom [true] [true]))).symm
  · exact (tensorHom_id _ _).trans ((classFunctor_map_whiskerRight _ _).trans
      (congrArg (· ▷ of [true]) (classFunctor_map_cap true))).symm

end TangleB.FT

end
