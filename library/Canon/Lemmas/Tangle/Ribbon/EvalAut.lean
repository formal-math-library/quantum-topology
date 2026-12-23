import Canon.Lemmas.Tangle.Ribbon.UniquenessIso
import Canon.Lemmas.StringNet.ListMap

/-!
# Automorphisms of an object act naturally on the evaluation of ribbon words

Let `θ` be a ribbon structure on `C` and `U` an object. An automorphism `φ` of `U` extends to a
natural automorphism `TangleB.RibbonCat.evalAut hθ U φ` of the evaluation functor
`TangleB.RibbonCat.eval hθ U` of the presented ribbon category. Its component at a word is the
tensor product over the letters of `φ` at the letters `true` and of the dual of the inverse of
`φ` at the letters `false` (`TangleB.RibbonCat.evalAut_hom_app_ofList`), so the evaluation of
every morphism of the presented ribbon category commutes with these tensor products
(`TangleB.RibbonCat.eval_map_comp_listMap_autLetter`).
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

universe v u

namespace TangleB

namespace RibbonCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The action of an automorphism `φ` of `U` on the objects of the two signs: `φ` on `U` for the
sign `true`, and the dual of the inverse of `φ` on the dual of `U` for the sign `false`. -/
def autLetter {U : C} (φ : U ≅ U) : ∀ s : Bool, valuationObj U s ⟶ valuationObj U s
  | true => φ.hom
  | false => rightAdjointMate φ.inv

/-- The natural automorphism of the evaluation functor of a ribbon category at an object `U`
which extends an automorphism `φ` of `U`. -/
def evalAut (hθ : TensorCat.IsRibbon θ) (U : C) (φ : U ≅ U) : eval hθ U ≅ eval hθ U :=
  evalNatIso hθ U U (whiskerRightIso φ (𝟙_ C))

variable (hθ : TensorCat.IsRibbon θ) (U : C) (φ : U ≅ U)

/-- The component of `evalAut` at a word, as an extension of the isomorphisms at the letters. -/
theorem evalAut_hom_app (w : List Bool) : (evalAut hθ U φ).hom.app (ofList w) =
    (extendIso (proj ⋙ eval hθ U) (proj ⋙ eval hθ U)
      (isoStrand (F := eval hθ U) (G := eval hθ U) (whiskerRightIso φ (𝟙_ C))) w).hom := rfl

/-- The component of `evalAut` at the strand `[false]` is the dual of the inverse of `φ`. -/
theorem evalAut_hom_app_pt_false :
    (evalAut hθ U φ).hom.app (pt false) = (rightAdjointMate φ.inv : (Uᘁ : C) ⟶ Uᘁ) ▷ 𝟙_ C := by
  symm
  refine @ExactPairing.eq_rightMateIso_hom C _ _ _ _ _ _ (imagePairing (proj ⋙ eval hθ U))
    (imagePairing (proj ⋙ eval hθ U)) (whiskerRightIso φ (𝟙_ C)) _ ?_
  have hε : @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ eval hθ U)) =
      (appIso (valuationObj U) [false] [true]).inv ≫
        ((Uᘁ : C) ◁ (ρ_ U).hom ≫ ε_ U (Uᘁ : C)) ≫ 𝟙 (𝟙_ C) := by
    have h1 : @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ eval hθ U)) =
        μ (proj ⋙ eval hθ U) (Obj.mk [false]) (Obj.mk [true]) ≫
          (proj ⋙ eval hθ U).map (Diag.cap true) ≫ η (proj ⋙ eval hθ U) := rfl
    have hμ : μ (proj ⋙ eval hθ U) (Obj.mk [false]) (Obj.mk [true]) =
        (appIso (valuationObj U) [false] [true]).inv := μ_proj_comp (eval hθ U) _ _
    have h2 : (proj ⋙ eval hθ U).map (Diag.cap true) = (Uᘁ : C) ◁ (ρ_ U).hom ≫ ε_ U (Uᘁ : C) :=
      valuation_map_cap_true θ U
    have hη : η (proj ⋙ eval hθ U) = 𝟙 (𝟙_ C) := by
      have h3 := Functor.Monoidal.ε_η (proj ⋙ eval hθ U)
      rw [ε_proj_comp] at h3
      exact (Category.id_comp _).symm.trans h3
    exact h1.trans (congr (congrArg CategoryStruct.comp hμ) (congr (congrArg CategoryStruct.comp h2) hη))
  rw [hε]
  have key : ((rightAdjointMate φ.inv : (Uᘁ : C) ⟶ Uᘁ) ⊗ₘ φ.hom) ≫ ε_ U (Uᘁ : C) =
      ε_ U (Uᘁ : C) := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, φ.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  simp only [appIso_cons_inv, appIso_nil_inv, whiskerRightIso_hom, Category.comp_id,
    Category.assoc]
  change ((rightAdjointMate φ.inv : (Uᘁ : C) ⟶ Uᘁ) ▷ 𝟙_ C ⊗ₘ φ.hom ▷ 𝟙_ C) ≫
      (α_ (Uᘁ : C) (𝟙_ C) (U ⊗ 𝟙_ C)).hom ≫ (Uᘁ : C) ◁ (λ_ (U ⊗ 𝟙_ C)).hom ≫
        (Uᘁ : C) ◁ (ρ_ U).hom ≫ ε_ U (Uᘁ : C) =
    (α_ (Uᘁ : C) (𝟙_ C) (U ⊗ 𝟙_ C)).hom ≫ (Uᘁ : C) ◁ (λ_ (U ⊗ 𝟙_ C)).hom ≫
      (Uᘁ : C) ◁ (ρ_ U).hom ≫ ε_ U (Uᘁ : C)
  have hS : ((rightAdjointMate φ.inv : (Uᘁ : C) ⟶ Uᘁ) ▷ 𝟙_ C ⊗ₘ φ.hom ▷ 𝟙_ C) ≫
      (α_ (Uᘁ : C) (𝟙_ C) (U ⊗ 𝟙_ C)).hom ≫ (Uᘁ : C) ◁ (λ_ (U ⊗ 𝟙_ C)).hom ≫
        (Uᘁ : C) ◁ (ρ_ U).hom =
    (α_ (Uᘁ : C) (𝟙_ C) (U ⊗ 𝟙_ C)).hom ≫ (Uᘁ : C) ◁ (λ_ (U ⊗ 𝟙_ C)).hom ≫
      (Uᘁ : C) ◁ (ρ_ U).hom ≫ ((rightAdjointMate φ.inv : (Uᘁ : C) ⟶ Uᘁ) ⊗ₘ φ.hom) := by
    monoidal
  rw [reassoc_of% hS, key]

/-- The component of `evalAut` at a one-letter word. -/
theorem evalAut_hom_app_pt (s : Bool) :
    (evalAut hθ U φ).hom.app (pt s) = autLetter φ s ▷ 𝟙_ C := by
  cases s
  · exact evalAut_hom_app_pt_false hθ U φ
  · rfl

/-- The component of `evalAut` at a word is the tensor product over its letters of `φ` at the
letters `true` and of the dual of the inverse of `φ` at the letters `false`. -/
theorem evalAut_hom_app_ofList : ∀ w : List Bool,
    (evalAut hθ U φ).hom.app (ofList w) = listMap (autLetter φ) w
  | [] => by
    rw [evalAut_hom_app]
    exact Functor.Monoidal.η_ε (proj ⋙ eval hθ U)
  | [s] => by
    refine (evalAut_hom_app_pt hθ U φ s).trans ?_
    exact (tensorHom_id _ _).symm
  | s :: t :: w => by
    have ih := evalAut_hom_app_ofList (t :: w)
    have hs := evalAut_hom_app_ofList [s]
    rw [evalAut_hom_app] at ih hs ⊢
    have e : (extendIso (proj ⋙ eval hθ U) (proj ⋙ eval hθ U)
        (isoStrand (F := eval hθ U) (G := eval hθ U) (whiskerRightIso φ (𝟙_ C)))
        (s :: t :: w)).hom =
        (appIso (valuationObj U) [s] (t :: w)).hom ≫
          ((extendIso (proj ⋙ eval hθ U) (proj ⋙ eval hθ U)
              (isoStrand (F := eval hθ U) (G := eval hθ U) (whiskerRightIso φ (𝟙_ C))) [s]).hom ⊗ₘ
            (extendIso (proj ⋙ eval hθ U) (proj ⋙ eval hθ U)
              (isoStrand (F := eval hθ U) (G := eval hθ U) (whiskerRightIso φ (𝟙_ C)))
              (t :: w)).hom) ≫
          (appIso (valuationObj U) [s] (t :: w)).inv := by
      change δ (proj ⋙ eval hθ U) (Obj.mk [s]) (Obj.mk (t :: w)) ≫ _ ≫
        μ (proj ⋙ eval hθ U) (Obj.mk [s]) (Obj.mk (t :: w)) = _
      rw [δ_proj_comp, μ_proj_comp]
      rfl
    rw [e, hs, ih]
    have h := listMap_append (autLetter φ) [s] (t :: w)
    change (appIso (valuationObj U) [s] (t :: w)).hom ≫
      (listMap (autLetter φ) [s] ⊗ₘ listMap (autLetter φ) (t :: w)) ≫
        (appIso (valuationObj U) [s] (t :: w)).inv = listMap (autLetter φ) ([s] ++ t :: w)
    rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- **Naturality of the evaluation of ribbon words in the object.** The evaluation at `U` of a
morphism of the presented ribbon category commutes with the action of an automorphism `φ` of `U`
on the tensor products of the words: `φ` on the letters `true` and the dual of the inverse of
`φ` on the letters `false`. -/
theorem eval_map_comp_listMap_autLetter {v w : List Bool} (f : ofList v ⟶ ofList w) :
    (eval hθ U).map f ≫ listMap (autLetter φ) w = listMap (autLetter φ) v ≫ (eval hθ U).map f := by
  have h := (evalAut hθ U φ).hom.naturality f
  rw [evalAut_hom_app_ofList, evalAut_hom_app_ofList] at h
  exact h

end RibbonCat

end TangleB
