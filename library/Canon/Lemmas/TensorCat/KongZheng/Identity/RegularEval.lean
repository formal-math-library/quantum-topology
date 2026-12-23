/-
The category of bimodule endofunctors of the regular bimodule category as a tensor category.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.Evaluation
import Canon.TensorCat.DrinfeldCenterCat
import Canon.TensorCat.FinBimodEnd
import Canon.Lemmas.TensorCat.Functor

/-!
# Evaluation at the unit object as a tensor equivalence

For a finite tensor category `C`, evaluation at the unit object is a tensor equivalence from
`Fun_{C|C}(C, C)`, with `F ⊗ G = F ∘ G`, to the Drinfeld centre of `C`.

* `TensorCat.FinBimodCat.regularEval`: the functor, with its monoidal structure.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (linearMonoidalCat)

universe w v u

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- Tensoring with a fixed object is right exact. -/
instance preservesFiniteColimits_tensorLeft (X : C.carrier) :
    Limits.PreservesFiniteColimits (tensorLeft X) :=
  (C.tensor_bilinear.1 X).2.2

/-- An object of `endCat (regular C)` as a bimodule endofunctor of `C`. -/
abbrev regularFun (G : (regular C).endCat) :
    BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
  G.unmop

/-- Evaluation at the unit object, from `Fun_{C|C}(C, C)` to the centre. -/
def regularEval : (regular C).endCat ⥤ linearMonoidalCat k C.carrier where
  obj G := RegularEnd.toCenter (regularFun C G)
  map η := (RegularEnd.evalUnit (k := k) (C := C.carrier)).map η.unmop
  map_id G := (RegularEnd.evalUnit (k := k) (C := C.carrier)).map_id (regularFun C G)
  map_comp η θ := (RegularEnd.evalUnit (k := k) (C := C.carrier)).map_comp η.unmop θ.unmop

/-- The central object of the identity functor is the unit. -/
def regularEvalUnitIso : 𝟙_ (linearMonoidalCat k C.carrier) ≅ (regularEval C).obj (𝟙_ _) :=
  RegularEnd.isoOfComm (X := 𝟙_ (DrinfeldCenter C.carrier)) (Iso.refl _) fun U => by
    change 𝟙 (𝟙_ C.carrier) ▷ U ≫
        (RegularEnd.rightIso (regularFun C (𝟙_ (regular C).endCat)) U).inv ≫
          (RegularEnd.leftIso (regularFun C (𝟙_ (regular C).endCat)) U).hom =
      (DrinfeldCenter.halfBraiding (𝟙_ (DrinfeldCenter C.carrier)) U).hom ≫ U ◁ 𝟙 (𝟙_ C.carrier)
    rw [DrinfeldCenter.halfBraiding_unit, id_whiskerRight]
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (whiskerLeft_id U _)).trans (Category.comp_id _)).symm)
    refine (cancel_epi (RegularEnd.rightIso (regularFun C (𝟙_ (regular C).endCat)) U).hom).1
      ((Iso.hom_inv_id_assoc _ _).trans ?_)
    change (ρ_ U).inv ≫ 𝟙 _ = ((λ_ U).inv ≫ 𝟙 _) ≫ (λ_ U).hom ≫ (ρ_ U).inv
    simp

/-- The tensorator `G 1 ⊗ H 1 ≅ G (H 1)`. -/
def regularEvalTensorIso (G H : (regular C).endCat) :
    (regularEval C).obj G ⊗ (regularEval C).obj H ≅ (regularEval C).obj (G ⊗ H) :=
  RegularEnd.evalTensorIso (regularFun C G) (regularFun C H)

/-- The monoidal structure of evaluation at the unit object. -/
instance regularEvalMonoidal : (regularEval C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := regularEvalUnitIso C
      μIso := regularEvalTensorIso C
      μIso_hom_natural_left := fun {G G'} η H => DrinfeldCenter.hom_ext (by
        let U : C.carrier := (regularFun C H).toFunctor.obj (𝟙_ C.carrier)
        let t : regularFun C G ⟶ regularFun C G' := η.unmop
        change t.1.app (𝟙_ C.carrier) ▷ U ≫
            (RegularEnd.rightIso (regularFun C G') U).inv =
          (RegularEnd.rightIso (regularFun C G) U).inv ≫ t.1.app U
        rw [Iso.comp_inv_eq, Category.assoc, RegularEnd.app_comp_rightIso,
          Iso.inv_hom_id_assoc])
      μIso_hom_natural_right := fun {H H'} G η => DrinfeldCenter.hom_ext (by
        change (regularFun C G).toFunctor.obj (𝟙_ C.carrier) ◁ η.unmop.1.app (𝟙_ C.carrier) ≫
            (RegularEnd.rightIso (regularFun C G) _).inv =
          (RegularEnd.rightIso (regularFun C G) _).inv ≫
            (regularFun C G).toFunctor.map (η.unmop.1.app (𝟙_ C.carrier))
        rw [Iso.comp_inv_eq, Category.assoc]
        exact ((congrArg (_ ≫ ·) (RegularEnd.rightIso_naturality (regularFun C G) _)).trans
          (Iso.inv_hom_id_assoc _ _)).symm)
      associativity := fun G H K => DrinfeldCenter.hom_ext (by
        let U := (regularFun C K).toFunctor.obj (𝟙_ C.carrier)
        change (RegularEnd.rightIso (regularFun C G) _).inv ▷ U ≫
            (RegularEnd.rightIso ((regularFun C H).comp (regularFun C G)) U).inv ≫ 𝟙 _ =
          (α_ _ _ _).hom ≫ (regularFun C G).toFunctor.obj (𝟙_ C.carrier) ◁
              (RegularEnd.rightIso (regularFun C H) U).inv ≫
            (RegularEnd.rightIso (regularFun C G) ((regularFun C H).toFunctor.obj U)).inv
        refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
        have h := RegularEnd.rightIso_comp (regularFun C G) (regularFun C H) U
        refine (cancel_epi ((RegularEnd.rightIso (regularFun C G) _).hom ▷ U)).1 ?_
        refine (hom_inv_whiskerRight_assoc _ _ _).trans ?_
        refine (cancel_epi (RegularEnd.rightIso ((regularFun C H).comp (regularFun C G)) U).hom).1
          ((Iso.hom_inv_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _) h).symm.trans
            (Category.assoc _ _ _))))
        simp)
      left_unitality := fun G => DrinfeldCenter.hom_ext (by
        let U := (regularFun C G).toFunctor.obj (𝟙_ C.carrier)
        change (λ_ U).hom = 𝟙 (𝟙_ C.carrier) ▷ U ≫
            (RegularEnd.rightIso (regularFun C (𝟙_ (regular C).endCat)) U).inv ≫ 𝟙 _
        rw [id_whiskerRight, Category.id_comp]
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (cancel_epi (RegularEnd.rightIso (regularFun C (𝟙_ (regular C).endCat)) U).hom).1
          (Eq.trans ?_ (Iso.hom_inv_id _).symm)
        change ((λ_ U).inv ≫ 𝟙 _) ≫ (λ_ U).hom = 𝟙 U
        simp)
      right_unitality := fun G => DrinfeldCenter.hom_ext (by
        let U := (regularFun C G).toFunctor.obj (𝟙_ C.carrier)
        change (ρ_ U).hom = U ◁ 𝟙 (𝟙_ C.carrier) ≫
            (RegularEnd.rightIso (regularFun C G) (𝟙_ C.carrier)).inv ≫ 𝟙 _
        rw [whiskerLeft_id, Category.id_comp]
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (cancel_epi (RegularEnd.rightIso (regularFun C G) (𝟙_ C.carrier)).hom).1
          (Eq.trans ?_ (Iso.hom_inv_id _).symm)
        rw [RegularEnd.rightIso_unit]
        exact Iso.inv_hom_id _) }

instance : (regularEval C).IsEquivalence :=
  haveI h₁ : (unmopFunctor (EndMonoidal (regular C))).IsEquivalence :=
    inferInstanceAs (MonoidalOpposite.unmopEquiv (EndMonoidal (regular C))).functor.IsEquivalence
  @Functor.isEquivalence_trans _ _ _ _ _ _ (unmopFunctor (EndMonoidal (regular C)))
    (RegularEnd.evalUnit (k := k) (C := C.carrier)) h₁ (RegularEnd.isEquivalence_evalUnit (k := k))

/-- Evaluation at the unit object is a tensor functor. -/
theorem isTensorFunctor_regularEval : IsTensorFunctor k (regularEval C) := by
  have : (regularEval C).Additive := { map_add := fun {_ _ _ _} => DrinfeldCenter.hom_ext rfl }
  have : (regularEval C).Linear k := { map_smul := fun _ _ => DrinfeldCenter.hom_ext rfl }
  exact IsTensorFunctor.of_isEquivalence (k := k) _

end TensorCat.FinBimodCat
