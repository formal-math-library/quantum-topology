import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorAdditive
import Canon.Lemmas.LanglandsSatake.Fibre.TensorUnit
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.LanglandsSatake.SmoothProduct

/-!
# Evaluation on the external product of two sheaves of functions

On `X × Y` the inverse images of the functions on `X` and on `Y` evaluate to functions, and the
functions are a unit for the tensor product over the functions. Together these give a map
`O ⊠ O → O` that is defined without a pairing of sections, so it can test one.

## Main definitions

* `SatakeTheory.productEvaluation`: `O ⊠ O → O` on `X × Y`.

## Main results

* `SatakeTheory.productEvaluation_pairing`: its value on the tensor of `1 ⊗ a` and `1 ⊗ b` is
  the product of the pullbacks of `a` and `b`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsSatake LanglandsStatement SheafOfModules
open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule smooth_prod

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k]

section Tensor

variable {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The tensor product of two maps of modules on tensors of sections. -/
theorem tensorFunctor_map_sectionTensor (φ : M ⟶ M') (ψ : N ⟶ N') {W : Z.left.Opens}
    (m : DSections M W) (n : DSections N W) :
    (((tensorFunctor Z).map φ).app N ≫ ((tensorFunctor Z).obj M').map ψ).val.app (op W)
        (sectionTensor M N W m n) =
      sectionTensor M' N' W (φ.val.app (op W) m) (ψ.val.app (op W) n) := by
  refine SheafOfModules.eq_of_moduleGerm_eq fun x hx => ?_
  refine (stalkAb_map_stalkGerm (((tensorFunctor Z).map φ).app N ≫
    ((tensorFunctor Z).obj M').map ψ) W x hx (sectionTensor M N W m n)).symm.trans ?_
  refine (congrArg _ (tensorStalkMap_germ M N hx m n).symm).trans ?_
  refine (tensorStalkEquiv_map φ ψ x ((show StalkModule Z M x from moduleGerm M.val W x hx m) ⊗ₜ
    (show StalkModule Z N x from moduleGerm N.val W x hx n))).trans ?_
  refine Eq.trans ?_ (tensorStalkMap_germ M' N' hx _ _)
  exact congrArg₂ (fun a b => tensorStalkMap M' N' x (a ⊗ₜ b))
    (stalkAb_map_stalkGerm φ W x hx m) (stalkAb_map_stalkGerm ψ W x hx n)

/-- The tensor of two functions is their product under `O ⊗ O ≅ O`. -/
theorem tensorFunctorUnit_inv_sectionTensor {W : Z.left.Opens} (a b : Γ(Z.left, W)) :
    ((tensorFunctorUnit (X := Z)).inv.app (structureModule Z)).val.app (op W)
        (sectionTensor (structureModule Z) (structureModule Z) W a b) = a * b := by
  have hb : functionSMul (structureModule Z) b
      (show DSections (structureModule Z) W from (1 : Γ(Z.left, W))) = b := by
    show restrictSections Z le_rfl b * 1 = b
    rw [restrictSections_self, mul_one]
  have hab : functionSMul (structureModule Z) b (show DSections (structureModule Z) W from a) =
      a * b := by
    show restrictSections Z le_rfl b * a = a * b
    rw [restrictSections_self, mul_comm]
  have h : sectionTensor (structureModule Z) (structureModule Z) W a b =
      ((tensorFunctorUnit (X := Z)).hom.app (structureModule Z)).val.app (op W) (a * b) := by
    refine (congrArg (sectionTensor (structureModule Z) (structureModule Z) W a) hb.symm).trans ?_
    refine (sectionTensor_functionSMul_right b _ _).trans
      ((sectionTensor_functionSMul_left b _ _).symm.trans ?_)
    exact congrArg (tensorOne (structureModule Z) W) hab
  refine (congrArg _ h).trans ?_
  exact congrArg (fun g : structureModule Z ⟶ structureModule Z => g.val.app (op W) (a * b))
    ((tensorFunctorUnit (X := Z)).hom_inv_id_app (structureModule Z))

/-- The product of two maps into the functions, a map `P ⊗ Q → O`. -/
def tensorEvaluation {P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (e : P ⟶ structureModule Z) (e' : Q ⟶ structureModule Z) :
    ((tensorFunctor Z).obj P).obj Q ⟶ structureModule Z :=
  (((tensorFunctor Z).map e).app Q ≫ ((tensorFunctor Z).obj (structureModule Z)).map e') ≫
    (tensorFunctorUnit (X := Z)).inv.app (structureModule Z)

/-- The product of two maps into the functions takes `s ⊗ t` to the product of the values. -/
theorem tensorEvaluation_sectionTensor {P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (e : P ⟶ structureModule Z) (e' : Q ⟶ structureModule Z) {W : Z.left.Opens}
    {s : DSections P W} {t : DSections Q W} {a b : Γ(Z.left, W)} (ha : e.val.app (op W) s = a)
    (hb : e'.val.app (op W) t = b) :
    (tensorEvaluation e e').val.app (op W) (sectionTensor P Q W s t) = a * b := by
  subst ha hb
  exact (congrArg (((tensorFunctorUnit (X := Z)).inv.app (structureModule Z)).val.app (op W))
    (tensorFunctor_map_sectionTensor e e' s t)).trans (tensorFunctorUnit_inv_sectionTensor _ _)

/-- `tensorEvaluation` at a module equal to the tensor product. -/
def evaluationOfEq {A P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = (tensorModules Z).obj (P, Q)) (e : P ⟶ structureModule Z)
    (e' : Q ⟶ structureModule Z) : A ⟶ structureModule Z :=
  eqToHom hA ≫ tensorEvaluation e e'

/-- `evaluationOfEq` on the values of the pairing of two maps. -/
theorem evaluationOfEq_pairing {X₁ X₂ : Over (Spec (CommRingCat.of k))} {p₁ : Z ⟶ X₁}
    {p₂ : Z ⟶ X₂} {M₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    {M₂ : SheafOfModules.{u} (differentialOperatorSheaf X₂)}
    {A P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = (tensorModules Z).obj (P, Q)) (e : P ⟶ structureModule Z) (e' : Q ⟶ structureModule Z)
    (f : DModuleMap p₁ M₁ P) (g : DModuleMap p₂ M₂ Q) (ψ : DModulePairing p₁ p₂ M₁ M₂ A)
    (hψ : HEq ψ (pairingOfMaps f g)) {U : X₁.left.Opens} {V : X₂.left.Opens} {m : DSections M₁ U}
    {n : DSections M₂ V} {a b : Γ(Z.left, p₁.left ⁻¹ᵁ U ⊓ p₂.left ⁻¹ᵁ V)}
    (ha : e.val.app (op _) (restrictDSection P inf_le_left (f.app U m)) = a)
    (hb : e'.val.app (op _) (restrictDSection Q inf_le_right (g.app V n)) = b) :
    (evaluationOfEq hA e e').val.app (op _) (ψ.app U V m n) = a * b := by
  subst hA
  cases hψ
  rw [evaluationOfEq, eqToHom_refl, Category.id_comp]
  exact tensorEvaluation_sectionTensor e e' ha hb

end Tensor

/-- The inverse image of a function, restricted, evaluates to its pullback. -/
theorem transferPullbackEval_restrict {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
    [Smooth X.hom] {U : X.left.Opens} {W : Z.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) :
    (transferPullbackEval f).val.app (op W) (restrictDSection
        (transferPullback f (structureModule X)) h
        ((transferUnit f (structureModule X)).app U a)) = pullbackSections f h a :=
  (congrArg ((transferPullbackEval f).val.app (op W))
    (restrict_transferUnitOn f (structureModule X) le_rfl h a)).trans
      (transferPullbackEval_transferUnitOn f h a)

variable (X Y : Over (Spec (CommRingCat.of k)))

/-- A curried functor of two inverse images, on two objects. -/
private theorem curry_obj_obj {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : A ⥤ C) (G : B ⥤ D) (T : C × D ⥤ E) {H : A ⥤ B ⥤ E}
    (hH : H = Functor.curry.obj (F.prod G ⋙ T)) {M : A} {N : B} {P : C} {Q : D}
    (hP : F.obj M = P) (hQ : G.obj N = Q) : (H.obj M).obj N = T.obj (P, Q) := by
  subst hH hP hQ
  rfl

omit [CharZero k] in
/-- `O ⊠ O` is the tensor product of the inverse images of the functions. -/
theorem externalProduct_structureModule_eq :
    ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y) =
      (tensorModules (X ⨯ Y)).obj (transferPullback (prod.fst : X ⨯ Y ⟶ X) (structureModule X),
        transferPullback (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y)) :=
  curry_obj_obj _ _ _ externalProduct_eq rfl rfl

variable [Smooth X.hom] [Smooth Y.hom]

/-- The evaluation `O ⊠ O → O` on `X × Y`: the inverse images of the functions on the factors are
functions, and `O ⊗ O` is `O`. -/
def productEvaluation :
    ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y) ⟶
      structureModule (X ⨯ Y) :=
  evaluationOfEq (externalProduct_structureModule_eq X Y)
    (transferPullbackEval (prod.fst : X ⨯ Y ⟶ X)) (transferPullbackEval (prod.snd : X ⨯ Y ⟶ Y))

theorem productEvaluation_eq : productEvaluation X Y =
    evaluationOfEq (externalProduct_structureModule_eq X Y)
      (transferPullbackEval (prod.fst : X ⨯ Y ⟶ X))
      (transferPullbackEval (prod.snd : X ⨯ Y ⟶ Y)) :=
  rfl

/-- On the pairing of the maps `a ↦ 1 ⊗ a` and `b ↦ 1 ⊗ b` the evaluation is the product of the
pullbacks of `a` and `b`. -/
theorem productEvaluation_pairing (ψ : DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y)
      (structureModule X) (structureModule Y)
      (((externalProduct X Y).obj (structureModule X)).obj (structureModule Y)))
    (hψ : HEq ψ (pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) (structureModule X))
      (transferUnit (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y))))
    (U : X.left.Opens) (V : Y.left.Opens) (a : Γ(X.left, U)) (b : Γ(Y.left, V)) :
    (productEvaluation X Y).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
        (ψ.app U V a b) =
      pullbackSections (prod.fst : X ⨯ Y ⟶ X) inf_le_left a *
        pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b := by
  rw [productEvaluation_eq]
  exact evaluationOfEq_pairing (externalProduct_structureModule_eq X Y)
    (transferPullbackEval (prod.fst : X ⨯ Y ⟶ X)) (transferPullbackEval (prod.snd : X ⨯ Y ⟶ Y))
    (transferUnit (prod.fst : X ⨯ Y ⟶ X) (structureModule X))
    (transferUnit (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y)) ψ hψ
    (transferPullbackEval_restrict (prod.fst : X ⨯ Y ⟶ X) inf_le_left a)
    (transferPullbackEval_restrict (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b)

end SatakeTheory
