/-
The evaluation and the coevaluation of the duality between a finite tensor category and
its monoidal opposite.
-/
import Canon.Lemmas.TensorCat.Dual.DenseActionFunctor
import Canon.Lemmas.TensorCat.Dual.DenseRightActionFunctor
import Canon.Lemmas.TensorCat.Dual.EvaluationAction
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.TensorCat.TC.Product

/-!
# The evaluation and the coevaluation bimodule categories

Let `C` be a finite tensor category over a field `k` and `Cᵐᵒᵖ` its monoidal opposite. In
the 3-category of finite tensor categories the dual of `C` is `Cᵐᵒᵖ`; the evaluation and the
coevaluation are both the category `C`, as a bimodule category in two ways.

* `TensorCat.FinTensorCat.Product.evaluation P`, for a presentation `P` of `E` as the
  product `C ⊠ Cᵐᵒᵖ`: the category `C` as a bimodule category from `E` to `Vect`. The
  left action of `E` is the extension along `P` of the two-sided action
  `(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d` of `C × Cᵐᵒᵖ`, and `Vect` acts by the tensoring of `C` by
  vector spaces.
* `TensorCat.FinTensorCat.Product.coevaluation P`, for a presentation `P` of `E` as the
  product `Cᵐᵒᵖ ⊠ C`: the category `C` as a bimodule category from `Vect` to `E`. The right
  action of `E` is the extension along `P` of the two-sided action
  `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c` of `Cᵐᵒᵖ × C`.

The actions of `E` are determined by their comparison isomorphisms with the two-sided
actions (`evaluationIso`, `coevaluationIso`), which are natural and compatible with the
associativity and unit isomorphisms.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

variable (C) in
/-- The right action of `Cᵐᵒᵖ × C` on a finite tensor category `C`:
`m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`. -/
@[reducible]
def envelopingRightAction : MonoidalRightAction (C.mop.carrier × C.carrier) C.carrier :=
  twoSidedRightAction C.carrier

attribute [local instance] envelopingLeftAction envelopingRightAction

namespace Product

section Evaluation

variable (P : Product C C.mop E)

/-- The evaluation of the duality between a finite tensor category `C` and its monoidal
opposite, for a presentation of `E` as the product `C ⊠ Cᵐᵒᵖ`: the category `C` as a
bimodule category from `E` to `Vect`. The left action of `E` extends the two-sided action
`(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`, and `Vect` acts by the tensoring of `C` by vector spaces. -/
noncomputable def evaluation : FinBimodCat k E (vect k) :=
  letI : MonoidalLeftAction E.carrier C.carrier := P.evaluationActionData.monoidalLeftAction
  letI : MonoidalRightAction (FGModuleCat.{w} k) C.carrier :=
    vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring C.vectTensoringUnit
      C.vectTensoringUnit_naturality
  { carrier := C.carrier
    leftAction := P.evaluationActionData.monoidalLeftAction
    rightAction := vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
      C.vectTensoringUnit C.vectTensoringUnit_naturality
    bimodule := vectBimoduleCategoryRight
      (fun a => P.isRightExactBilinear_evaluationActionFunctor.1 a)
      (isRightExactBilinear_vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality)
    isFiniteAbelian := C.isFiniteAbelian
    leftAction_bilinear := P.isRightExactBilinear_evaluationActionFunctor
    rightAction_bilinear :=
      isRightExactBilinear_vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality }

/-- The comparison of the action on `C` of the object `c ⊠ d` of `E` with the two-sided
action: `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d`. -/
noncomputable def evaluationIso (x : C.carrier × C.mop.carrier) (m : P.evaluation.carrier) :
    P.functor.obj x ⊙ₗ m ≅ ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) :=
  P.evaluationActionData.φ' x m

/-- The comparison `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` is natural in `(c, d)`. -/
@[reassoc]
theorem evaluationIso_naturality_left {x x' : C.carrier × C.mop.carrier} (f : x ⟶ x')
    (m : P.evaluation.carrier) :
    P.functor.map f ⊵ₗ m ≫ (P.evaluationIso x' m).hom =
      (P.evaluationIso x m).hom ≫
        ((f.1 ▷ (m : C.carrier)) ⊗ₘ f.2.unmop :
          ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) ⟶ _) :=
  P.evaluationActionData.φ'_natural_left f m

/-- The comparison `(c ⊠ d) ⊙ₗ m ≅ (c ⊗ m) ⊗ d` is natural in `m`. -/
@[reassoc]
theorem evaluationIso_naturality_right (x : C.carrier × C.mop.carrier)
    {m m' : P.evaluation.carrier} (g : m ⟶ m') :
    P.functor.obj x ⊴ₗ g ≫ (P.evaluationIso x m').hom =
      (P.evaluationIso x m).hom ≫
        ((x.1 ◁ (g : (m : C.carrier) ⟶ m')) ▷ x.2.unmop :
          ((x.1 ⊗ (m : C.carrier)) ⊗ x.2.unmop : C.carrier) ⟶ _) :=
  P.evaluationActionData.φ'_natural_right x g

/-- The comparison isomorphisms are compatible with the associativity isomorphism of the
action of `E`, the tensorator of the presentation and the associators of `C`. -/
@[reassoc]
theorem evaluationIso_associativity (x x' : C.carrier × C.mop.carrier)
    (m : P.evaluation.carrier) :
    (αₗ (P.functor.obj x) (P.functor.obj x') m).hom ≫
        P.functor.obj x ⊴ₗ (P.evaluationIso x' m).hom ≫
          (P.evaluationIso x ((x'.1 ⊗ (m : C.carrier)) ⊗ x'.2.unmop : C.carrier)).hom =
      Functor.LaxMonoidal.μ P.functor x x' ⊵ₗ m ≫ (P.evaluationIso (x ⊗ x') m).hom ≫
        ((α_ ((x.1 ⊗ x'.1) ⊗ (m : C.carrier)) x'.2.unmop x.2.unmop).inv ≫
          ((α_ x.1 x'.1 (m : C.carrier)).hom ▷ x'.2.unmop ≫
            (α_ x.1 (x'.1 ⊗ (m : C.carrier)) x'.2.unmop).hom) ▷ x.2.unmop :
          (((x.1 ⊗ x'.1) ⊗ (m : C.carrier)) ⊗ (x'.2.unmop ⊗ x.2.unmop) : C.carrier) ⟶ _) :=
  P.evaluationActionData.actionAssocIso_hom_app_comp x x' m

/-- The comparison isomorphism at the unit object is compatible with the unit isomorphism
of the action of `E`, the unit of the presentation and the unitors of `C`. -/
theorem evaluationIso_unitality (m : P.evaluation.carrier) :
    (λₗ m).hom =
      Functor.LaxMonoidal.ε P.functor ⊵ₗ m ≫
        (P.evaluationIso (𝟙_ (C.carrier × C.mop.carrier)) m).hom ≫
          ((ρ_ (𝟙_ C.carrier ⊗ (m : C.carrier))).hom ≫ (λ_ _).hom :
            ((𝟙_ C.carrier ⊗ (m : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ⟶ m) :=
  P.evaluationActionData.actionUnitIso_hom_app m

end Evaluation

section Coevaluation

variable (P : Product C.mop C E)

/-- The two-sided action of `Cᵐᵒᵖ × C` on `C` extends along a presentation of `E` as the
product of the monoidal opposite of `C` and `C` to a functor `E × C → C`, right exact and
linear in each variable. -/
theorem exists_coevaluationActionFunctor :
    ∃ t : DenseRightActionFunctor P.functor (𝟭 C.carrier), IsRightExactBilinear k t.act := by
  obtain ⟨G, hG, ⟨e⟩⟩ := P.isDeligneTensorProduct.exists_bifunctor_iso_left
    C.isFiniteAbelian.abelian C.isFiniteAbelian.abelian
    (twoSidedRightActionFunctor C.carrier)
    (isRightExactLinear_twoSidedRightActionFunctor_obj C.carrier C.tensor_bilinear)
    (isRightExactBilinear_curry_twoSidedRightActionFunctor_flip_obj C.carrier
      C.tensor_bilinear)
  rw [Functor.uncurry_obj_curry_obj] at e
  refine ⟨{ act := G
            φ := fun y x => (e.app x).app y
            φ_natural_left := fun g x => ?_
            φ_natural_right := fun y _ _ f => ?_ }, hG⟩
  · exact (e.hom.app x).naturality g
  · exact congrArg (fun t => t.app y) (e.hom.naturality f)

/-- A functor `E × C → C`, right exact and linear in each variable, extending the two-sided
action of `Cᵐᵒᵖ × C` on `C` along a presentation of `E` as the product of the monoidal
opposite of `C` and `C`. -/
noncomputable def coevaluationActionFunctor :
    DenseRightActionFunctor P.functor (𝟭 C.carrier) :=
  P.exists_coevaluationActionFunctor.choose

/-- The extension of the two-sided right action is right exact and linear in each
variable. -/
theorem isRightExactBilinear_coevaluationActionFunctor :
    IsRightExactBilinear k P.coevaluationActionFunctor.act :=
  P.exists_coevaluationActionFunctor.choose_spec

/-- The data of the right action of `E` on `C` extending the two-sided action of
`Cᵐᵒᵖ × C`. -/
noncomputable def coevaluationActionData : DenseRightActionData P.functor (𝟭 C.carrier) :=
  P.coevaluationActionFunctor.denseRightActionData P.isRexDense (isRexDense_id k)
    C.isFiniteAbelian.abelian E.tensor_bilinear
    P.isRightExactBilinear_coevaluationActionFunctor

/-- The coevaluation of the duality between a finite tensor category `C` and its monoidal
opposite, for a presentation of `E` as the product `Cᵐᵒᵖ ⊠ C`: the category `C` as a
bimodule category from `Vect` to `E`. The right action of `E` extends the two-sided action
`m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`, and `Vect` acts by the tensoring of `C` by vector spaces. -/
noncomputable def coevaluation : FinBimodCat k (vect k) E :=
  letI : MonoidalRightAction E.carrier C.carrier :=
    P.coevaluationActionData.monoidalRightAction
  letI : MonoidalLeftAction (FGModuleCat.{w} k) C.carrier :=
    vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring C.vectTensoringUnit
      C.vectTensoringUnit_naturality
  { carrier := C.carrier
    leftAction := vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
      C.vectTensoringUnit C.vectTensoringUnit_naturality
    rightAction := P.coevaluationActionData.monoidalRightAction
    bimodule := vectBimoduleCategoryLeft
      (isRightExactBilinear_vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality)
      (fun a => P.isRightExactBilinear_coevaluationActionFunctor.1 a)
    isFiniteAbelian := C.isFiniteAbelian
    leftAction_bilinear :=
      isRightExactBilinear_vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality
    rightAction_bilinear := P.isRightExactBilinear_coevaluationActionFunctor }

/-- The comparison of the action on `C` of the object `d ⊠ c` of `E` with the two-sided
action: `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c`. -/
noncomputable def coevaluationIso (m : P.coevaluation.carrier)
    (y : C.mop.carrier × C.carrier) :
    m ⊙ᵣ P.functor.obj y ≅ ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) :=
  P.coevaluationActionData.φ' m y

/-- The comparison `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c` is natural in `m`. -/
@[reassoc]
theorem coevaluationIso_naturality_left {m m' : P.coevaluation.carrier} (g : m ⟶ m')
    (y : C.mop.carrier × C.carrier) :
    g ⊵ᵣ P.functor.obj y ≫ (P.coevaluationIso m' y).hom =
      (P.coevaluationIso m y).hom ≫
        ((y.1.unmop ◁ (g : (m : C.carrier) ⟶ m')) ▷ y.2 :
          ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) ⟶ _) :=
  P.coevaluationActionData.φ'_natural_left g y

/-- The comparison `m ⊙ᵣ (d ⊠ c) ≅ (d ⊗ m) ⊗ c` is natural in `(d, c)`. -/
@[reassoc]
theorem coevaluationIso_naturality_right (m : P.coevaluation.carrier)
    {y y' : C.mop.carrier × C.carrier} (f : y ⟶ y') :
    m ⊴ᵣ P.functor.map f ≫ (P.coevaluationIso m y').hom =
      (P.coevaluationIso m y).hom ≫
        ((f.1.unmop ▷ (m : C.carrier)) ⊗ₘ f.2 :
          ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) ⟶ _) :=
  P.coevaluationActionData.φ'_natural_right m f

/-- The comparison isomorphisms are compatible with the associativity isomorphism of the
action of `E`, the tensorator of the presentation and the associators of `C`. -/
@[reassoc]
theorem coevaluationIso_associativity (m : P.coevaluation.carrier)
    (y y' : C.mop.carrier × C.carrier) :
    (αᵣ m (P.functor.obj y) (P.functor.obj y')).hom ≫
        (P.coevaluationIso m y).hom ⊵ᵣ P.functor.obj y' ≫
          (P.coevaluationIso ((y.1.unmop ⊗ (m : C.carrier)) ⊗ y.2 : C.carrier) y').hom =
      m ⊴ᵣ Functor.LaxMonoidal.μ P.functor y y' ≫ (P.coevaluationIso m (y ⊗ y')).hom ≫
        ((α_ ((y'.1.unmop ⊗ y.1.unmop) ⊗ (m : C.carrier)) y.2 y'.2).inv ≫
          ((α_ y'.1.unmop y.1.unmop (m : C.carrier)).hom ▷ y.2 ≫
            (α_ y'.1.unmop (y.1.unmop ⊗ (m : C.carrier)) y.2).hom) ▷ y'.2 :
          (((y'.1.unmop ⊗ y.1.unmop) ⊗ (m : C.carrier)) ⊗ (y.2 ⊗ y'.2) : C.carrier) ⟶ _) :=
  P.coevaluationActionData.actionAssocIso_hom_app_comp m y y'

/-- The comparison isomorphism at the unit object is compatible with the unit isomorphism
of the action of `E`, the unit of the presentation and the unitors of `C`. -/
theorem coevaluationIso_unitality (m : P.coevaluation.carrier) :
    (ρᵣ m).hom =
      m ⊴ᵣ Functor.LaxMonoidal.ε P.functor ≫
        (P.coevaluationIso m (𝟙_ (C.mop.carrier × C.carrier))).hom ≫
          ((ρ_ (𝟙_ C.carrier ⊗ (m : C.carrier))).hom ≫ (λ_ _).hom :
            ((𝟙_ C.carrier ⊗ (m : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ⟶ m) :=
  P.coevaluationActionData.actionUnitIso_hom_app m

end Coevaluation

end Product

end FinTensorCat

end TensorCat
