/-
Graded vector spaces and vector spaces acting on vector spaces: the bimodule endofunctors are
the representations of the group.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecGDual
import Canon.TensorCat.FinBimodEnd
import Canon.TensorCat.TC.Vect

/-!
# The dual of graded vector spaces with respect to vector spaces, as a bimodule statement

Let `G` be a finite group and `k` a field. Vector spaces are a bimodule category with
`G`-graded vector spaces acting from the left through the forgetful functor and vector spaces
acting from the right by the tensor product (`TensorCat.VecG.forgetBimodule`). Its bimodule
endofunctors, with the tensor product `F ⊗ H = H ∘ F`, are the representations of `G`
(`TensorCat.VecG.repBimodFunctor`, a monoidal equivalence).

The right linearity carries no data: over vector spaces, a natural transformation between
bimodule endofunctors that commutes with the left lineators commutes with the right ones.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory ModuleCat

open scoped MonoidalLeftAction MonoidalRightAction TensorProduct

open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.OplaxLeftLinear

universe w

open scoped MonoidalLeftAction in
/-- When vector spaces act from the right, a natural transformation between bimodule functors
that commutes with the left lineators is a bimodule transformation. -/
theorem FinBimodCat.isBimoduleTransformation_of_left {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C (FinTensorCat.vect k)}
    (F H : M ⟶ N) (η : F.toFunctor ⟶ H.toFunctor)
    (hη : ∀ (c : C.carrier) (m : M.carrier),
      δₗ F.toFunctor c m ≫ (c ⊴ₗ η.app m) = η.app (c ⊙ₗ m) ≫ δₗ H.toFunctor c m) :
    IsBimoduleTransformation C.carrier (FinTensorCat.vect k).carrier η := by
  refine ⟨hη, fun m W => ?_⟩
  refine FiniteModules.eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FinTensorCat.vect k).carrier M.carrier).flip.obj m ⋙
      F.toFunctor)
    (Ψ := (MonoidalRightAction.curriedAction (FinTensorCat.vect k).carrier N.carrier).flip.obj
      (H.toFunctor.obj m))
    ((M.rightAction_bilinear.2 m).comp F.isRightExactLinear)
    (fun V => let V' : (FinTensorCat.vect k).carrier := V
      δᵣ F.toFunctor m V' ≫ η.app m ⊵ᵣ V')
    (fun V => let V' : (FinTensorCat.vect k).carrier := V
      η.app (m ⊙ᵣ V') ≫ δᵣ H.toFunctor m V') ?_ ?_ ?_ W
  · intro (V : (FinTensorCat.vect k).carrier) (V' : (FinTensorCat.vect k).carrier) (f : V ⟶ V')
    change F.toFunctor.map (m ⊴ᵣ f) ≫ δᵣ F.toFunctor m V' ≫ η.app m ⊵ᵣ V' =
      (δᵣ F.toFunctor m V ≫ η.app m ⊵ᵣ V) ≫ H.toFunctor.obj m ⊴ᵣ f
    rw [reassoc_of% δᵣ_naturality_right F.toFunctor m f, Category.assoc,
      MonoidalRightAction.action_exchange]
  · intro (V : (FinTensorCat.vect k).carrier) (V' : (FinTensorCat.vect k).carrier) (f : V ⟶ V')
    change F.toFunctor.map (m ⊴ᵣ f) ≫ η.app _ ≫ δᵣ H.toFunctor m V' =
      (η.app _ ≫ δᵣ H.toFunctor m V) ≫ H.toFunctor.obj m ⊴ᵣ f
    rw [η.naturality_assoc, δᵣ_naturality_right, Category.assoc]
  · change δᵣ F.toFunctor m (𝟙_ (FinTensorCat.vect k).carrier) ≫
        η.app m ⊵ᵣ (𝟙_ (FinTensorCat.vect k).carrier) =
      η.app (m ⊙ᵣ 𝟙_ (FinTensorCat.vect k).carrier) ≫ δᵣ H.toFunctor m _
    have h₁ := δᵣ_unitality_inv (C := (FinTensorCat.vect k).carrier) F.toFunctor m
    have h₂ := δᵣ_unitality_inv (C := (FinTensorCat.vect k).carrier) H.toFunctor m
    rw [← cancel_epi (F.toFunctor.map (ρᵣ m).inv), ← reassoc_of% h₁, η.naturality_assoc, ← h₂]
    simp

namespace VecG

variable (k : Type) [Field k] (G : Type) [Group G] [Finite G]

attribute [local instance] forgetAction

/-- Graded vector spaces from the left and vector spaces from the right act compatibly on
vector spaces. -/
@[instance_reducible]
def forgetBimoduleCategory :
    BimoduleCategory (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{0} k)
      (FGModuleCat.{0} k) where
  middleAssocIso X m W :=
    (piTwistEquiv m W fun _ : X.ι => LinearEquiv.refl k W).toFGModuleCatIso
  middleAssocIso_hom_naturality {_ _ m _ _ _} f g h := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
    funext j
    change g.hom.hom (matAct m (mat f) v j) ⊗ₜ[k] h.hom.hom x =
      (TensorProduct.map g.hom.hom h.hom.hom) (matAct _ (mat f) (fun i => v i ⊗ₜ[k] x) j)
    simp only [matAct_apply, map_sum, map_smul, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.map_tmul]
  pentagon_left X Y m W := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  pentagon_right X m V W := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  triangle_left m W := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  triangle_right X m :=
    FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => funext fun _ => rfl)

omit [Finite G] in
/-- Acting by a fixed graded vector space is right exact and linear. -/
theorem isRightExactLinear_actionLeft_forgetAction
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    IsRightExactLinear k (MonoidalLeftAction.actionLeft (FGModuleCat.{0} k) X) :=
  have : (MonoidalLeftAction.actionLeft (FGModuleCat.{0} k) X).Additive :=
    ⟨fun {_ _ f g} => forgetAction_actionHomRight_add X f g⟩
  ⟨this, ⟨fun f r => forgetAction_actionHomRight_smul r X f⟩,
    haveI := FiniteModules.isLocallyFinite k k
    haveI : IsSemisimple (FGModuleCat.{0} k) := fgModuleCat_isSemisimple
    preservesFiniteColimits_of_isSemisimple k _⟩

/-- Acting on a fixed vector space is right exact and linear. -/
theorem isRightExactLinear_actionRight_forgetAction (m : FGModuleCat.{0} k) :
    IsRightExactLinear k
      (MonoidalLeftAction.actionRight (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) m) :=
  ⟨forgetAction_actionRight_additive m, ⟨fun f r => forgetAction_smul_actionHomLeft r f m⟩,
    forgetAction_preservesFiniteColimits m⟩

/-- Vector spaces, acted on by `G`-graded vector spaces from the left through the forgetful
functor and by vector spaces from the right. -/
def forgetBimodule :
    FinBimodCat k (FinTensorCat.vecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FinTensorCat.vect k) where
  carrier := FGModuleCat.{0} k
  category := (FinTensorCat.vect k).category
  preadditive := (FinTensorCat.vect k).preadditive
  linear := (FinTensorCat.vect k).linear
  leftAction := forgetAction k G
  rightAction := (FinBimodCat.regular (FinTensorCat.vect k)).rightAction
  bimodule := forgetBimoduleCategory k G
  isFiniteAbelian := (FinTensorCat.vect k).isFiniteAbelian
  leftAction_bilinear :=
    ⟨isRightExactLinear_actionLeft_forgetAction k G,
      isRightExactLinear_actionRight_forgetAction k G⟩
  rightAction_bilinear := (FinBimodCat.regular (FinTensorCat.vect k)).rightAction_bilinear

variable {k G}

/-- Tensoring with a representation of `G`, as a bimodule endofunctor. -/
def repBimodFun (V : Action (FGModuleCat.{0} k) G) : forgetBimodule k G ⟶ forgetBimodule k G :=
  let T : (forgetBimodule k G).carrier ⥤ (forgetBimodule k G).carrier :=
    (repModuleEnd V).toFunctor
  letI hl : T.LeftLinear (FinTensorCat.vecG k (1 : groupCohomology.mulCocycles₃ G kˣ)).carrier :=
    (repModuleEnd V).leftLinear
  letI hr : T.RightLinear (FinTensorCat.vect k).carrier :=
    FiniteModules.rightLinearOfLineator T
      (fun m W =>
        haveI : Module.Finite k W.obj := W.property
        haveI : Module.Finite k m.obj := m.property
        (TensorProduct.rightComm k m.obj V.V.obj W.obj).toFGModuleCatIso)
      (fun _ _ _ _ => FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      (fun _ _ => FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      (fun _ _ _ => FGModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext'
        fun _ _ => TensorProduct.ext' fun _ _ => rfl)))
      (fun _ => FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
  { toFunctor := T
    leftLinear := hl
    rightLinear := hr
    isRightExactLinear :=
      ⟨(repModuleEnd V).additive, (repModuleEnd V).linear,
        (repModuleEnd V).preservesFiniteColimits⟩
    middle := fun _ _ _ => FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl) }

/-- The module endofunctor under a bimodule endofunctor. -/
def toModuleEndObj (F : forgetBimodule k G ⟶ forgetBimodule k G) :
    ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{0} k) where
  toFunctor := F.toFunctor
  additive := F.isRightExactLinear.1
  linear := F.isRightExactLinear.2.1
  preservesFiniteColimits := F.isRightExactLinear.2.2
  leftLinear := F.leftLinear

omit [Finite G] in
/-- Equal morphisms of the monoidal opposite have equal transformations. -/
theorem natTrans_unmop_congr
    {F H : (ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{0} k))ᴹᵒᵖ}
    {f g : F ⟶ H} (h : f = g) : ModuleEnd.natTrans f.unmop = ModuleEnd.natTrans g.unmop :=
  h ▸ rfl

/-- A morphism of module endofunctors between bimodule endofunctors, as a morphism of these. -/
def ofModuleEndHom {F H : forgetBimodule k G ⟶ forgetBimodule k G}
    (ν : toModuleEndObj F ⟶ toModuleEndObj H) : F ⟶ H :=
  ⟨ModuleEnd.natTrans ν,
    FinBimodCat.isBimoduleTransformation_of_left F H (ModuleEnd.natTrans ν) ν.2⟩

/-- A bimodule endofunctor is tensoring with the representation on its value at `k`. -/
def repBimodIso (F : forgetBimodule k G ⟶ forgetBimodule k G) :
    repBimodFun (modRep (toModuleEndObj F)) ≅ F where
  hom := ofModuleEndHom (repModuleEndIso (toModuleEndObj F)).hom
  inv := ofModuleEndHom (repModuleEndIso (toModuleEndObj F)).inv
  hom_inv_id := BimoduleFunctor.hom_ext
    (congrArg ModuleEnd.natTrans (repModuleEndIso (toModuleEndObj F)).hom_inv_id)
  inv_hom_id := BimoduleFunctor.hom_ext
    (congrArg ModuleEnd.natTrans (repModuleEndIso (toModuleEndObj F)).inv_hom_id)

/-- An isomorphism of bimodule endofunctors, in `oppositeEndCat`. -/
def endIso {F H : forgetBimodule k G ⟶ forgetBimodule k G} (e : F ≅ H) :
    @Iso (forgetBimodule k G).oppositeEndCat _ F H :=
  e

variable (k G)

/-- Representations of `G` as bimodule endofunctors: `V ↦ - ⊗ V`. -/
def repBimodFunctor :
    Action (FGModuleCat.{0} k) G ⥤ (forgetBimodule k G).oppositeEndCat where
  obj V := repBimodFun V
  map f := ofModuleEndHom (repModuleEndMap f)
  map_id V := BimoduleFunctor.hom_ext (by
    ext m : 2
    let m' : FGModuleCat.{0} k := m
    exact MonoidalCategory.whiskerLeft_id m' V.V)
  map_comp f g := BimoduleFunctor.hom_ext (by
    ext m : 2
    let m' : FGModuleCat.{0} k := m
    exact MonoidalCategory.whiskerLeft_comp m' f.hom g.hom)

instance : (repBimodFunctor k G).IsEquivalence where
  faithful := ⟨fun {V W f g} h => by
    refine (repFunctor k G).map_injective
      (congrArg Quiver.Hom.mop (ModuleEnd.natTrans_injective _ _ ?_))
    have h' : ofModuleEndHom (F := repBimodFun V) (H := repBimodFun W) (repModuleEndMap f) =
        ofModuleEndHom (F := repBimodFun V) (H := repBimodFun W) (repModuleEndMap g) := h
    exact congrArg (fun t : repBimodFun V ⟶ repBimodFun W => t.1) h'⟩
  full := ⟨fun {V W} η => by
    let η' : repBimodFun V ⟶ repBimodFun W := η
    let ν : repModuleEnd V ⟶ repModuleEnd W := ⟨η'.1, η'.2.1⟩
    obtain ⟨f, hf⟩ := (repFunctor k G).map_surjective ν.mop
    exact ⟨f, show ofModuleEndHom (F := repBimodFun V) (H := repBimodFun W)
      (repModuleEndMap f) = η' from
      BimoduleFunctor.hom_ext (by
        have h := natTrans_unmop_congr hf
        exact h)⟩⟩
  essSurj := ⟨fun F => ⟨modRep (toModuleEndObj F), ⟨endIso (repBimodIso F)⟩⟩⟩

/-- The identity functor is tensoring with the trivial representation. -/
def repBimodUnitIso :
    𝟙_ (forgetBimodule k G).oppositeEndCat ≅ (repBimodFunctor k G).obj (𝟙_ _) :=
  endIso (k := k) (G := G) (F := 𝟙 (forgetBimodule k G))
    (H := repBimodFun (𝟙_ (Action (FGModuleCat.{0} k) G)))
    { hom := ofModuleEndHom (repUnitIso k G).hom
      inv := ofModuleEndHom (repUnitIso k G).inv
      hom_inv_id := BimoduleFunctor.hom_ext
        (congrArg ModuleEnd.natTrans (repUnitIso k G).hom_inv_id)
      inv_hom_id := BimoduleFunctor.hom_ext
        (congrArg ModuleEnd.natTrans (repUnitIso k G).inv_hom_id) }

variable {k G}

/-- Tensoring with `V` and then with `W` is tensoring with `V ⊗ W`. -/
def repBimodTensorIso (V W : Action (FGModuleCat.{0} k) G) :
    (repBimodFunctor k G).obj V ⊗ (repBimodFunctor k G).obj W ≅
      (repBimodFunctor k G).obj (V ⊗ W) :=
  endIso (F := repBimodFun V ≫ repBimodFun W) (H := repBimodFun (V ⊗ W))
    { hom := ofModuleEndHom (repTensorIso V W).hom
      inv := ofModuleEndHom (repTensorIso V W).inv
      hom_inv_id := BimoduleFunctor.hom_ext
        (congrArg ModuleEnd.natTrans (repTensorIso V W).hom_inv_id)
      inv_hom_id := BimoduleFunctor.hom_ext
        (congrArg ModuleEnd.natTrans (repTensorIso V W).inv_hom_id) }

variable (k G)

/-- `V ↦ - ⊗ V` is monoidal into the category with `F ⊗ H = H ∘ F`. -/
instance repBimodFunctorMonoidal : (repBimodFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := repBimodUnitIso k G
      μIso := repBimodTensorIso
      μIso_hom_natural_left := fun f V' => BimoduleFunctor.hom_ext (natTrans_unmop_congr
        ((repCoreMonoidal k G).μIso_hom_natural_left f V'))
      μIso_hom_natural_right := fun V' f => BimoduleFunctor.hom_ext (natTrans_unmop_congr
        ((repCoreMonoidal k G).μIso_hom_natural_right V' f))
      associativity := fun V W Z => BimoduleFunctor.hom_ext
        (natTrans_unmop_congr ((repCoreMonoidal k G).associativity V W Z))
      left_unitality := fun V => BimoduleFunctor.hom_ext (by
        ext m : 2
        have h := congrArg (fun t => t.app m)
          (natTrans_unmop_congr ((repCoreMonoidal k G).left_unitality V))
        exact h)
      right_unitality := fun V => BimoduleFunctor.hom_ext
        (natTrans_unmop_congr ((repCoreMonoidal k G).right_unitality V)) }

end VecG

end TensorCat
