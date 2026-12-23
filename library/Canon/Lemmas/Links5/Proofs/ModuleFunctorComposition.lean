/-
Composition and evaluation of cocontinuous module functors agree with those of the proofs, as
balanced functors of bimodule categories.
-/
import Canon.Lemmas.Links5.Proofs.ModuleFunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Published5.CocontinuousModuleFunctor.Evaluation

/-!
# Composition and evaluation of module functors

Composition `Published5.CocontinuousModuleFunctor.compBalanced` and evaluation
`Published5.CocontinuousModuleFunctor.evalBimoduleBalanced` are the balanced functors of the same
names in `Canon.CocontinuousModuleFunctor`, along the equivalences of `Links5.bimoduleToShrink`:
`compAgreement` and `evalAgreement` compare the values, the balancings and the isomorphisms for both
outer actions.
-/

open CategoryTheory Limits MonoidalCategory Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.OplaxLeftLinear

namespace Links5

section Agreement

open Functor.OplaxRightLinear

universe w v u u'

/-- A balanced functor `T : M × N → P` of bimodule categories in the sense of
`TensorCat.BalancedFunctor` agrees with a balanced functor `T'` in the sense of
`Canon.BimoduleBalancedFunctor` along functors `Φ`, `Ψ` and `Θ` that respect the actions: natural
isomorphisms `Θ (T (m, n)) ≅ T' (Φ m, Ψ n)` commute with the balancings and with the comparisons of
the outer actions. -/
structure BalancedAgreement {k : Type w} [Field k]
    {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
    [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    {M N P : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
    [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
    [Category.{v} P] [Preadditive P] [Linear k P]
    [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
    {M' N' P' : Type u'} [Category.{v} M'] [Preadditive M'] [Linear k M']
    [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [Canon.BimoduleCategory k A B M']
    [Category.{v} N'] [Preadditive N'] [Linear k N']
    [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [Canon.BimoduleCategory k B C N']
    [Category.{v} P'] [Preadditive P'] [Linear k P']
    [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [Canon.BimoduleCategory k A C P']
    (T : (F : TensorCat.BalancedFunctor k B M N P) × F.BimoduleStructure A C)
    (T' : Canon.BimoduleBalancedFunctor k A B C M' N' P')
    (Φ : M ⥤ M') [Φ.LeftLinear A] [Φ.RightLinear B] (Ψ : N ⥤ N') [Ψ.LeftLinear B]
    [Ψ.RightLinear C] (Θ : P ⥤ P') [Θ.LeftLinear A] [Θ.RightLinear C] where
  /-- The isomorphisms. -/
  iso (m : M) (n : N) :
    Θ.obj ((T.1.functor.obj m).obj n) ≅ (T'.toFunctor.obj (Φ.obj m)).obj (Ψ.obj n)
  /-- They are natural in the object of `M`. -/
  naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    Θ.map ((T.1.functor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (T'.toFunctor.map (Φ.map f)).app (Ψ.obj n)
  /-- They are natural in the object of `N`. -/
  naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    Θ.map ((T.1.functor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (T'.toFunctor.obj (Φ.obj m)).map (Ψ.map g)
  /-- They commute with the balancings. -/
  balance (m : M) (b : B) (n : N) :
    Θ.map (T.1.balancing m b n).hom ≫ (iso m (b ⊙ₗ n)).hom ≫
        (T'.toFunctor.obj (Φ.obj m)).map (δₗ Ψ b n) =
      (iso (m ⊙ᵣ b) n).hom ≫ (T'.toFunctor.map (δᵣ Φ m b)).app (Ψ.obj n) ≫
        (T'.balance (Φ.obj m) b (Ψ.obj n)).hom
  /-- They commute with the comparisons of the outer left action. -/
  left (a : A) (m : M) (n : N) :
    letI := T.2.1.1 n
    Θ.map (δₗ (T.1.functor.flip.obj n) a m) ≫ δₗ Θ a ((T.1.functor.obj m).obj n) ≫
        a ⊴ₗ (iso m n).hom =
      (iso (a ⊙ₗ m) n).hom ≫ (T'.toFunctor.map (δₗ Φ a m)).app (Ψ.obj n) ≫
        (T'.leftIso a (Φ.obj m) (Ψ.obj n)).inv
  /-- They commute with the comparisons of the outer right action. -/
  right (m : M) (n : N) (c : C) :
    letI := T.2.1.2 m
    Θ.map (δᵣ (T.1.functor.obj m) n c) ≫ δᵣ Θ ((T.1.functor.obj m).obj n) c ≫
        (iso m n).hom ⊵ᵣ c =
      (iso m (n ⊙ᵣ c)).hom ≫ (T'.toFunctor.obj (Φ.obj m)).map (δᵣ Ψ n c) ≫
        (T'.rightIso (Φ.obj m) (Ψ.obj n) c).inv

end Agreement

universe u

variable {k : Type u} [Field k] {C D E : PrTensor.TensCat k}
  {M : PrTensor.BimodCatB C D} {N : PrTensor.BimodCatB C E}

attribute [local instance] Canon.shrinkHomsLeftAction Canon.shrinkHomsRightAction
  Canon.shrinkHomsRightActionStruct Canon.shrinkHomsLeftActionStruct

section Composition

variable {F : PrTensor.TensCat k} {P : PrTensor.BimodCatB C F}

/-- The two composites of module functors are equal. -/
theorem toOther_comp (X : Published5.CocontinuousModuleFunctor M N)
    (Y : Published5.CocontinuousModuleFunctor N P) :
    (toOther M P).obj (X.comp Y) =
      Canon.CocontinuousModuleFunctor.comp ((toOther M N).obj X) ((toOther N P).obj Y) :=
  rfl

/-- **The isomorphisms `(d ⊙ₗ X).comp Y ≅ d ⊙ₗ X.comp Y` agree**: the one of
`Canon.CocontinuousModuleFunctor` is the inverse. -/
theorem map_compLeftIso (d : D.carrier) (X : Published5.CocontinuousModuleFunctor M N)
    (Y : Published5.CocontinuousModuleFunctor N P) :
    (toOther M P).map (δₗ (Published5.CocontinuousModuleFunctor.postcompose M Y).functor d X) ≫
        (actionLeftIso d (X.comp Y)).hom =
      Canon.CocontinuousModuleFunctor.compMapLeft (actionLeftIso d X).hom ((toOther N P).obj Y) ≫
        (Canon.CocontinuousModuleFunctor.compLeftIso d ((toOther M N).obj X)
          ((toOther N P).obj Y)).inv :=
  Canon.CocontinuousModuleFunctor.hom_ext fun m => comp_eq_comp_of_id
    (a := Y.functor.obj (X.functor.obj (m ⊙ᵣ d)))
    (Published5.CocontinuousModuleFunctor.natTrans_leftActionCompIso_hom_app X Y d m) rfl
    (Y.functor.map_id _) rfl

/-- **The isomorphisms `(X ⊙ᵣ e).comp Y ≅ X.comp (e ⊙ₗ Y)` agree.** -/
theorem map_compBalanceIso (X : Published5.CocontinuousModuleFunctor M N) (e : E.carrier)
    (Y : Published5.CocontinuousModuleFunctor N P) :
    (toOther M P).map
          ((Published5.CocontinuousModuleFunctor.compBalancedFunctor M N P).balancing X e Y).hom ≫
        Canon.CocontinuousModuleFunctor.compMapRight ((toOther M N).obj X)
          (actionLeftIso e Y).hom =
      Canon.CocontinuousModuleFunctor.compMapLeft (actionRightIso X e).hom
          ((toOther N P).obj Y) ≫
        (Canon.CocontinuousModuleFunctor.compBalanceIso ((toOther M N).obj X) e
          ((toOther N P).obj Y)).hom :=
  Canon.CocontinuousModuleFunctor.hom_ext fun m => comp_eq_comp_of_id
    (a := Y.functor.obj (X.functor.obj m ⊙ᵣ e))
    (Published5.CocontinuousModuleFunctor.natTrans_rightActionCompIso_hom_app X Y e m) rfl
    (Y.functor.map_id _) rfl

attribute [local instance] leftLinearToShrink rightLinearToShrink

variable (M N P) in
/-- Composition of module functors as the balanced functor of `Canon.CocontinuousModuleFunctor`. -/
noncomputable abbrev compOther :
    Canon.BimoduleBalancedFunctor k D.carrier E.carrier F.carrier
      (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier))
      (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier N.carrier P.carrier))
      (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier P.carrier)) :=
  Canon.CocontinuousModuleFunctor.compBalanced k C.carrier D.carrier E.carrier F.carrier
    M.carrier N.carrier P.carrier

/-- The components of a morphism composed with a module functor that is applied afterwards. -/
theorem shrinkApp_compOther_map
    {X X' : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (f : X ⟶ X') (Y : Published5.CocontinuousModuleFunctor N P) (m : M.carrier) :
    shrinkApp (((compOther M N P).toFunctor.map f).app ((toShrink N P).obj Y)) m =
      Y.functor.map (shrinkApp f m) :=
  Canon.CocontinuousModuleFunctor.app_compShrink_map f ((toShrink N P).obj Y) m

/-- The components of a morphism composed with a module functor that is applied first. -/
theorem shrinkApp_compOther_obj_map (X : Published5.CocontinuousModuleFunctor M N)
    {Y Y' : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier N.carrier P.carrier)}
    (g : Y ⟶ Y') (m : M.carrier) :
    shrinkApp (((compOther M N P).toFunctor.obj ((toShrink M N).obj X)).map g) m =
      shrinkApp g (X.functor.obj m) :=
  Canon.CocontinuousModuleFunctor.app_compShrink_obj_map ((toShrink M N).obj X) g m

/-- The components of an identity. -/
theorem shrinkApp_id (X : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (𝟙 ((toShrink M N).obj X)) m = 𝟙 (X.functor.obj m) :=
  Canon.CocontinuousModuleFunctor.app_inverse_map_id ((toShrink M N).obj X) m

variable (M N P) in
/-- **Composition as a balanced functor of bimodule categories agrees** with the balanced functor
of `Canon.CocontinuousModuleFunctor`. -/
noncomputable def compAgreement :
    BalancedAgreement (Published5.CocontinuousModuleFunctor.compBalanced M N P) (compOther M N P)
      (toShrink M N) (toShrink N P) (toShrink M P) where
  iso X Y := Iso.refl ((toShrink M P).obj (X.comp Y))
  naturality_left f Y := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => ?_
    refine (shrinkApp_toShrink_map _ m).trans (Eq.trans ?_
      (shrinkApp_compOther_map ((toShrink M N).map f) Y m).symm)
    exact (Published5.CocontinuousModuleFunctor.natTrans_whiskerRight_app f Y m).trans
      (congrArg Y.functor.map (shrinkApp_toShrink_map f m).symm)
  naturality_right X _ _ g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => ?_
    refine (shrinkApp_toShrink_map _ m).trans (Eq.trans ?_
      (shrinkApp_compOther_obj_map X ((toShrink N P).map g) m).symm)
    exact (Published5.CocontinuousModuleFunctor.natTrans_whiskerLeft_app X g m).trans
      (shrinkApp_toShrink_map g (X.functor.obj m)).symm
  balance X e Y := Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp₃ _ _ _ m).trans (Eq.trans (comp₃_eq_comp₃_of_id
      (a := Y.functor.obj (X.functor.obj m ⊙ᵣ e))
      ((shrinkApp_toShrink_map _ m).trans
        (Published5.CocontinuousModuleFunctor.natTrans_rightActionCompIso_hom_app X Y e m))
      (shrinkApp_id (X.comp (e ⊙ₗ Y)) m)
      ((shrinkApp_compOther_obj_map X _ m).trans
        (shrinkApp_actionLeftIso e Y (X.functor.obj m)))
      (shrinkApp_id ((X ⊙ᵣ e).comp Y) m)
      ((shrinkApp_compOther_map _ Y m).trans
        ((congrArg Y.functor.map (shrinkApp_actionRightIso X e m)).trans (Y.functor.map_id _)))
      (Canon.CocontinuousModuleFunctor.app_compBalanceIso_hom ((toShrink M N).obj X) e
        ((toShrink N P).obj Y) m))
      (shrinkApp_comp₃ _ _ _ m).symm)
  left d X Y := Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp₃ _ _ _ m).trans (Eq.trans (comp₃_eq_comp₃_of_id
      (a := Y.functor.obj (X.functor.obj (m ⊙ᵣ d)))
      ((shrinkApp_toShrink_map _ m).trans
        (Published5.CocontinuousModuleFunctor.natTrans_leftActionCompIso_hom_app X Y d m))
      (shrinkApp_actionLeftIso d (X.comp Y) m)
      ((shrinkApp_leftHomRight d _ m).trans (shrinkApp_id (X.comp Y) (m ⊙ᵣ d)))
      (shrinkApp_id ((d ⊙ₗ X).comp Y) m)
      ((shrinkApp_compOther_map _ Y m).trans
        ((congrArg Y.functor.map (shrinkApp_actionLeftIso d X m)).trans (Y.functor.map_id _)))
      (congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
        (Canon.shrinkHoms_inverse_map_functor_map (Canon.CocontinuousModuleFunctor.compLeftIso d
          ((toOther M N).obj X) ((toOther N P).obj Y)).inv)))
      (shrinkApp_comp₃ _ _ _ m).symm)
  right X Y f := Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp₃ _ _ _ m).trans (Eq.trans (comp₃_eq_comp₃_of_id
      (a := Y.functor.obj (X.functor.obj m) ⊙ᵣ f)
      ((shrinkApp_toShrink_map _ m).trans
        (Published5.CocontinuousModuleFunctor.natTrans_compRightActionIso_hom_app X Y f m))
      (shrinkApp_actionRightIso (X.comp Y) f m)
      ((shrinkApp_rightHomLeft _ f m).trans ((congrArg (· ⊵ᵣ f)
        (shrinkApp_id (X.comp Y) m)).trans (MonoidalRightAction.id_actionHomLeft _ _)))
      (shrinkApp_id (X.comp (Y ⊙ᵣ f)) m)
      ((shrinkApp_compOther_obj_map X _ m).trans
        (shrinkApp_actionRightIso Y f (X.functor.obj m)))
      (congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
        (Canon.shrinkHoms_inverse_map_functor_map (Canon.CocontinuousModuleFunctor.compRightIso
          ((toOther M N).obj X) ((toOther N P).obj Y) f).inv)))
      (shrinkApp_comp₃ _ _ _ m).symm)

end Composition

section Evaluation

attribute [local instance] leftLinearToShrink rightLinearToShrink TensorCat.leftLinearId
  TensorCat.rightLinearId

variable (M N) in
/-- **Evaluation as a balanced functor of bimodule categories agrees** with the balanced functor
of `Canon.CocontinuousModuleFunctor`. -/
noncomputable def evalAgreement :
    BalancedAgreement (Published5.CocontinuousModuleFunctor.evalBimoduleBalanced M N)
      (Canon.CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier E.carrier
        M.carrier N.carrier)
      (𝟭 M.carrier) (toShrink M N) (𝟭 N.carrier) where
  iso m X := Iso.refl (X.functor.obj m)
  naturality_left f X := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right m _ _ g := (Category.comp_id _).trans
    ((Category.id_comp _).trans (shrinkApp_toShrink_map g m)).symm
  balance m d X := comp₃_eq_comp₃_of_id (a := X.functor.obj (m ⊙ᵣ d)) rfl rfl
    (shrinkApp_actionLeftIso d X m) rfl (X.functor.map_id _) rfl
  left c m X := by
    change δₗ X.functor c m ≫ 𝟙 (c ⊙ₗ X.functor.obj m) ≫ c ⊴ₗ 𝟙 (X.functor.obj m) =
      𝟙 (X.functor.obj (c ⊙ₗ m)) ≫ X.functor.map (𝟙 (c ⊙ₗ m)) ≫ δₗ X.functor c m
    simp
  right m X e := comp₃_eq_comp₃_of_id (a := X.functor.obj m ⊙ᵣ e) rfl rfl
    (MonoidalRightAction.id_actionHomLeft _ _) rfl (shrinkApp_actionRightIso X e m) rfl

end Evaluation

end Links5
