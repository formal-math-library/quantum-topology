/-
The Eilenberg–Watts theorem for finite-dimensional right modules.
-/
import Canon.Lemmas.Morita.RightModule
import Canon.Lemmas.TensorCat.Finite.Morita

/-!
# The Eilenberg–Watts theorem

Let `A` and `B` be finite-dimensional algebras over a field. A right exact linear functor `F`
from the finite-dimensional right `A`-modules to the finite-dimensional right `B`-modules is
`N ↦ N ⊗_A M` for the bimodule `M = F A`, on which `A` acts from the left through its left
multiplications of itself.

## Main results

* `Morita.FinAlg.exists_iso_postcomp`.
-/

noncomputable section

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita.FinAlg

variable {k : Type u} [Field k] {A B : FinAlg k}

/-- The regular right module. -/
abbrev regularRightModule (A : FinAlg k) : RightMod A :=
  ⟨BimoduleCat.of
    { lsmul := Algebra.lsmul k k A.toAlg2.carrier
      rsmul := (Bimodule.regular k A.toAlg2.carrier).rsmul
      lsmul_rsmul := fun c _ _ => (LinearMap.map_smul _ c _).symm }, A.finite⟩

/-- The map out of the regular right module that takes `1` to `n`. -/
def fromRegular (N : RightMod A) (n : N.obj.carrier) : regularRightModule A ⟶ N :=
  ObjectProperty.homMk (BimoduleCat.Hom.mk'
    ((N.obj.str.rsmul.toLinearMap.comp (opLinearEquiv k).toLinearMap).flip n)
    ⟨fun c x => (LinearMap.map_smul _ c x).trans (lsmul_unit N c _).symm, fun b x => by
      show N.obj.str.rsmul (op (x * b.unop)) n = N.obj.str.rsmul b (N.obj.str.rsmul (op x) n)
      rw [op_mul, op_unop, map_mul, Module.End.mul_apply]⟩)

/-- The map that takes `1` to an element is natural in the module. -/
theorem fromRegular_comp {N N' : RightMod A} (g : N ⟶ N') (n : N.obj.carrier) :
    fromRegular N n ≫ g = fromRegular N' (g.hom n) :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun a => g.hom.2.2 (op a) n))

/-- The map that takes `1` to `1` is the identity. -/
theorem fromRegular_one : fromRegular (regularRightModule A) (1 : A.toAlg2.carrier) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun a => one_mul a))

/-- The map that takes `1` to a product is a composite. -/
theorem fromRegular_mul (a b : A.toAlg2.carrier) :
    fromRegular (regularRightModule A) (a * b : A.toAlg2.carrier) =
      fromRegular (regularRightModule A) b ≫ fromRegular (regularRightModule A) a :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x => mul_assoc a b x))

/-- The map that takes `1` to a multiple of an element factors through the multiplication. -/
theorem fromRegular_rsmul (N : RightMod A) (a : A.toAlg2.carrier) (n : N.obj.carrier) :
    fromRegular N (N.obj.str.rsmul (op a) n) =
      fromRegular (regularRightModule A) a ≫ fromRegular N n :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x => by
    show N.obj.str.rsmul (op x) (N.obj.str.rsmul (op a) n) = N.obj.str.rsmul (op (a * x)) n
    rw [op_mul, map_mul, Module.End.mul_apply]))

/-- The map that takes `1` to an element is additive in it. -/
theorem fromRegular_add (N : RightMod A) (n n' : N.obj.carrier) :
    fromRegular N (n + n') = fromRegular N n + fromRegular N n' :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x => (N.obj.str.rsmul
      (op x)).map_add n n'))

/-- The map that takes `1` to an element is linear in it. -/
theorem fromRegular_smul (N : RightMod A) (c : k) (n : N.obj.carrier) :
    fromRegular N (c • n) = c • fromRegular N n :=
  ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x => (N.obj.str.rsmul
      (op x)).map_smul c n))

variable (F : RightMod A ⥤ RightMod B) [F.Additive] [F.Linear k]

/-- The value of a linear functor on maps out of the regular module, linear in the image of
`1`. -/
def mapFromRegular (N : RightMod A) :
    N.obj.carrier →ₗ[k] (F.obj (regularRightModule A)).obj.carrier →ₗ[k]
      (F.obj N).obj.carrier where
  toFun n := (F.map (fromRegular N n)).hom.toLinearMap
  map_add' n n' := by rw [fromRegular_add, F.map_add]; rfl
  map_smul' c n := by rw [fromRegular_smul, F.map_smul]; rfl

/-- The value of the functor on the map that takes `1` to an element, applied to a vector. -/
theorem mapFromRegular_apply (N : RightMod A) (n : N.obj.carrier)
    (x : (F.obj (regularRightModule A)).obj.carrier) :
    mapFromRegular F N n x = (F.map (fromRegular N n)).hom x :=
  rfl

/-- The bimodule of a linear functor: its value at the regular module. -/
def watts : A ⟶ B :=
  ⟨BimoduleCat.of
    { lsmul := AlgHom.ofLinearMap (mapFromRegular F (regularRightModule A))
        (LinearMap.ext fun x => by
          rw [mapFromRegular_apply, fromRegular_one, F.map_id]
          rfl)
        (fun a b => LinearMap.ext fun x => by
          rw [mapFromRegular_apply, fromRegular_mul, F.map_comp]
          rfl)
      rsmul := (F.obj (regularRightModule A)).obj.str.rsmul
      lsmul_rsmul := fun a b x => (F.map (fromRegular (regularRightModule A) a)).hom.2.2 b x },
    (F.obj (regularRightModule A)).property⟩

/-- The map `n ⊗ x ↦ F (1 ↦ n) x`. -/
def wattsMap : postcomp (watts F) ⟶ F where
  app N := ObjectProperty.homMk (BimoduleCat.Hom.mk'
    (Bimodule.Tensor.lift (mapFromRegular F N) fun a n x => by
      show (F.map (fromRegular N (N.obj.str.rsmul (op a) n))).hom x =
        (F.map (fromRegular N n)).hom ((F.map (fromRegular (regularRightModule A) a)).hom x)
      rw [fromRegular_rsmul, F.map_comp]
      rfl)
    ⟨fun c z => by
        rw [lsmul_unit, lsmul_unit]
        exact map_smul _ c z,
      fun b z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => erw [map_zero, map_zero]
        | tmul n x => exact (F.map (fromRegular N n)).hom.2.2 b x
        | add z w hz hw =>
          erw [map_add, map_add, hz, hw]
          exact ((F.obj N).obj.str.rsmul b).map_add _ _ |>.symm.trans
            (congrArg _ (map_add _ z w).symm)⟩)
  naturality N N' g := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (Bimodule.Tensor.ext
    (LinearMap.ext₂ fun n x => by
      show (F.map (fromRegular N' (g.hom n))).hom x =
        (F.map g).hom ((F.map (fromRegular N n)).hom x)
      rw [← fromRegular_comp, F.map_comp]
      rfl)))

/-- The comparison map is an isomorphism at the regular module. -/
theorem isIso_wattsMap_app_regular : IsIso ((wattsMap F).app (regularRightModule A)) := by
  let e : (postcomp (watts F)).obj (regularRightModule A) ≅ F.obj (regularRightModule A) :=
    ObjectProperty.isoMk _ (BimoduleCat.isoMk (Bimodule.Tensor.lid (watts F).obj.str)
      ⟨fun c z => by
          rw [lsmul_unit, lsmul_unit]
          exact map_smul _ c z,
        (Bimodule.Tensor.lid_isHom (watts F).obj.str).2⟩)
  have : (wattsMap F).app (regularRightModule A) = e.hom :=
    ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (Bimodule.Tensor.ext
      (LinearMap.ext₂ fun _ _ => rfl)))
  rw [this]
  infer_instance

/-- The opposite algebra as a right module is the regular one. -/
def fromModuleRegularIso (A : FinAlg k) :
    (fromModuleFunctor A).obj (FGModuleCat.of (A.toAlg2.carrier)ᵐᵒᵖ (A.toAlg2.carrier)ᵐᵒᵖ) ≅
      regularRightModule A :=
  let e : ((fromModuleFunctor A).obj
      (FGModuleCat.of (A.toAlg2.carrier)ᵐᵒᵖ (A.toAlg2.carrier)ᵐᵒᵖ)).obj.carrier ≃ₗ[k]
        A.toAlg2.carrier :=
    { toFun := fun x => MulOpposite.unop x
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c (x : (A.toAlg2.carrier)ᵐᵒᵖ) =>
        (congrArg MulOpposite.unop (Algebra.smul_def c x).symm).trans (unop_smul c x) }
  ObjectProperty.isoMk _ (BimoduleCat.isoMk e
    ⟨fun c x => e.map_smul c x, fun b (x : (A.toAlg2.carrier)ᵐᵒᵖ) => unop_mul b x⟩)

/-- **Eilenberg–Watts.** A right exact linear functor between categories of finite-dimensional
right modules is the relative tensor product with a finite-dimensional bimodule. -/
theorem exists_iso_postcomp (F : RightMod A ⥤ RightMod B)
    (hF : TensorCat.IsRightExactLinear k F) : ∃ M : A ⟶ B, Nonempty (postcomp M ≅ F) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  refine ⟨watts F, ⟨?_⟩⟩
  obtain ⟨hM₁, -, hM₃⟩ := isRightExactLinear_postcomp (watts F)
  let E := fromModuleFunctor A
  have : E.IsEquivalence := isEquivalence_fromModuleFunctor A
  have : E.Additive :=
    ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
  have : Module.Finite k A.toAlg2.carrier := A.finite
  have : IsNoetherianRing (A.toAlg2.carrier)ᵐᵒᵖ := IsNoetherianRing.of_finite k _
  have : Limits.PreservesFiniteColimits (E ⋙ postcomp (watts F)) :=
    Limits.comp_preservesFiniteColimits _ _
  have : Limits.PreservesFiniteColimits (E ⋙ F) := Limits.comp_preservesFiniteColimits _ _
  have : IsIso ((Functor.whiskerLeft E (wattsMap F)).app
      (FGModuleCat.of (A.toAlg2.carrier)ᵐᵒᵖ (A.toAlg2.carrier)ᵐᵒᵖ)) :=
    (NatTrans.isIso_app_iff_of_iso (wattsMap F) (fromModuleRegularIso A)).2
      (isIso_wattsMap_app_regular F)
  have := TensorCat.FiniteModules.isIso_of_isIso_app_ring (Functor.whiskerLeft E (wattsMap F))
  have : ∀ N, IsIso ((wattsMap F).app N) := fun N =>
    (NatTrans.isIso_app_iff_of_iso (wattsMap F) (E.objObjPreimageIso N)).1
      (inferInstanceAs (IsIso ((Functor.whiskerLeft E (wattsMap F)).app (E.objPreimage N))))
  exact NatIso.ofComponents (fun N => asIso ((wattsMap F).app N))
    fun f => (wattsMap F).naturality f

end Morita.FinAlg

end
