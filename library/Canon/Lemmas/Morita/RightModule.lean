/-
Finite-dimensional right modules, as bimodules from the field.
-/
import Canon.Lemmas.Morita.Alg2
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Morita.FinDim
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite-dimensional right modules

For a finite-dimensional algebra `A` over a field `k` the bimodules from `k` to `A` of finite
dimension are the finitely generated modules over the opposite algebra, so they form a finite
linear category; and tensoring over `A` with a finite-dimensional bimodule `M` from `A` to `B` is
left adjoint to the maps out of `M`, so it is right exact and linear.

## Main results

* `Morita.FinAlg.isFiniteAbelian_rightMod`.
* `Morita.FinAlg.isRightExactLinear_postcomp`.
-/

noncomputable section

universe u

open CategoryTheory Bicategory MulOpposite ModuleCat

namespace Morita.FinAlg

variable {k : Type u} [Field k] {A B : FinAlg k}

/-- A finitely generated module over the opposite algebra, as a bimodule from the field. -/
def fromModule (X : FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ) :
    BimoduleCat k k A.toAlg2.carrier :=
  BimoduleCat.of
    { lsmul := Algebra.lsmul k k X
      rsmul := Algebra.lsmul k k X
      lsmul_rsmul := fun c b x => smul_comm c b x }

/-- The finitely generated modules over the opposite algebra are right modules of finite
dimension. -/
def fromModuleFunctor (A : FinAlg k) :
    FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ ⥤ RightMod A where
  obj X := ⟨fromModule X, TensorCat.FiniteModules.finite_of_fgModuleCat k (A.toAlg2.carrier)ᵐᵒᵖ X⟩
  map f := ObjectProperty.homMk (BimoduleCat.Hom.mk' (f.hom.hom.restrictScalars k)
    ⟨fun c x => (f.hom.hom.restrictScalars k).map_smul c x, fun b x => f.hom.hom.map_smul b x⟩)

/-- The field acts on the left of a right module by scalars. -/
theorem lsmul_unit (N : RightMod A) (c : k) (x : N.obj.carrier) :
    N.obj.str.lsmul c x = c • x :=
  LinearMap.congr_fun (N.obj.str.lsmul.commutes c) x

/-- The comparison with modules over the opposite algebra is an equivalence. -/
theorem isEquivalence_fromModuleFunctor (A : FinAlg k) :
    (fromModuleFunctor A).IsEquivalence where
  faithful :=
    ⟨fun {X Y f g} h => by
      ext x
      exact congrArg (fun φ : (fromModuleFunctor A).obj X ⟶ (fromModuleFunctor A).obj Y =>
        φ.hom x) h⟩
  full :=
    ⟨fun {X Y} φ => ⟨FGModuleCat.ofHom
      { toFun := fun x => φ.hom x
        map_add' := fun x y => φ.hom.toLinearMap.map_add x y
        map_smul' := fun b x => φ.hom.2.2 b x },
      ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩⟩
  essSurj :=
    ⟨fun N => by
      let _ : Module (A.toAlg2.carrier)ᵐᵒᵖ N.obj.carrier :=
        Module.compHom _ N.obj.str.rsmul.toRingHom
      have : IsScalarTower k (A.toAlg2.carrier)ᵐᵒᵖ N.obj.carrier :=
        ⟨fun c b x => LinearMap.congr_fun (map_smul N.obj.str.rsmul c b) x⟩
      have hN : Module.Finite k N.obj.carrier := N.property
      have : Module.Finite (A.toAlg2.carrier)ᵐᵒᵖ N.obj.carrier :=
        Module.Finite.of_restrictScalars_finite k _ _
      let X : FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ :=
        FGModuleCat.of _ N.obj.carrier
      have hc : ∀ (c : k) (x : N.obj.carrier),
          (algebraMap k (A.toAlg2.carrier)ᵐᵒᵖ c) • x = c • x := fun c x =>
        LinearMap.congr_fun (N.obj.str.rsmul.commutes c) x
      let e : (fromModule X).carrier ≃ₗ[k] N.obj.carrier :=
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun c x => hc c x }
      exact ⟨X, ⟨ObjectProperty.isoMk _ (BimoduleCat.isoMk e
        ⟨fun c x => (hc c x).trans (lsmul_unit N c x).symm, fun _ _ => rfl⟩)⟩⟩⟩

/-- The category of finite-dimensional right modules over a finite-dimensional algebra is a
finite linear abelian category. -/
theorem isFiniteAbelian_rightMod (A : FinAlg k) : TensorCat.IsFiniteAbelian k (RightMod A) := by
  have := isEquivalence_fromModuleFunctor A
  have := TensorCat.FiniteModules.isFiniteAbelian.{u} k (A.toAlg2.carrier)ᵐᵒᵖ
  let e := (fromModuleFunctor A).asEquivalence
  have : e.functor.Additive :=
    ⟨fun {X Y f g} => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
  have : e.functor.Linear k :=
    ⟨fun {X Y} f r => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
  exact TensorCat.IsFiniteAbelian.of_equivalence k e

/-- Composition with a bimodule `M`, the functor `N ↦ N ⊗_A M` on right modules. -/
abbrev postcomp (M : A ⟶ B) : RightMod A ⥤ RightMod B :=
  (Bicategory.postcomposing (unit k) A B).obj M

/-- Composition with a bimodule is additive. -/
theorem additive_postcomp (M : A ⟶ B) : (postcomp M).Additive :=
  ⟨fun {_ N' f g} => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext
    (Bimodule.Tensor.ext (LinearMap.ext₂ fun x y => by
      exact LinearMap.congr_fun ((Bimodule.tmul N'.obj.str M.obj.str).map_add (f.hom x) (g.hom x))
        y)))⟩

/-- Composition with a bimodule is linear. -/
theorem linear_postcomp (M : A ⟶ B) : (postcomp M).Linear k :=
  ⟨fun {N N'} f r => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext
    (Bimodule.Tensor.ext (LinearMap.ext₂ fun x y => by
      exact LinearMap.congr_fun ((Bimodule.tmul N'.obj.str M.obj.str).map_smul r (f.hom x)) y)))⟩

/-- The maps of right `B`-modules out of a bimodule, inside all linear maps. -/
def homOutSubmodule (M : A ⟶ B) (P : RightMod B) :
    Submodule k (M.obj.carrier →ₗ[k] P.obj.carrier) where
  carrier := {f | ∀ b x, f (M.obj.str.rsmul b x) = P.obj.str.rsmul b (f x)}
  zero_mem' := fun b x => by simp
  add_mem' hf hg b x := by simp [hf b x, hg b x]
  smul_mem' c f hf b x := by simp [hf b x]

/-- The maps of right `B`-modules out of a bimodule, as a right `A`-module. -/
def homOut (M : A ⟶ B) (P : RightMod B) : RightMod A :=
  ⟨BimoduleCat.of
    { lsmul := Algebra.lsmul k k (homOutSubmodule M P)
      rsmul :=
        AlgHom.ofLinearMap
          { toFun := fun a =>
              { toFun := fun f => ⟨f.1 ∘ₗ M.obj.str.lsmul a.unop, fun b x => by
                  simp only [LinearMap.comp_apply, M.obj.str.lsmul_rsmul]
                  exact f.2 b _⟩
                map_add' := fun _ _ => Subtype.ext (LinearMap.add_comp _ _ _)
                map_smul' := fun _ _ => Subtype.ext (LinearMap.smul_comp _ _ _) }
            map_add' := fun a a' => LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by
              simp)
            map_smul' := fun c a => LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by
              simp) }
          (LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by simp))
          (fun a a' => LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by simp))
      lsmul_rsmul := fun c a f => ((_ : Module.End k (homOutSubmodule M P)).map_smul c f).symm },
    by
      have hM : Module.Finite k M.obj.carrier := M.property
      have hP : Module.Finite k P.obj.carrier := P.property
      exact Module.Finite.of_injective (homOutSubmodule M P).subtype Subtype.val_injective⟩

/-- Maps out of a relative tensor product are balanced families of maps out of the bimodule. -/
def tensorHomEquiv (M : A ⟶ B) (N : RightMod A) (P : RightMod B) :
    ((postcomp M).obj N ⟶ P) ≃ (N ⟶ homOut M P) where
  toFun φ := ObjectProperty.homMk (BimoduleCat.Hom.mk'
    { toFun := fun x => ⟨φ.hom.toLinearMap ∘ₗ Bimodule.tmul N.obj.str M.obj.str x, fun b y =>
        φ.hom.2.2 b (Bimodule.tmul N.obj.str M.obj.str x y)⟩
      map_add' := fun x y => Subtype.ext (LinearMap.ext fun z => by
        simp only [map_add]
        exact φ.hom.toLinearMap.map_add _ _)
      map_smul' := fun c x => Subtype.ext (LinearMap.ext fun z => by
        simp only [map_smul]
        exact φ.hom.toLinearMap.map_smul c _) }
    ⟨fun c x => Subtype.ext (LinearMap.ext fun z => by
        change φ.hom _ = c • φ.hom _
        rw [lsmul_unit, map_smul]
        exact φ.hom.toLinearMap.map_smul c _),
      fun a x => Subtype.ext (LinearMap.ext fun z => by
        exact congrArg φ.hom (Bimodule.tmul_rsmul a.unop x z))⟩)
  invFun ψ := ObjectProperty.homMk (BimoduleCat.Hom.mk'
    (Bimodule.Tensor.lift ((homOutSubmodule M P).subtype ∘ₗ ψ.hom.toLinearMap) fun a x y =>
      LinearMap.congr_fun (congrArg Subtype.val (ψ.hom.2.2 (op a) x)) y)
    ⟨fun c z => by
        rw [lsmul_unit, lsmul_unit]
        exact map_smul _ c z,
      fun b z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => erw [map_zero, map_zero]
        | tmul x y => exact (ψ.hom x).2 b y
        | add z w hz hw =>
          erw [map_add, map_add, hz, hw]
          exact ((P.obj.str.rsmul b).map_add _ _).symm.trans (congrArg _ (map_add _ z w).symm)⟩)
  left_inv φ := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (Bimodule.Tensor.ext
    (LinearMap.ext₂ fun x y => rfl)))
  right_inv ψ := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.ext fun y => rfl)))

/-- The maps out of a bimodule, as a functor of the module that they go to. -/
def homOutFunctor (M : A ⟶ B) : RightMod B ⥤ RightMod A where
  obj := homOut M
  map {P Q} g := tensorHomEquiv M _ Q ((tensorHomEquiv M _ P).symm (𝟙 _) ≫ g)
  map_id P := by simp
  map_comp {P Q R} g h := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x =>
    Subtype.ext (LinearMap.ext fun y => rfl)))

/-- Composition with a bimodule is left adjoint to the maps out of it. -/
def postcompAdjunction (M : A ⟶ B) : postcomp M ⊣ homOutFunctor M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorHomEquiv M
      homEquiv_naturality_left_symm := fun _ _ => ObjectProperty.hom_ext _
        (BimoduleCat.Hom.ext (Bimodule.Tensor.ext (LinearMap.ext₂ fun _ _ => rfl)))
      homEquiv_naturality_right := fun _ _ => ObjectProperty.hom_ext _
        (BimoduleCat.Hom.ext (LinearMap.ext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl))) }

/-- Composition with a finite-dimensional bimodule is right exact and linear. -/
theorem isRightExactLinear_postcomp (M : A ⟶ B) :
    TensorCat.IsRightExactLinear k (postcomp M) := by
  have := (postcompAdjunction M).leftAdjoint_preservesColimits
  exact ⟨additive_postcomp M, linear_postcomp M, inferInstance⟩

end Morita.FinAlg

end
