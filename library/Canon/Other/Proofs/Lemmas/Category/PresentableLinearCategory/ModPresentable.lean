import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.Lemmas.Category.Monad.AlgebraAction
import Canon.Other.Proofs.Lemmas.Category.Monad.Presentable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monad.Limits

/-!
# The presentable category of modules over an algebra

The modules over an algebra in a linear monoidal category whose tensor product is cocontinuous,
realised as the algebras over the monad of tensoring with it, form a presentable linear category.
The category acts on them from the right, linearly and cocontinuously in each variable.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 4.

## Main definitions

* `Canon.modPresentable`, `Canon.modPresentableEquiv`: the category and its comparison with `Mod`.
* `Canon.freeModule`, `Canon.freeModuleAdjunction`: free modules.
* `Canon.moduleRightAction`: the action from the right.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open scoped ModObj

noncomputable section

namespace Canon

universe w v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The algebras over the monad of tensoring with an algebra are its modules. -/
@[simps]
def algebraToMod : (actionMonad a A).Algebra ⥤ Mod A a.X where
  obj M :=
    { X := M.A
      mod :=
        { smul := moduleAct M
          one_smul := moduleAct_one M
          mul_smul := moduleAct_mul M } }
  map {M N} f := Mod.Hom.mk' f.f (moduleAct_comm f).symm

/-- A module as an algebra over the monad of tensoring with the algebra. -/
@[simps]
def modToAlgebra : Mod A a.X ⥤ (actionMonad a A).Algebra where
  obj M :=
    { A := M.X
      a := γ[a.X, M.X]
      unit := by
        show ((λ_ M.X).inv ≫ η[a.X] ▷ M.X) ≫ γ[a.X, M.X] = 𝟙 M.X
        rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      assoc := by
        show ((α_ a.X a.X M.X).inv ≫ μ[a.X] ▷ M.X) ≫ γ[a.X, M.X] =
          a.X ◁ γ[a.X, M.X] ≫ γ[a.X, M.X]
        rw [Category.assoc, ← ModObj.mul_smul_self_flip] }
  map {M N} f :=
    { f := f.hom
      h := (IsModHom.smul_hom (A := a.X) (f := f.hom)).symm }

/-- The modules over an algebra are the algebras over the monad of tensoring with it. -/
def algebraEquivMod : (actionMonad a A).Algebra ≌ Mod A a.X where
  functor := algebraToMod a
  inverse := modToAlgebra a
  unitIso := NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl _) (by
    show a.X ◁ 𝟙 M.A ≫ moduleAct M = moduleAct M ≫ 𝟙 M.A
    simp)) fun f => Monad.Algebra.Hom.ext ((Category.comp_id f.f).trans (Category.id_comp f.f).symm)
  counitIso := NatIso.ofComponents (fun M =>
    { hom := Mod.Hom.mk' (𝟙 M.X) (by
        show γ[a.X, M.X] ≫ 𝟙 M.X = a.X ◁ 𝟙 M.X ≫ γ[a.X, M.X]
        simp)
      inv := Mod.Hom.mk' (𝟙 M.X) (by
        show γ[a.X, M.X] ≫ 𝟙 M.X = a.X ◁ 𝟙 M.X ≫ γ[a.X, M.X]
        simp)
      hom_inv_id := Mod.hom_ext _ _ (Category.id_comp _)
      inv_hom_id := Mod.hom_ext _ _ (Category.id_comp _) })
    fun f => Mod.hom_ext _ _ ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  functor_unitIso_comp M := Mod.hom_ext _ _ (Category.id_comp _)

/-- The free modules over an algebra. -/
def freeModule : A ⥤ (actionMonad a A).Algebra :=
  (actionMonad a A).free

/-- Free modules are left adjoint to forgetting the action. -/
def freeModuleAdjunction : freeModule a ⊣ (actionMonad a A).forget :=
  (actionMonad a A).adj

/-- A module tensored from the right with an object. -/
@[simps A a]
def tensorModule (M : (actionMonad a A).Algebra) (c : A) : (actionMonad a A).Algebra where
  A := M.A ⊗ c
  a := (α_ a.X M.A c).inv ≫ moduleAct M ▷ c
  unit := by
    show ((λ_ (M.A ⊗ c)).inv ≫ η[a.X] ▷ (M.A ⊗ c)) ≫ (α_ a.X M.A c).inv ≫ moduleAct M ▷ c = 𝟙 _
    rw [Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight]
    erw [moduleAct_one M]
    simp
  assoc := by
    show ((α_ a.X a.X (M.A ⊗ c)).inv ≫ μ[a.X] ▷ (M.A ⊗ c)) ≫
        (α_ a.X M.A c).inv ≫ moduleAct M ▷ c =
      a.X ◁ ((α_ a.X M.A c).inv ≫ moduleAct M ▷ c) ≫ (α_ a.X M.A c).inv ≫ moduleAct M ▷ c
    rw [Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight]
    erw [moduleAct_mul M]
    simp

/-- The right action on modules. -/
@[simps obj_obj obj_map map_app]
def moduleRightAction : A ⥤ (actionMonad a A).Algebra ⥤ (actionMonad a A).Algebra where
  obj c :=
    { obj := fun M => tensorModule a M c
      map := fun {M N} f =>
        { f := f.f ▷ c
          h := by
            show a.X ◁ (f.f ▷ c) ≫ (α_ a.X N.A c).inv ≫ moduleAct N ▷ c =
              ((α_ a.X M.A c).inv ≫ moduleAct M ▷ c) ≫ f.f ▷ c
            rw [associator_inv_naturality_middle_assoc, Category.assoc, ← comp_whiskerRight,
              ← comp_whiskerRight]
            exact congrArg (fun q => (α_ a.X M.A c).inv ≫ q ▷ c) (moduleAct_comm f) }
      map_id := fun M => Monad.Algebra.Hom.ext (id_whiskerRight _ _)
      map_comp := fun f g => Monad.Algebra.Hom.ext (comp_whiskerRight _ _ _) }
  map {c d} g :=
    { app := fun M =>
        { f := M.A ◁ g
          h := by
            show a.X ◁ M.A ◁ g ≫ (α_ a.X M.A d).inv ≫ moduleAct M ▷ d =
              ((α_ a.X M.A c).inv ≫ moduleAct M ▷ c) ≫ M.A ◁ g
            rw [associator_inv_naturality_right_assoc, Category.assoc]
            exact congrArg (_ ≫ ·) (whisker_exchange _ _) }
      naturality := fun M N f => Monad.Algebra.Hom.ext (whisker_exchange f.f g).symm }
  map_id c := NatTrans.ext (funext fun M => Monad.Algebra.Hom.ext (whiskerLeft_id _ _))
  map_comp g h := NatTrans.ext (funext fun M => Monad.Algebra.Hom.ext (whiskerLeft_comp _ _ _))

/-- Acting by one object and then by another is acting by their product, the first on the left. -/
def moduleRightActionTensorIso (c d : A) :
    (moduleRightAction a).obj c ⋙ (moduleRightAction a).obj d ≅
      (moduleRightAction a).obj (c ⊗ d) :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (α_ M.A c d) (by
      show a.X ◁ (α_ M.A c d).hom ≫ (α_ a.X M.A (c ⊗ d)).inv ≫ moduleAct M ▷ (c ⊗ d) =
        ((α_ a.X (M.A ⊗ c) d).inv ≫ ((α_ a.X M.A c).inv ≫ moduleAct M ▷ c) ▷ d) ≫
          (α_ M.A c d).hom
      simp))
    fun f => Monad.Algebra.Hom.ext (associator_naturality_left f.f c d)

/-- The unit acts trivially from the right. -/
def moduleRightActionUnitIso :
    (moduleRightAction a).obj (𝟙_ A) ≅ 𝟭 (actionMonad a A).Algebra :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (ρ_ M.A) (by
      show a.X ◁ (ρ_ M.A).hom ≫ moduleAct M =
        ((α_ a.X M.A (𝟙_ A)).inv ≫ moduleAct M ▷ 𝟙_ A) ≫ (ρ_ M.A).hom
      simp))
    fun f => Monad.Algebra.Hom.ext (rightUnitor_naturality f.f)

/-- A free module tensored from the right is free on the tensor product. -/
def freeModuleTensorIso (c : A) :
    freeModule a ⋙ (moduleRightAction a).obj c ≅ tensorRight c ⋙ freeModule a :=
  NatIso.ofComponents (fun x => Monad.Algebra.isoMk (α_ a.X x c) (by
      show a.X ◁ (α_ a.X x c).hom ≫ (α_ a.X a.X (x ⊗ c)).inv ≫ μ[a.X] ▷ (x ⊗ c) =
        ((α_ a.X (a.X ⊗ x) c).inv ≫ ((α_ a.X a.X x).inv ≫ μ[a.X] ▷ x) ▷ c) ≫ (α_ a.X x c).hom
      simp))
    fun f => Monad.Algebra.Hom.ext (associator_naturality_middle a.X f c)

section linear

variable {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A]

instance : (actionMonad a A : A ⥤ A).Additive :=
  inferInstanceAs (tensorLeft a.X).Additive

instance : (actionMonad a A : A ⥤ A).Linear k :=
  inferInstanceAs ((tensorLeft a.X).Linear k)

instance : Linear k (actionMonad a A).Algebra :=
  InternalEnd.algebraLinear k (actionMonad a A)

instance : (freeModule a).Additive where
  map_add {_ _ f g} := Monad.Algebra.Hom.ext ((tensorLeft a.X).map_add (f := f) (g := g))

instance : (freeModule a).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext ((tensorLeft a.X).map_smul r f)

variable [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

instance : PreservesColimitsOfSize.{v, v} (actionMonad a A : A ⥤ A) :=
  inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft a.X))

variable [IsLocallyPresentable.{v} A]

instance : IsLocallyPresentable.{v} (actionMonad a A).Algebra :=
  isLocallyPresentable_algebra _

variable (k) in
/-- The modules over an algebra as a presentable linear category. -/
abbrev modPresentable : PresentableLinearCategory.{w, v, max u v} k where
  carrier := (actionMonad a A).Algebra

variable (k) in
/-- The presentable category of modules is that of module objects. -/
def modPresentableEquiv : (modPresentable a k).carrier ≌ Mod A a.X :=
  algebraEquivMod a

instance : HasColimitsOfSize.{v, v} (actionMonad a A).Algebra := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} A
  exact hasColimits_of_hasColimits_createsColimits (actionMonad a A).forget

instance : PreservesColimitsOfSize.{v, v} (actionMonad a A).forget := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} A
  infer_instance

variable [BraidedCategory A]

/-- The right action on modules is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_moduleRightAction :
    IsCocontinuousBilinear k (moduleRightAction a) := by
  refine ⟨fun c => ?_, fun M => ?_⟩
  · have : PreservesColimitsOfSize.{v, v} (tensorRight c) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c)
    have : PreservesColimitsOfSize.{v, v}
        ((moduleRightAction a).obj c ⋙ (actionMonad a A).forget) :=
      inferInstanceAs
        (PreservesColimitsOfSize.{v, v} ((actionMonad a A).forget ⋙ tensorRight c))
    exact ⟨⟨fun {M N f g} => Monad.Algebra.Hom.ext ((tensorRight c).map_add)⟩,
      ⟨fun {M N} f r => Monad.Algebra.Hom.ext ((tensorRight c).map_smul r f.f)⟩,
      preservesColimits_of_reflects_of_preserves _ (actionMonad a A).forget⟩
  · have : PreservesColimitsOfSize.{v, v}
        ((moduleRightAction a).flip.obj M ⋙ (actionMonad a A).forget) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft M.A))
    exact ⟨⟨fun {c d f g} => Monad.Algebra.Hom.ext ((tensorLeft M.A).map_add)⟩,
      ⟨fun {c d} f r => Monad.Algebra.Hom.ext ((tensorLeft M.A).map_smul r f)⟩,
      preservesColimits_of_reflects_of_preserves _ (actionMonad a A).forget⟩

end linear

end Canon

end
