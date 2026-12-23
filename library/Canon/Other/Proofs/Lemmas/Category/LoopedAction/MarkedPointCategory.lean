import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointModules
import Canon.Other.Proofs.Lemmas.Category.Monad.Presentable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras

/-!
# The category at a marked point

The modules over an algebra `B` in a braided module category on which the pairs of dualizable
objects act by the loop form a reflective full subcategory, closed under colimits, of the modules.
When the dualizable objects are a small family up to isomorphism it is a presentable linear
category.

## Main definitions

* `Canon.LoopModule`: the category.
* `Canon.loopReflect`: the reflection of modules, left adjoint to the inclusion.
* `Canon.loopModuleCategory`: the category as a presentable linear category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe w v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

variable (M : Type u') [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {B : Mon A} (c : CoendCowedge A) (μ : c.pt ⟶ B.X)

/-- The modules on which the pairs act by the loop, as a category. -/
abbrev LoopModule := (loopModules M c μ).FullSubcategory

variable [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

instance loopModule_hasColimits : HasColimitsOfSize.{v, v} (LoopModule M c μ) where
  has_colimits_of_shape _ _ := inferInstance

instance loopModules_ι_preservesColimits :
    PreservesColimitsOfSize.{v, v} (loopModules M c μ).ι where
  preservesColimitsOfShape := inferInstance

variable {M c μ} (hA : RightDualFamily.{v} A)

/-- The reflection of a module. -/
def loopReflectObj (X : (actionMonad B M).Algebra) : LoopModule M c μ :=
  ⟨loopModuleQuotient c μ hA.obj X,
    loopModules_quotient hA.exists_iso⟩

/-- Maps out of the reflection are maps out of the module. -/
def loopReflectHomEquiv (X : (actionMonad B M).Algebra) (Y : LoopModule M c μ) :
    (loopReflectObj hA X ⟶ Y) ≃ (X ⟶ (loopModules M c μ).ι.obj Y) :=
  InducedCategory.homEquiv.trans (loopModuleHomEquiv c μ hA.obj X Y.property)

theorem loopReflectHomEquiv_naturality (X : (actionMonad B M).Algebra)
    (Y Y' : LoopModule M c μ) (g : Y ⟶ Y') (h : loopReflectObj hA X ⟶ Y) :
    loopReflectHomEquiv hA X Y' (h ≫ g) =
      loopReflectHomEquiv hA X Y h ≫ (loopModules M c μ).ι.map g :=
  show loopModuleπ c μ hA.obj X ≫ (h ≫ g).hom = _ from (Category.assoc _ _ _).symm

variable (M c μ) in
/-- The reflection of modules into those on which the pairs act by the loop. -/
def loopReflect : (actionMonad B M).Algebra ⥤ LoopModule M c μ :=
  Adjunction.leftAdjointOfEquiv (loopReflectHomEquiv hA) (loopReflectHomEquiv_naturality hA)

variable (M c μ) in
/-- The reflection is left adjoint to the inclusion. -/
def loopReflectAdjunction : loopReflect M c μ hA ⊣ (loopModules M c μ).ι :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The unit of the reflection is the projection to the quotient. -/
@[simp]
theorem loopReflectAdjunction_unit (X : (actionMonad B M).Algebra) :
    (loopReflectAdjunction M c μ hA).unit.app X = loopModuleπ c μ hA.obj X := by
  simp [loopReflectAdjunction, Adjunction.adjunctionOfEquivLeft, loopReflectHomEquiv,
    loopModuleHomEquiv, loopReflect, loopReflectObj]
  exact Category.comp_id (loopModuleπ c μ hA.obj X)

variable (M c μ)

include hA in
/-- The category is locally presentable. -/
theorem isLocallyPresentable_loopModule [IsLocallyPresentable.{v} M] :
    IsLocallyPresentable.{v} (LoopModule M c μ) := by
  have := isLocallyPresentable_algebra (actionMonad B M)
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (actionMonad B M).Algebra
  exact ⟨κ, inferInstance, (loopReflectAdjunction M c μ hA).isCardinalLocallyPresentable κ⟩

section Linear

variable (k : Type w) [CommRing k] [Preadditive M] [Linear k M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]

instance actionMonad_additive : (actionMonad B M : M ⥤ M).Additive :=
  inferInstanceAs (actionLeft M B.X).Additive

instance actionMonad_linear : (actionMonad B M : M ⥤ M).Linear k :=
  inferInstanceAs ((actionLeft M B.X).Linear k)

instance actionMonad_algebraLinear : Linear k (actionMonad B M).Algebra :=
  InternalEnd.algebraLinear k (actionMonad B M)

/-- The category as a presentable linear category. -/
def loopModuleCategory [IsLocallyPresentable.{v} M] :
    PresentableLinearCategory.{w, v, max u' v} k :=
  haveI := isLocallyPresentable_loopModule M c μ hA
  { carrier := LoopModule M c μ }

end Linear

end Canon

end
