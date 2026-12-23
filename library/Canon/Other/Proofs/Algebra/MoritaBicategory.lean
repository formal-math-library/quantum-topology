import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The Morita bicategory of algebras, bimodules and bimodule maps

For a commutative ring `k`, the objects of `Alg2 k` are `k`-algebras, a 1-morphism from `A` to `B`
is a `B`-`A`-bimodule, a 2-morphism is a bimodule map, and composition is the tensor product over
the algebra in the middle.

Bimodules are Mathlib's bimodule objects `Bimod` over monoid objects in `ModuleCat k`; the
bicategory is the 1-cell opposite of `Bimod.monBicategory`, so that algebras act on bimodules from
the side of their role as source or target. The actions are also given on elements
(`Alg2.lact`, `Alg2.ract`), with the pure tensors `Alg2.cmk` of a composite.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace Canon

universe u

/-- The objects of the Morita bicategory over `k`: algebras over `k`, in the universe of `k`.

-/
structure Alg2 (k : Type u) [CommRing k] where
  /-- The algebra of an object. -/
  of ::
  /-- The underlying type of an algebra. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra k carrier]

variable {k : Type u} [CommRing k]

instance : CoeSort (Alg2 k) (Type u) := ⟨Alg2.carrier⟩

instance Alg2.instRing (A : Alg2 k) : Ring A := A.ring

instance Alg2.instAlgebra (A : Alg2 k) : Algebra k A := A.algebra

/-- The monoid object of `k`-modules given by an algebra. -/
noncomputable def Alg2.mon (A : Alg2 k) : Mon (ModuleCat.{u} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)

namespace Alg2

/-- Tensoring with a module on the right preserves finite colimits of `k`-modules, as tensoring on
the left does. -/
lemma preservesColimits_tensorRight (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

attribute [local instance] preservesColimits_tensorRight

set_option maxHeartbeats 2000000 in
open Bimod in
/-- The Morita bicategory of `k`-algebras: a 1-morphism from `A` to `B` is a `B`-`A`-bimodule, a
2-morphism is a bimodule map, the composite of `f : A ⟶ B` and `g : B ⟶ C` is `g ⊗_B f`, and the
identity of `A` is `A` as a bimodule over itself.

-/
noncomputable instance bicategory : Bicategory.{u, u+1} (Alg2 k) where
  Hom A B := Bimod B.mon A.mon
  id A := regular A.mon
  comp f g := tensorBimod g f
  homCategory A B := inferInstanceAs (Category (Bimod B.mon A.mon))
  whiskerLeft f _ _ η := Bimod.whiskerRight η f
  whiskerRight η h := Bimod.whiskerLeft h η
  associator f g h := (associatorBimod h g f).symm
  leftUnitor f := rightUnitorBimod f
  rightUnitor f := leftUnitorBimod f
  whiskerLeft_id _ _ := id_whiskerRight_bimod
  whiskerLeft_comp f _ _ _ η θ := comp_whiskerRight_bimod η θ f
  id_whiskerLeft η := whiskerRight_id_bimod η
  comp_whiskerLeft f g _ _ η := whiskerRight_comp_bimod η g f
  id_whiskerRight _ _ := whiskerLeft_id_bimod
  comp_whiskerRight η θ i := whiskerLeft_comp_bimod i η θ
  whiskerRight_id η := id_whiskerLeft_bimod η
  whiskerRight_comp η g h := comp_whiskerLeft_bimod h g η
  whisker_assoc f _ _ η h := by
    rw [whisker_assoc_bimod h η f]; simp
  whisker_exchange η θ := (whisker_exchange_bimod θ η).symm
  pentagon f g h i := by
    have e₁ : Bimod.whiskerRight (associatorBimod i h g).inv f ≫
        Bimod.whiskerRight (associatorBimod i h g).hom f = 𝟙 _ := by
      rw [← comp_whiskerRight_bimod, Iso.inv_hom_id, id_whiskerRight_bimod]
    have e₂ : Bimod.whiskerLeft i (associatorBimod h g f).inv ≫
        Bimod.whiskerLeft i (associatorBimod h g f).hom = 𝟙 _ := by
      rw [← whiskerLeft_comp_bimod, Iso.inv_hom_id, whiskerLeft_id_bimod]
    apply (cancel_mono ((associatorBimod (Bimod.tensorBimod i h) g f).hom ≫
      (associatorBimod i h (Bimod.tensorBimod g f)).hom)).1
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [← pentagon_bimod i h g f, reassoc_of% e₁, Iso.inv_hom_id_assoc, e₂]
  triangle f g := by
    rw [← triangle_bimod g f]; simp

variable {A B C : Alg2 k}

/-- The module of `k` underlying a bimodule. -/
abbrev space (M : A ⟶ B) : ModuleCat.{u} k := Bimod.X M

/-- The linear map underlying a map of bimodules. -/
abbrev app {M N : A ⟶ B} (φ : M ⟶ N) : space M →ₗ[k] space N := (Bimod.Hom.hom φ).hom

/-- The action of the target algebra of a bimodule, on the left. -/
noncomputable def lact (M : A ⟶ B) : B →ₗ[k] space M →ₗ[k] space M :=
  TensorProduct.curry (Bimod.actLeft M).hom

/-- The action of the source algebra of a bimodule, on the right. -/
noncomputable def ract (M : A ⟶ B) : space M →ₗ[k] A →ₗ[k] space M :=
  TensorProduct.curry (Bimod.actRight M).hom

/-- The pure tensor `n ⊗ m` in the composite of `f` and `g`. -/
noncomputable def cmk (f : A ⟶ B) (g : B ⟶ C) : space g →ₗ[k] space f →ₗ[k] space (f ≫ g) :=
  TensorProduct.curry (coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
    ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f)).hom

end Alg2

end Canon
