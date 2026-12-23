/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.DerivedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SystemValues

/-!
# Systems of equivalences of derived categories

Equivalences of the derived categories of some modules with monoidal categories with pullbacks,
compatible with inverse images and external products, give a system of values of the modules and of
the classes between them.

## Main definitions

* `SatakeTheory.DerivedSystem`: such equivalences.
* `SatakeTheory.DerivedSystem.toValues`: the values.
-/

noncomputable section

universe w t v v' u u' v₂ u₂

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory HomologicalComplex
open ComplexShape (up)

attribute [local instance 0] Preadditive.fullSubcategory
  ObjectProperty.instHasZeroMorphismsFullSubcategory

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  {𝒞 : V → Type u₂} [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)]
  (pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P)

/-- Equivalences of the derived categories of some modules with monoidal categories with pullbacks,
compatible with inverse images and external products. -/
structure DerivedSystem where
  /-- The spaces with values. -/
  good : ObjectProperty V
  good_tensor {P Q : V} (hP : good P) (hQ : good Q) : good ((E.tensor.obj P).obj Q)
  /-- The modules with values. -/
  prop (P : V) : ObjectProperty (M P)
  prop_pull {P W : V} (f : P ⟶ W) (A : M W) (hA : prop W A) : prop P ((Φ.pull f).obj A)
  prop_ext {P Q : V} (A : M P) (B : M Q) (hA : prop P A) (hB : prop Q B) :
    prop _ (((E.ext P Q).obj A).obj B)
  [abelian (P : V) : Abelian (prop P).FullSubcategory]
  [additive (P : V) : (prop P).ι.Additive]
  [limits (P : V) : PreservesFiniteLimits (prop P).ι]
  [colimits (P : V) : PreservesFiniteColimits (prop P).ι]
  injectives {P : V} (hP : good P) : EnoughInjectives (prop P).FullSubcategory
  /-- The derived categories of the modules with values. -/
  derived {P : V} (hP : good P) : HasDerivedCategory.{t} (prop P).FullSubcategory
  classes {P : V} (hP : good P) : HasSameClasses.{w, t} (prop P)
  /-- The equivalences. -/
  crystals {P : V} (hP : good P) :
    letI := derived hP
    DerivedCategory (prop P).FullSubcategory ⥤ 𝒞 P
  isEquivalence {P : V} (hP : good P) : (crystals hP).IsEquivalence
  nonempty_pull {P W : V} (hP : good P) (hW : good W) (f : P ⟶ W) :
    letI := derived hP
    letI := derived hW
    haveI := additive_restrictFunctor (prop_pull f)
    Nonempty ((restrictFunctor (prop_pull f)).mapDerivedCategory ⋙ crystals hP ≅
      crystals hW ⋙ pull f)
  /-- The first projection. -/
  fst (P Q : V) : (E.tensor.obj P).obj Q ⟶ P
  /-- The second projection. -/
  snd (P Q : V) : (E.tensor.obj P).obj Q ⟶ Q
  tmap_fst {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) : E.tmap f g ≫ fst U W = fst P Q ≫ f
  tmap_snd {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) : E.tmap f g ≫ snd U W = snd P Q ≫ g
  hasProductValues {P Q : V} (hP : good P) (hQ : good Q) :
    letI := derived hP
    letI := derived hQ
    letI := derived (good_tensor hP hQ)
    HasProductValues (restrictBifunctor (prop P) (prop Q) prop_ext) (crystals hP) (crystals hQ)
      (crystals (good_tensor hP hQ)) (pull (fst P Q)) (pull (snd P Q))

attribute [local instance] DerivedSystem.abelian DerivedSystem.additive DerivedSystem.limits
  DerivedSystem.colimits

namespace DerivedSystem

variable {E} {pull} (S : DerivedSystem.{w, t} E @pull)

/-- The modules with values have classes. -/
theorem hasExt {P : V} (hP : S.good P) : HasExt.{t} (S.prop P).FullSubcategory :=
  letI := S.derived hP
  hasExt_of_hasDerivedCategory _

variable [∀ P, Preadditive (𝒞 P)]

/-- The values of modules and classes. -/
def value {P : V} (hP : S.good P) : ClassValues (S.prop P) (𝒞 P) :=
  letI := S.derived hP
  haveI := S.hasExt hP
  haveI := S.isEquivalence hP
  haveI := (S.crystals hP).additive_of_preserves_binary_products
  .ofDerived (S.classes hP) (S.crystals hP)

/-- Inverse images have the pullbacks as values. -/
theorem nonempty_lift {P W : V} (hP : S.good P) (hW : S.good W) (f : P ⟶ W) :
    Nonempty (ClassLift (S.value hW) (S.value hP) (S.prop_pull f) (pull f)) := by
  let := S.derived hP
  let := S.derived hW
  have := S.hasExt hP
  have := S.hasExt hW
  have := S.isEquivalence hP
  have := S.isEquivalence hW
  have := (S.crystals hP).additive_of_preserves_binary_products
  have := (S.crystals hW).additive_of_preserves_binary_products
  have := S.injectives hW
  exact (S.nonempty_pull hP hW f).map (.ofDerived (S.classes hW) (S.classes hP) _)

/-- External products have products of pullbacks as values, compatible with classes on the left. -/
theorem exists_left {P Q : V} (hP : S.good P) (hQ : S.good Q) :
    ∃ B : ClassProduct (S.value hP) (S.value hQ) (S.value (S.good_tensor hP hQ)) S.prop_ext
      (pull (S.fst P Q)) (pull (S.snd P Q)), B.IsLeft := by
  have hZ := S.good_tensor hP hQ
  let := S.derived hP
  let := S.derived hQ
  let := S.derived hZ
  have := S.hasExt hP
  have := S.hasExt hQ
  have := S.hasExt hZ
  have := S.isEquivalence hP
  have := S.isEquivalence hQ
  have := S.isEquivalence hZ
  have := (S.crystals hP).additive_of_preserves_binary_products
  have := (S.crystals hQ).additive_of_preserves_binary_products
  have := (S.crystals hZ).additive_of_preserves_binary_products
  have := S.injectives hP
  exact exists_classProduct_isLeft _ (S.classes hP) (S.classes hQ) (S.classes hZ)
    (S.hasProductValues hP hQ)

/-- External products have products of pullbacks as values, compatible with classes on the right. -/
theorem exists_right {P Q : V} (hP : S.good P) (hQ : S.good Q) :
    ∃ B : ClassProduct (S.value hP) (S.value hQ) (S.value (S.good_tensor hP hQ)) S.prop_ext
      (pull (S.fst P Q)) (pull (S.snd P Q)), B.IsRight := by
  have hZ := S.good_tensor hP hQ
  let := S.derived hP
  let := S.derived hQ
  let := S.derived hZ
  have := S.hasExt hP
  have := S.hasExt hQ
  have := S.hasExt hZ
  have := S.isEquivalence hP
  have := S.isEquivalence hQ
  have := S.isEquivalence hZ
  have := (S.crystals hP).additive_of_preserves_binary_products
  have := (S.crystals hQ).additive_of_preserves_binary_products
  have := (S.crystals hZ).additive_of_preserves_binary_products
  have := S.injectives hQ
  exact exists_classProduct_isRight _ (S.classes hP) (S.classes hQ) (S.classes hZ)
    (S.hasProductValues hP hQ)

/-- **The system of values** of equivalences of derived categories. -/
def toValues : SystemValues E @pull where
  good := S.good
  good_tensor := S.good_tensor
  prop := S.prop
  prop_pull := S.prop_pull
  prop_ext := S.prop_ext
  value := S.value
  lift hP hW f := (S.nonempty_lift hP hW f).some
  fst := S.fst
  snd := S.snd
  tmap_fst := S.tmap_fst
  tmap_snd := S.tmap_snd
  left hP hQ := (S.exists_left hP hQ).choose
  isLeft hP hQ := (S.exists_left hP hQ).choose_spec
  right hP hQ := (S.exists_right hP hQ).choose
  isRight hP hQ := (S.exists_right hP hQ).choose_spec

end DerivedSystem

end SatakeTheory
