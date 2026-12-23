/-
Scalars on horizontal composites of centered bimodule categories: the diagram of scalars of
an identity functor, and the composite of two identity centered bimodules.
-/
import Canon.Lemmas.PrTensor.CenteredScalar
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.UncurryMonoidal
import Canon.PrTensor.HComposite
import Mathlib.CategoryTheory.SingleObj

/-!
# Scalars and horizontal composites of centered bimodules

Material for examples of bimodule transformations induced on composites of centered bimodule
categories along an object.

* `PrTensor.CenteredBimod.scalarDiagram M f`: the scalars `f z`, for `z` in a monoid `G`, as
  a diagram of bimodule transformations of the identity functor of a centered bimodule
  category `M`.
* `PrTensorLemmas.hcompositeRegular cC`: the identity centered bimodule of a composite of
  central algebras, as the horizontal composite of the identity centered bimodules.
* `PrTensorLemmas.unitSmulIso z X`: an invertible scalar as an automorphism of an object of
  a linear category; it commutes with every morphism, and linear functors preserve it.
-/

namespace PrTensor.CenteredBimod

open CategoryTheory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The scalars as a diagram: for a morphism `f` from a monoid `G` to the multiplicative
monoid of `k`, the functor from the category with one object and the elements of `G` as
morphisms that sends `z` to the scalar `f z`, a 4-endomorphism of the identity 3-morphism of
the centered bimodule category `M`. -/
def scalarDiagram (M : CenteredBimod C D) {G : Type*} [Monoid G] (f : G →* k) :
    SingleObj G ⥤ (M ⟶ M) where
  obj _ := 𝟙 M
  map z := scalar M (f z)
  map_id _ := (congrArg (scalar M) f.map_one).trans (scalar_one M)
  map_comp z z' := by
    change scalar M (f (z' * z)) = scalar M (f z) ≫ scalar M (f z')
    rw [map_mul, mul_comm, scalar_mul]

end PrTensor.CenteredBimod

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

section UnitSmul

variable {k : Type*} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- An invertible scalar as an automorphism of an object of a linear category. -/
def unitSmulIso (z : kˣ) (X : E) : X ≅ X where
  hom := (z : k) • 𝟙 X
  inv := ((z⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv,
      one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul,
      one_smul]

/-- Scalar multiples of identities commute with every morphism of a linear category. -/
theorem comp_smul_id_eq {X Y : E} (z : k) (h : X ⟶ Y) :
    h ≫ (z • 𝟙 Y) = (z • 𝟙 X) ≫ h := by
  rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

end UnitSmul

section HComposite

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ : CentralAlg A₁ A₂} {C₂ : CentralAlg A₂ A₃}
  {CC : CentralAlg A₁ A₃}

/-- The identity centered bimodules compose along an object to the identity centered
bimodule of the composite of the central algebras: the balanced functor is that of the
composite, and the comparison isomorphisms are those of its monoidal structure. -/
noncomputable def hcompositeRegular (cC : CentralAlg.Composite C₁ C₂ CC) :
    CenteredBimod.HComposite (CenteredBimod.regular C₁) (CenteredBimod.regular C₂) cC cC
      (CenteredBimod.regular CC) where
  functor := cC.balanced
  isRelativeDeligneKellyProduct := cC.isRelativeDeligneKellyProduct
  leftIso c₁ c₂ m n :=
    (Functor.Monoidal.μIso (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (m, n)).symm
  rightIso m n d₁ d₂ :=
    (Functor.Monoidal.μIso (Functor.uncurry.obj cC.balanced.functor) (m, n) (d₁, d₂)).symm
  leftIso_naturality f₁ f₂ g h :=
    (Category.assoc _ _ _).symm.trans
      (δ_natural (Functor.uncurry.obj cC.balanced.functor) (Prod.mkHom f₁ f₂)
        (Prod.mkHom g h)).symm
  rightIso_naturality g h f₁ f₂ :=
    (Category.assoc _ _ _).symm.trans
      (δ_natural (Functor.uncurry.obj cC.balanced.functor) (Prod.mkHom g h)
        (Prod.mkHom f₁ f₂)).symm
  leftIso_associativity c₁ c₁' c₂ c₂' m n :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂)
        (c₁', c₂') (m, n)).symm
  leftIso_unitality m n :=
    Functor.OplaxMonoidal.left_unitality_hom (Functor.uncurry.obj cC.balanced.functor) (m, n)
  rightIso_associativity m n d₁ d₁' d₂ d₂' :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity_inv (Functor.uncurry.obj cC.balanced.functor) (m, n)
        (d₁, d₂) (d₁', d₂')).symm
  rightIso_unitality m n :=
    Functor.OplaxMonoidal.right_unitality_hom (Functor.uncurry.obj cC.balanced.functor) (m, n)
  middle c₁ c₂ m n d₁ d₂ :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂)
        (m, n) (d₁, d₂)).symm
  leftIso_balancing c₁ a c₂ m n :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_left c₁ m a c₂ n)
  balancing_leftIso c₁ c₂ m a n :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_right c₁ m a c₂ n)
  rightIso_balancing m n d₁ a d₂ :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_right m d₁ a n d₂)
  balancing_rightIso m a n d₁ d₂ :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_left m d₁ a n d₂)
  centering_eq p m n :=
    PrTensorLemmas.eq_inv_whiskerRight_comp_of_whiskerRight_comp_eq (cC.centralIso.app p) _ _ _ _ _
      (cC.centralIso_halfBraiding p m n)

end HComposite

end PrTensorLemmas
