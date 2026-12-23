/-
The isomorphism between the two embeddings over the canonical algebra is monoidal.
-/
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraIso
import Canon.Lemmas.TensorCat.CanonicalAlgebra.SwapMonoidal

/-!
# The isomorphism between the two embeddings over the canonical algebra is monoidal

Let `L` be the canonical algebra of a braided fusion category `B` in a Deligne product
`T : N × N' ⥤ P` of two braided categories to which `B` maps by braided functors `ι` and `ι'`,
the product being braided for the reverse braiding of `N` and the braiding of `N'`
(`Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra`).  The isomorphism
`TensorCat.canonicalAlgebra.swapIso` between the free `L`-modules on `T (ι b, ι' 𝟙)` and on
`T (ι 𝟙, ι' b)` is monoidal in `b`:

* `TensorCat.canonicalAlgebra.isMonoidal_swapIso_inv`: its inverse, whose components are the
  morphisms `toFst`, is monoidal, by
  `TensorCat.CanonicalAlgebra.isMonoidal_of_app_hom_eq_toFst`;
* `TensorCat.canonicalAlgebra.isMonoidal_swapIso_hom`: so is the isomorphism itself.

With these instances the isomorphism `TensorCat.canonicalAlgebra.freeIso` between the functors
`b ↦ T (ι b, 𝟙)` and `b ↦ T (𝟙, ι' b)` to the modules over `L` is monoidal, by instance
resolution.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal] [Fact (IsDeligneProduct ℂ T)]
  [Fact (IsProdBraided T)]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- The inverse of the isomorphism `canonicalAlgebra.swapIso`, from the free modules on
`T (ι 𝟙, ι' b)` to the free modules on `T (ι b, ι' 𝟙)`, is monoidal. -/
instance canonicalAlgebra.isMonoidal_swapIso_inv :
    NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).inv :=
  letI : MonObj (coendObj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out)
      (fun c : SimpleClass B => (c.out)ᘁ)) := canonicalAlgebra.monObj ι ι' T
  letI : IsCommMonObj (coendObj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out)
      (fun c : SimpleClass B => (c.out)ᘁ)) := canonicalAlgebra.isCommMonObj ι ι' T
  isMonoidal_of_app_hom_eq_toFst (fun c : SimpleClass B => (c.out)ᘁ)
    (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) rfl rfl
    (fun a a' b b' => μ_pairFunctor_comp_emap_braiding ι ι' Fact.out a a' b b')
    (canonicalAlgebra.swapIso ι ι' T).inv (fun b => ⟨bᘁ, inferInstance, rfl⟩)

/-- **The isomorphism `canonicalAlgebra.swapIso` is monoidal**: over the canonical algebra,
the free modules on `T (ι b, ι' 𝟙)` and on `T (ι 𝟙, ι' b)` are isomorphic by an isomorphism
that is monoidal in the object `b` of `B`. -/
instance canonicalAlgebra.isMonoidal_swapIso_hom :
    NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).hom :=
  haveI : NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).symm.hom :=
    canonicalAlgebra.isMonoidal_swapIso_inv ι ι' T
  inferInstanceAs (NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).symm.inv)

end TensorCat
