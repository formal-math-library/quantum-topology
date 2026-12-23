/-
The centralizer of the image of the central functor of a condensable algebra of a modular
category: modularity and central charge.
-/
import Canon.Lemmas.TensorCat.CentralChargeZero
import Canon.Lemmas.TensorCat.CentralizerCharge
import Canon.Lemmas.TensorCat.FreeMod.CentralFull
import Canon.Lemmas.TensorCat.FreeMod.Spherical

/-!
# The centralizer of the central functor of a condensable algebra

Let `C` be a braided fusion category over `ℂ` with trivial Müger centre and a positive ribbon
structure `θ`, and let `A` be a condensable algebra of `C` with `θ_A = 𝟙`.  The category
`ProjMod A` of retracts of free `A`-modules is a fusion category with a positive spherical
structure (`Canon.Lemmas.TensorCat.FreeMod.Spherical`), and the central functor
`ProjMod.central A : C ⥤ DrinfeldCenter (ProjMod A)` is a linear braided full embedding
(`Canon.Lemmas.TensorCat.FreeMod.CentralFull`).  This file applies to it the results of
`Canon.Lemmas.TensorCat.CentralizerCharge` on the centralizer of a modular subcategory of a
Drinfeld centre.

* `TensorCat.ProjMod.preservesTwist_central`: the central functor carries `θ` to the twist of
  the centre.
* `TensorCat.ProjMod.isModularSubcategory_centralizer_central`: the centralizer of the image of
  the central functor is a modular subcategory of the centre.
* `TensorCat.ProjMod.centralCharge_mul_centralCharge_centralizer_central`: the twist of the
  centre restricts to a positive twist on that centralizer, and its central charge is the
  inverse of the central charge of `C`.
* `TensorCat.ProjMod.exists_isPositiveTwist_centralizer_central`: the same without reference
  to the pivotal structure of the modules or to a choice of duals: the centralizer is a fusion
  category with trivial Müger centre, and it has duals and a positive twist whose central
  charge is the inverse of that of `C`.
-/

open CategoryTheory MonoidalCategory MonObj
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
  [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C}

section Rigid

variable [RigidCategory C]

/-- **The central functor preserves the twist.**  For a positive ribbon structure `θ` of a
braided fusion category `C` over `ℂ` with trivial Müger centre and a condensable algebra `A`
with `θ_A = 𝟙`, the central functor from `C` to the Drinfeld centre of the category of
`A`-modules carries `θ` to the twist of the centre, for the pivotal structure
`ProjMod.pivotal` of the modules. -/
theorem preservesTwist_central (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hM : HasTrivialMugerCenter C) (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    letI := pivotal hθ.1.2.1 hA'
    PreservesTwist (central A) θ (pivotalTwist (DrinfeldCenter (ProjMod A))
      pivotalIso pivotalIso_naturality) := by
  let _ := pivotal hθ.1.2.1 hA'
  have hF : IsFusion ℂ C := hθ.1.1
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  exact DrinfeldCenter.preservesTwist_pivotalTwist (central A)
    (isPositiveSpherical_toReal hθ hA hA') hθ

/-- **The centralizer of the image of the central functor is modular.**  For a positive
ribbon structure `θ` of a braided fusion category `C` over `ℂ` with trivial Müger centre and a
condensable algebra `A` with `θ_A = 𝟙`, the objects of the Drinfeld centre of the category of
`A`-modules that centralize the image of `C` form a modular subcategory of the centre. -/
theorem isModularSubcategory_centralizer_central (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hM : HasTrivialMugerCenter C) (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    letI := pivotal hθ.1.2.1 hA'
    IsModularSubcategory ℂ (pivotalTwist (DrinfeldCenter (ProjMod A))
      pivotalIso pivotalIso_naturality)
      (centralizer (central A).essImage) := by
  let _ := pivotal hθ.1.2.1 hA'
  have hF : IsFusion ℂ C := hθ.1.1
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  exact DrinfeldCenter.isModularSubcategory_centralizer_essImage (central A)
    (isPositiveSpherical_toReal hθ hA hA') (hθ.isModular hM)
    (preservesTwist_central hθ hM hA hA')

/-- **The central charge of the centralizer of the image of the central functor.**  For a
positive ribbon structure `θ` of a braided fusion category `C` over `ℂ` with trivial Müger
centre and a condensable algebra `A` with `θ_A = 𝟙`: the twist of the Drinfeld centre of the
category of `A`-modules restricts to a positive twist on the centralizer of the image of `C`,
and the product of the central charge of `C` and of the central charge of that centralizer
is `1`. -/
theorem centralCharge_mul_centralCharge_centralizer_central
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    letI := pivotal hθ.1.2.1 hA'
    letI := (centralizer (central A).essImage).rightRigidFullSubcategory
      fun _ hX => centralizer_of_exactPairing hX
    IsPositiveTwist (RingHom.id ℂ) (restrictTwist (centralizer (central A).essImage)
        (pivotalTwist (DrinfeldCenter (ProjMod A)) pivotalIso pivotalIso_naturality)) ∧
      centralCharge (RingHom.id ℂ) θ * centralCharge (RingHom.id ℂ)
        (restrictTwist (centralizer (central A).essImage)
          (pivotalTwist (DrinfeldCenter (ProjMod A)) pivotalIso pivotalIso_naturality)) = 1 := by
  let _ := pivotal hθ.1.2.1 hA'
  have hF : IsFusion ℂ C := hθ.1.1
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  have hS := isPositiveSpherical_toReal hθ hA hA'
  exact ⟨DrinfeldCenter.isPositiveTwist_restrictTwist_centralizer hS _,
    DrinfeldCenter.centralCharge_mul_centralCharge_centralizer_essImage (central A) hS
      (hθ.isModular hM) (preservesTwist_central hθ hM hA hA')⟩

end Rigid

/-- **The centralizer of a condensable algebra in the centre of its modules.**  Let `θ` be a
positive ribbon structure of a braided fusion category `C` over `ℂ` with trivial Müger centre
and `A` a condensable algebra of `C` with `θ_A = 𝟙`.  Then the full subcategory of the
Drinfeld centre of the category of `A`-modules on the objects that centralize the image of
`C` is a fusion category with trivial Müger centre, and it has duals and a positive twist
whose central charge is the inverse of the central charge of `C`.  The duals of `C` in the
hypotheses are arbitrary: positivity and the central charge do not depend on them. -/
theorem exists_isPositiveTwist_centralizer_central [RightRigidCategory C]
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    IsFusion ℂ (centralizer (central A).essImage).FullSubcategory ∧
      HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory ∧
      ∃ (_ : RightRigidCategory (centralizer (central A).essImage).FullSubcategory)
        (θ' : 𝟭 (centralizer (central A).essImage).FullSubcategory ≅ 𝟭 _),
        IsPositiveTwist (RingHom.id ℂ) θ' ∧
          centralCharge (RingHom.id ℂ) θ * centralCharge (RingHom.id ℂ) θ' = 1 := by
  have hF : IsFusion ℂ C := hθ.1.1
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have hθr : @IsPositiveTwist ℂ _ C _ _ _ _ _ r.toRightRigidCategory (RingHom.id ℂ) θ :=
    (isPositiveTwist_iff_of_rightRigid _ _ θ).1 hθ
  rw [centralCharge_eq_of_rightRigid _ r.toRightRigidCategory θ]
  let _ := @pivotal C _ _ _ A _ _ r.toRightRigidCategory θ hθr.1.2.1 hA'
  have hmod := @isModularSubcategory_centralizer_central C _ _ _ _ _ _ _ A _ _ θ r hθr hM hA hA'
  have hch := @centralCharge_mul_centralCharge_centralizer_central C _ _ _ _ _ _ _ A _ _ θ r
    hθr hM hA hA'
  exact ⟨hmod.isFusion_and_hasTrivialMugerCenter.1, hmod.isFusion_and_hasTrivialMugerCenter.2,
    _, _, hch.1, hch.2⟩

end ProjMod

end TensorCat
