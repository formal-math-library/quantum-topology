/-
The Drinfeld centre of the modules of a condensable algebra of a modular category is the
Deligne product of the category and the centralizer of its image.
-/
import Canon.Lemmas.TensorCat.FreeMod.CentralCharge
import Canon.Lemmas.TensorCat.MugerFactorization

/-!
# The factorization of the centre of the modules of a condensable algebra

Let `C` be a braided fusion category over `ℂ` with trivial Müger centre and a positive ribbon
structure `θ`, and let `A` be a condensable algebra of `C` with `θ_A = 𝟙`.  The central functor
`ProjMod.central A : C ⥤ DrinfeldCenter (ProjMod A)` is a braided full embedding of a modular
category in a modular category that preserves the twists
(`Canon.Lemmas.TensorCat.FreeMod.CentralCharge`), so Müger's factorization theorem applies to
its image: the centre is the Deligne product of `C` and of the centralizer of the image of `C`.

* `TensorCat.IsModularSubcategory.isDeligneProduct_tensor_centralizer`: a modular category over
  an algebraically closed field is the Deligne product of a modular subcategory and its
  centralizer, along the tensor product functor.
* `TensorCat.isProdBraided_prod_centralizer_essImage`: for a braided functor `α`, the functor
  `(X, Y) ↦ α X ⊗ Y` on the product of the source of `α` and the centralizer of its image is
  braided for the product braiding.
* `TensorCat.isDeligneProduct_prod_centralizer_essImage`: for a braided full embedding `α` of a
  modular category in a modular category that preserves the twists, that functor exhibits the
  target as the Deligne product of the source and the centralizer of the image.
* `TensorCat.ProjMod.isDeligneProduct_central_prod_centralizer`: the case of the central
  functor of a condensable algebra.
-/

open CategoryTheory MonoidalCategory

universe w v v₁ u u₁

namespace TensorCat

section Braided

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (α : A ⥤ C) [α.Braided]

/-- For a braided functor `α : A ⥤ C`, the functor `(X, Y) ↦ α X ⊗ Y` from the product of `A`
and the full subcategory of `C` on the centralizer of the image of `α` is braided for the
direct product braiding. -/
theorem isProdBraided_prod_centralizer_essImage :
    IsProdBraided ((α.prod (centralizer α.essImage).ι) ⋙ tensor C) :=
  isProdBraided_prod_comp_tensor α (centralizer α.essImage).ι fun X Y =>
    (Y.property _ (α.obj_mem_essImage X)).symm

end Braided

section EssImage

variable {k : Type w} [Field k] [IsAlgClosed k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  (α : A ⥤ C) [α.Braided] [α.Additive] [α.Linear k] [α.Full] [α.Faithful]
  {θ' : 𝟭 A ≅ 𝟭 A} {θ : 𝟭 C ≅ 𝟭 C}

/-- **Müger's factorization along a braided full embedding.**  Let `α : A ⥤ C` be a linear
braided full embedding of a modular category in a modular category over an algebraically closed
field that carries the twist of `A` to the twist of `C`.  Then the functor `(X, Y) ↦ α X ⊗ Y`
exhibits `C` as the Deligne product of `A` and the centralizer of the image of `α`. -/
theorem isDeligneProduct_prod_centralizer_essImage (hA : IsModular k θ') (hC : IsModular k θ)
    (hθ : PreservesTwist α θ' θ) :
    IsDeligneProduct k ((α.prod (centralizer α.essImage).ι) ⋙ tensor C) := by
  have := isMonoidal_essImage α
  have hT := (isModularSubcategory_essImage α hA hθ).isDeligneProduct_tensor_centralizer hC
  let I₀ : A ⥤ α.essImage.FullSubcategory := α.essImage.lift α α.obj_mem_essImage
  have hI₀a : I₀.Additive := SubcategoryLift.additive α.essImage α _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear α.essImage α _
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨α.essImage.isoMk W.property.getIso⟩⟩⟩
  exact hT.prod_comp k I₀ (𝟭 _)

end EssImage

namespace ProjMod

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
  [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The centre of the modules of a condensable algebra is the product of the category and the
centralizer of its image.**  Let `θ` be a positive ribbon structure of a braided fusion category
`C` over `ℂ` with trivial Müger centre and `A` a condensable algebra of `C` with `θ_A = 𝟙`.
Then the functor `(X, Y) ↦ central X ⊗ Y`, from the product of `C` and the full subcategory of
the Drinfeld centre of the category of `A`-modules on the objects that centralize the image of
`C`, exhibits that centre as their Deligne product, and it is braided for the direct product
braiding.  The duals of `C` in the hypotheses are arbitrary. -/
theorem isDeligneProduct_central_prod_centralizer [hr : RightRigidCategory C]
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A) :
    IsDeligneProduct ℂ (((central A).prod (centralizer (central A).essImage).ι) ⋙
        tensor (DrinfeldCenter (ProjMod A))) ∧
      IsProdBraided (((central A).prod (centralizer (central A).essImage).ι) ⋙
        tensor (DrinfeldCenter (ProjMod A))) := by
  refine ⟨?_, isProdBraided_prod_centralizer_essImage (central A)⟩
  have hF : IsFusion ℂ C := hθ.1.1
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have hθr : @IsPositiveTwist ℂ _ C _ _ _ _ _ r.toRightRigidCategory (RingHom.id ℂ) θ :=
    (isPositiveTwist_iff_of_rightRigid _ _ θ).1 hθ
  clear hθ hr
  let _ := pivotal hθr.1.2.1 hA'
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  have hS := isPositiveSpherical_toReal hθr hA hA'
  have := hS.2.1
  exact isDeligneProduct_prod_centralizer_essImage (central A) (hθr.isModular hM)
    (DrinfeldCenter.isModular_pivotalTwist ℂ hS.1 hS.categoryDim_ne_zero)
    (preservesTwist_central hθr hM hA hA')

end ProjMod

end TensorCat
