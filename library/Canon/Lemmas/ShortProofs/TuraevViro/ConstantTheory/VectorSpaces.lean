/-
The constant theory at the unit category is the theory of vector spaces.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.DelignePseudomonoid.BraidedFunctor
import Canon.Lemmas.DelignePseudomonoid.CategoryOfPseudomonoid
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.ImageCells
import Canon.Lemmas.TensorCat.UnitHom

/-!
# The category of the constant theory

The image of a balanced pseudomonoid under the constant homomorphism at the unit category is the
braided monoidal category of finite-dimensional vector spaces with the identity as twist.

* `ShortProofs.TuraevViroConstant.isBalancedCategoryOfImage_constHom`: this fact.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory MonoidalCategory TensorCat TensorComparison
open CategoryTheory.FinSemisimpleLinCat
open BordismPresentation.DeligneUnit

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] [IsAlgClosed k] {M : SymMonBicat.{w₁, v₁, u₁}}
  (P : BalancedPseudomonoid M)

/-- The unit category has a braided monoidal structure for which its identity is a braided monoidal
equivalence to the image of a balanced pseudomonoid under the constant homomorphism. -/
theorem exists_isBraidedEquivalenceOf_constHom :
    ∃ (_ : MonoidalCategory (unitCat.{v, u} k).carrier)
      (_ : BraidedCategory (unitCat.{v, u} k).carrier),
      (sumStructure.{v, u} k).IsBraidedEquivalenceOf (A := unitCat.{v, u} k)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapMul P.toPseudomonoid)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapOne P.toPseudomonoid)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapAssoc P.toPseudomonoid)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapLeftUnit P.toPseudomonoid)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapRightUnit P.toPseudomonoid)
        ((constHom.{w₁, v₁, u₁, v, u} k M).mapBraid P.braid)
        (CategoryTheory.Equivalence.refl (C := (unitCat.{v, u} k).carrier)) := by
  have hm : Deligne.MapsTo (mapMul (C' := monoidalBicategory.{v, u} k)
      (constChiHom.{w₁, v₁, u₁, v, u} k M) P.toPseudomonoid) (onePoint₂.{v, u} k) (onePoint k) :=
    inferInstanceAs (Deligne.MapsTo (leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat k)) _ _)
  have he : Deligne.MapsTo (mapOne (C' := monoidalBicategory.{v, u} k)
      (F := constPseudofunctor.{w₁, v₁, u₁, v, u} k M) P.toPseudomonoid (𝟙 (unitCat.{v, u} k)))
      (onePoint.{v, u} k) (onePoint k) :=
    inferInstanceAs (Deligne.MapsTo (𝟙 (unitCat.{v, u} k) ≫ 𝟙 (unitCat k)) _ _)
  obtain ⟨i, j, -, h⟩ := (sumStructure.{v, u} k).exists_isBraidedEquivalenceOf_refl
    (A := unitCat.{v, u} k) (pentagonLaw_of_eqAlong hm (eqAlong_constMapAssoc k P))
    (triangleLaw_of_eqAlong he (eqAlong_constMapAssoc k P) (eqAlong_constMapLeftUnit k P)
      (eqAlong_constMapRightUnit k P))
    (hexagonLaw_of_eqAlong hm (eqAlong_constMapAssoc k P) (eqAlong_constMapBraid k P))
    (hexagonLaw'_of_eqAlong hm (eqAlong_constMapAssoc k P) (eqAlong_constMapBraid k P))
  exact ⟨i, j, h⟩

/-- The finite-dimensional vector spaces with the identity as twist are the balanced braided
monoidal category of the image of a balanced pseudomonoid under the constant homomorphism. -/
theorem isBalancedCategoryOfImage_constHom :
    (sumStructure.{0, 1} k).IsBalancedCategoryOfImage (constHom.{w₁, v₁, u₁, 0, 1} k M) P
      (FGModuleCat.{0} k) (Iso.refl _) := by
  obtain ⟨_, _, h⟩ := exists_isBraidedEquivalenceOf_constHom.{w₁, v₁, u₁, 0, 1} k P
  obtain ⟨_, _⟩ := (sumStructure.{0, 1} k).monoidalLinear_of_isBraidedEquivalenceOf h
  have ⟨ε⟩ : Nonempty (𝟙_ (unitCat.{0, 1} k).carrier ≅ one k) := by
    obtain ⟨-, -, -, ε, -⟩ := h
    exact ⟨ε⟩
  have hunit : Function.Bijective fun a : k => a • 𝟙 (𝟙_ (unitCat.{0, 1} k).carrier) := by
    refine ⟨fun a b hab => (smul_id_one_bijective.{0, 1} k).1 ?_, fun f => ?_⟩
    · simpa [Linear.smul_comp, Linear.comp_smul] using
        congrArg (fun t => ε.inv ≫ t ≫ ε.hom) hab
    · obtain ⟨a, ha⟩ := (smul_id_one_bijective.{0, 1} k).2 (ε.inv ≫ f ≫ ε.hom)
      refine ⟨a, ?_⟩
      simpa [Linear.smul_comp, Linear.comp_smul] using congrArg (fun t => ε.hom ≫ t ≫ ε.inv) ha
  have hgen : ∀ X : (unitCat.{0, 1} k).carrier, ∃ (n : ℕ) (i : Fin n → (𝟙_ _ ⟶ X))
      (p : Fin n → (X ⟶ 𝟙_ _)), ∑ j, p j ≫ i j = 𝟙 X := fun X => by
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := exists_biproduct_one k X
    refine ⟨n, fun j => ε.hom ≫ b.ι j ≫ e.hom, fun j => e.inv ≫ b.π j ≫ ε.inv, ?_⟩
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using
      congrArg (fun t => e.inv ≫ t ≫ e.hom) (Limits.IsBilimit.total hb)
  obtain ⟨F, _, ⟨_, _, -⟩, _⟩ := (isBraidedEquivalent_fgModuleCat_of_unit hunit hgen).symm
  have : F.asEquivalence.functor.Braided := inferInstanceAs F.Braided
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
  refine ⟨fun X Y => by simp, F.asEquivalence, inferInstanceAs F.Additive,
    inferInstanceAs (F.Linear k),
    (sumStructure.{0, 1} k).isBraidedEquivalenceOf_of_braided F.asEquivalence h, fun X => ?_⟩
  exact (F.map_id X).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

end ShortProofs.TuraevViroConstant
