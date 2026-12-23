/-
Identifications of idempotents and units with the regular bimodule category.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.TensorCat.BimoduleEquivalent

/-!
# Units of products of bimodule categories

An identification of a bimodule category `X` with `C` need not carry a given product
`X ⊠_C X = Y ≃ X` to the multiplication `C ⊠_C C ≃ C`; composed with a suitable autoequivalence of
`C` it does.

* `TensorCat.FinBimodCat.Composite.exists_unitor_equivalence`: the corrected identification.
* `TensorCat.FinBimodCat.Composite.exists_unit_of_idempotent`: an invertible bimodule category
  that is its own square is `C`, compatibly with the multiplication.
* `TensorCat.FinBimodCat.Composite.nonempty_iso_of_unitor`: the corrected identification is
  unique up to isomorphism.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

namespace FinBimodCat.Composite

/-- An endofunctor of `C` is induced on `C ⊠_C C ≃ C`, composed with itself, by itself on both
factors. -/
theorem isInduced_leftUnit_square (G : regular C ⟶ regular C) :
    (leftUnit (regular C)).IsInduced (leftUnit (regular C)) G G (G ≫ G) := by
  have h₁ : (leftUnit (regular C)).IsInduced (leftUnit (regular C)) (𝟙 _) G G :=
    isInducedFunctor_ofLeftAction (regular C).leftAction_bilinear
      (regular C).leftAction_bilinear G
  have h₂ : (leftUnit (regular C)).IsInduced (leftUnit (regular C)) G (𝟙 _) G :=
    isInducedFunctor_ofRightAction (regular C).rightAction_bilinear
      (regular C).rightAction_bilinear G
  exact IsInducedFunctor.congr (leftUnit (regular C)).isBimoduleBalanced
    (Bicategory.leftUnitor G) (Bicategory.rightUnitor G) (IsInducedFunctor.comp h₁ h₂)

/-- An equivalence of `X` with `C` can be corrected so that it carries a product `X ⊠_C X = Y`,
followed by an equivalence `L : Y ⟶ X`, to the multiplication of `C`. -/
theorem exists_unitor_equivalence {X Y : FinBimodCat k C C} (c : Composite X X Y) (L : Y ⟶ X)
    (hL : L.toFunctor.IsEquivalence) (U : X ⟶ regular C) (hU : U.toFunctor.IsEquivalence) :
    ∃ U' : X ⟶ regular C, U'.toFunctor.IsEquivalence ∧
      c.IsInduced (leftUnit (regular C)) U' U' (L ≫ U') := by
  obtain ⟨H, hH, hHe⟩ := c.exists_isInduced_isEquivalence (leftUnit (regular C)) U U hU hU
  obtain ⟨L', ⟨ηL⟩, ⟨εL⟩⟩ := exists_inverse_of_isEquivalence L hL
  obtain ⟨U₁, ⟨ηU⟩, ⟨εU⟩⟩ := exists_inverse_of_isEquivalence U hU
  -- `H` is `L ≫ U ≫ E` for the autoequivalence `E` of `C`, and `K` inverts `E`
  have hU₁ : U₁.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' U.toFunctor (toFunctorIso εU).symm (toFunctorIso ηU)
  have hL' : L'.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' L.toFunctor (toFunctorIso εL).symm (toFunctorIso ηL)
  have hE : (U₁ ≫ L' ≫ H).toFunctor.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ U₁.toFunctor (L' ≫ H).toFunctor hU₁
      (@Functor.isEquivalence_trans _ _ _ _ _ _ L'.toFunctor H.toFunctor hL' hHe)
  obtain ⟨K, ⟨ηE⟩, ⟨εE⟩⟩ := exists_inverse_of_isEquivalence (U₁ ≫ L' ≫ H) hE
  have hK : K.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' (U₁ ≫ L' ≫ H).toFunctor (toFunctorIso εE).symm (toFunctorIso ηE)
  refine ⟨U ≫ K, @Functor.isEquivalence_trans _ _ _ _ _ _ U.toFunctor K.toFunctor hU hK, ?_⟩
  let E := U₁ ≫ L' ≫ H
  have eH : H ≅ L ≫ U ≫ E :=
    (Bicategory.leftUnitor H).symm ≪≫ Bicategory.whiskerRightIso ηL.symm H ≪≫
      Bicategory.associator L L' H ≪≫ Bicategory.whiskerLeftIso L
        ((Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso ηU.symm _ ≪≫
          Bicategory.associator U U₁ (L' ≫ H))
  have iH : H ≫ K ≫ K ≅ L ≫ U ≫ K :=
    Bicategory.whiskerRightIso eH _ ≪≫ Bicategory.associator L _ _ ≪≫
      Bicategory.whiskerLeftIso L (Bicategory.associator U E _ ≪≫
        Bicategory.whiskerLeftIso U ((Bicategory.associator E K K).symm ≪≫
          Bicategory.whiskerRightIso ηE K ≪≫ Bicategory.leftUnitor K))
  exact IsInducedFunctor.of_iso iH (IsInducedFunctor.comp hH (isInduced_leftUnit_square K))

/-- Two equivalences of `X` with `C` that both carry a product `X ⊠_C X = Y`, followed by an
equivalence `L : Y ⟶ X`, to the multiplication of `C` are isomorphic. -/
theorem nonempty_iso_of_unitor {X Y : FinBimodCat k C C} (c : Composite X X Y) (L : Y ⟶ X)
    (hL : L.toFunctor.IsEquivalence) {U U' : X ⟶ regular C} (hU : U.toFunctor.IsEquivalence)
    (hU' : U'.toFunctor.IsEquivalence) (h : c.IsInduced (leftUnit (regular C)) U U (L ≫ U))
    (h' : c.IsInduced (leftUnit (regular C)) U' U' (L ≫ U')) : Nonempty (U' ≅ U) := by
  obtain ⟨U₁, ⟨ηU⟩, ⟨εU⟩⟩ := exists_inverse_of_isEquivalence U hU
  -- `U'` is `U ≫ D`, and `D` is idempotent, hence the identity
  let D := U₁ ≫ U'
  have eD : U ≫ D ≅ U' :=
    (Bicategory.associator U U₁ U').symm ≪≫ Bicategory.whiskerRightIso ηU _ ≪≫
      Bicategory.leftUnitor _
  obtain ⟨e⟩ := IsInduced.iso_of_iso
    (IsInducedFunctor.comp h (isInduced_leftUnit_square D)) h' eD eD
  obtain ⟨A, ⟨ηA⟩, ⟨εA⟩⟩ := exists_inverse_of_isEquivalence (L ≫ U)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ L.toFunctor U.toFunctor hL hU)
  have eDD : D ≫ D ≅ D :=
    (Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso εA.symm _ ≪≫
      Bicategory.associator A _ _ ≪≫
        Bicategory.whiskerLeftIso A (e ≪≫ Bicategory.whiskerLeftIso L eD.symm ≪≫
          (Bicategory.associator L U D).symm) ≪≫
        (Bicategory.associator A _ D).symm ≪≫ Bicategory.whiskerRightIso εA D ≪≫
          Bicategory.leftUnitor D
  have hU₁ : U₁.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' U.toFunctor (toFunctorIso εU).symm (toFunctorIso ηU)
  obtain ⟨B, ⟨-⟩, ⟨εB⟩⟩ := exists_inverse_of_isEquivalence D
    (@Functor.isEquivalence_trans _ _ _ _ _ _ U₁.toFunctor U'.toFunctor hU₁ hU')
  have eD₁ : D ≅ 𝟙 (regular C) :=
    (Bicategory.leftUnitor D).symm ≪≫ Bicategory.whiskerRightIso εB.symm D ≪≫
      Bicategory.associator B D D ≪≫ Bicategory.whiskerLeftIso B eDD ≪≫ εB
  exact ⟨eD.symm ≪≫ Bicategory.whiskerLeftIso U eD₁ ≪≫ Bicategory.rightUnitor U⟩

/-- An invertible bimodule category that is its own square is `C`, by an equivalence that carries
the square to the multiplication of `C`. -/
theorem exists_unit_of_idempotent {X : FinBimodCat k C C} (c : Composite X X X)
    (hX : ∃ N : FinBimodCat k C C, Nonempty (Composite X N (regular C))) :
    ∃ U : X ⟶ regular C, U.toFunctor.IsEquivalence ∧
      c.IsInduced (leftUnit (regular C)) U U U := by
  obtain ⟨N, ⟨d⟩⟩ := hX
  obtain ⟨a, a', -, ⟨η⟩, ⟨ε⟩⟩ := exists_isAssociator c d d (rightUnit X)
  obtain ⟨U, hU, h⟩ := exists_unitor_equivalence c (𝟙 X)
    (inferInstanceAs (𝟭 X.carrier).IsEquivalence) a'
    (Functor.IsEquivalence.mk' a.toFunctor (toFunctorIso ε).symm (toFunctorIso η))
  exact ⟨U, hU, IsInducedFunctor.of_iso (Bicategory.leftUnitor U) h⟩

end FinBimodCat.Composite

end TensorCat

end
