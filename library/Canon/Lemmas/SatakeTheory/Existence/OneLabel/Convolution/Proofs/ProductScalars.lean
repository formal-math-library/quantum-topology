import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CrystalScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.FactorScalars

/-!
# Scalars and products of pullbacks of crystals

Maps from the product of the pullbacks of two crystals to the pullback of a third one, as sheaves,
turn multiplication of a factor by a scalar into that of the product.

## Main results

* `SatakeTheory.map_crystalScalar_whiskerRight_comp`, `SatakeTheory.map_crystalScalar_whiskerLeft_comp`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry MonoidalCategory InfinityCat
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsSpectral (sheafColours toSheafColours colourPullback
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory

open OneLabel (Crystals crystalPullback crystalScalar crystalPullback_map_crystalScalar)

section

variable {D : Type*} [Category* D] [MonoidalCategory D] {A B C A' B' C' : D}
  {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {a' : A' ⟶ A'} {c' : C' ⟶ C'}

/-- Endomorphisms that pass through products do so after isomorphisms. -/
theorem whiskerRight_comp_of_iso (i : A ≅ A') (j : B ≅ B') (l : C ≅ C')
    (ha : a ≫ i.hom = i.hom ≫ a') (hc : c ≫ l.hom = l.hom ≫ c')
    (h : ∀ x : A' ⊗ B' ⟶ C', a' ▷ B' ≫ x = x ≫ c') (x : A ⊗ B ⟶ C) : a ▷ B ≫ x = x ≫ c := by
  have e := h ((i.inv ⊗ₘ j.inv) ≫ x ≫ l.hom)
  have h' : a' = i.inv ≫ a ≫ i.hom := by rw [ha, Iso.inv_hom_id_assoc]
  have h'' : c' = l.inv ≫ c ≫ l.hom := by rw [hc, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (i.inv ⊗ₘ j.inv), ← cancel_mono l.hom]
  simpa [h', h'', MonoidalCategory.tensorHom_def, whisker_exchange_assoc] using e

/-- Endomorphisms of the second factor that pass through products. -/
theorem whiskerLeft_comp_of_braided [BraidedCategory D]
    (h : ∀ x : B ⊗ A ⟶ C, b ▷ A ≫ x = x ≫ c) (x : A ⊗ B ⟶ C) : A ◁ b ≫ x = x ≫ c := by
  have e := h ((β_ A B).inv ≫ x)
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, Category.assoc, cancel_epi] at e
  exact e

end

variable {k : Type u} [Field k] [CharZero k] {S T₁ T₂ T₃ : ClassicalPrestack k}
  {F₁ : S.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {F₂ : S.toBasedCategory ⥤ᵇ T₂.toBasedCategory}
  {F₃ : S.toBasedCategory ⥤ᵇ T₃.toBasedCategory} {M : Crystals T₁} {N : Crystals T₂}
  {K : Crystals T₃}

/-- The pullback of a crystal as a sheaf. -/
def pullbackColourIso (F : S.toBasedCategory ⥤ᵇ T₁.toBasedCategory) (M : Crystals T₁) :
    (colourPullback (deRhamMap F)).obj ((toSheafColours _).obj M) ≅
      (toSheafColours _).obj ((crystalPullback F).obj M) :=
  (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).app M

/-- Multiplication by a scalar on the pullback of a crystal, as a sheaf. -/
theorem map_crystalScalar_comp_iso (F : S.toBasedCategory ⥤ᵇ T₁.toBasedCategory) (M : Crystals T₁)
    (c : k) : (colourPullback (deRhamMap F)).map
        ((toSheafColours _).map ((crystalScalar T₁ c).app M)) ≫ (pullbackColourIso F M).hom =
      (pullbackColourIso F M).hom ≫
        (toSheafColours _).map ((crystalScalar S c).app ((crystalPullback F).obj M)) := by
  rw [← crystalPullback_map_crystalScalar]
  exact (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).hom.naturality _

/-- **Multiplication of a factor by a scalar** is that of the product, for products of pullbacks. -/
theorem map_crystalScalar_whiskerRight_comp (c : k)
    (x : (colourPullback (deRhamMap F₁)).obj ((toSheafColours _).obj M) ⊗
      (colourPullback (deRhamMap F₂)).obj ((toSheafColours _).obj N) ⟶
        (colourPullback (deRhamMap F₃)).obj ((toSheafColours _).obj K)) :
    (colourPullback _).map ((toSheafColours _).map ((crystalScalar T₁ c).app M)) ▷ _ ≫ x =
      x ≫ (colourPullback _).map ((toSheafColours _).map ((crystalScalar T₃ c).app K)) :=
  whiskerRight_comp_of_iso _ (pullbackColourIso F₂ N) _
    (map_crystalScalar_comp_iso F₁ M c) (map_crystalScalar_comp_iso F₃ K c)
    (fun x => whiskerRight_sectionScalar_comp x c) x

/-- The same for the second factor. -/
theorem map_crystalScalar_whiskerLeft_comp (c : k)
    (x : (colourPullback (deRhamMap F₁)).obj ((toSheafColours _).obj M) ⊗
      (colourPullback (deRhamMap F₂)).obj ((toSheafColours _).obj N) ⟶
        (colourPullback (deRhamMap F₃)).obj ((toSheafColours _).obj K)) :
    _ ◁ (colourPullback _).map ((toSheafColours _).map ((crystalScalar T₂ c).app N)) ≫ x =
      x ≫ (colourPullback _).map ((toSheafColours _).map ((crystalScalar T₃ c).app K)) :=
  whiskerLeft_comp_of_braided (map_crystalScalar_whiskerRight_comp c) x

end SatakeTheory

end
