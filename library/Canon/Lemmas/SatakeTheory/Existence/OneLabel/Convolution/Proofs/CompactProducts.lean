import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ComponentProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphTriples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ProductMaps

/-!
# Maps of products of the sheaves of Satake objects on graphs

Products of two or three of the sheaves of Satake objects on graphs come from compact crystals that
vanish off the graphs of loops, and they have no low maps to the sheaves of composites of graphs.

## Main results

* `SatakeTheory.OneLabel.hasCompactMaps_pair`: products of two sheaves.
* `SatakeTheory.OneLabel.hasCompactMaps_triple`: products of three sheaves.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  MonoidalCategory
open DerivedGeometry.Prestack (schemeDeRham)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsSpectral (toSheafColours colourPullback)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  isEquivalence_toSheafColours

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((schemeDeRham k).map f.hom))).toFunctor))
  (hext : KeepsExternalProducts E) {A B D F : ρ.SatakeCategory P} {a b c e : ℕ}

include hH hρ hdec hE hloc hpull hext

/-- **Products of the sheaves of two objects on graphs** come from compact crystals on the pairs of
graphs of loops, without low maps to the sheaves of composites. -/
theorem hasCompactMaps_pair (hA : b + satakeLevel ρ P A ≤ c) (hB : a + satakeLevel ρ P B ≤ b)
    (hD : a + satakeLevel ρ P D ≤ c) : HasCompactMaps (pairLocus ρ a b c)
      ((colourPullback ((schemeDeRham k).map prod.fst)).obj (satakeValue P E A hA) ⊗
        (colourPullback ((schemeDeRham k).map prod.snd)).obj (satakeValue P E B hB))
      ((colourPullback ((schemeDeRham k).map (graphComp ρ a b c))).obj (satakeValue P E D hD)) := by
  have hab := (Nat.le_add_right _ _).trans hB
  have hbc := (Nat.le_add_right _ _).trans hA
  have i := (toSheafColours (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham
    ).objObjPreimageIso ((colourPullback ((schemeDeRham k).map prod.fst)).obj
      (satakeValue P E A hA) ⊗ (colourPullback ((schemeDeRham k).map prod.snd)).obj
        (satakeValue P E B hB))
  have i' := (toSheafColours (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham
    ).objObjPreimageIso ((colourPullback ((schemeDeRham k).map (graphComp ρ a b c))).obj
      (satakeValue P E D hD))
  have h := isModuleCrystal_pair hext i
  exact ⟨_, _, ⟨i⟩, ⟨i'⟩, h.mem_zeroCrystals hE, h.factorsFiniteSums hE,
    subsingleton_hom_pair hext i hH hρ hdec hE hloc hpull hab hbc
      (windowModules_member hbc (Nat.le_sub_of_add_le' hA))
      (windowModules_member hab (Nat.le_sub_of_add_le' hB)) i'⟩

/-- **Products of the sheaves of three objects on graphs** come from compact crystals on the triples
of graphs of loops, without low maps to the sheaves of composites. -/
theorem hasCompactMaps_triple (hA : c + satakeLevel ρ P A ≤ e) (hB : b + satakeLevel ρ P B ≤ c)
    (hD : a + satakeLevel ρ P D ≤ b) (hF : a + satakeLevel ρ P F ≤ e) :
    HasCompactMaps (tripleLocus ρ a b c e)
      (((colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.fst))).obj (satakeValue P E A hA) ⊗
        (colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.snd))).obj
          (satakeValue P E B hB)) ⊗
            (colourPullback ((schemeDeRham k).map prod.snd)).obj (satakeValue P E D hD))
      ((colourPullback ((schemeDeRham k).map (prod.map (graphComp ρ b c e) (𝟙 _) ≫
        graphComp ρ a b e))).obj (satakeValue P E F hF)) := by
  have hab := (Nat.le_add_right _ _).trans hD
  have hbc := (Nat.le_add_right _ _).trans hB
  have hce := (Nat.le_add_right _ _).trans hA
  have i := (toSheafColours (schemePrestack
    ((graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham).objObjPreimageIso
      (((colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.fst))).obj (satakeValue P E A hA) ⊗
        (colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.snd))).obj
          (satakeValue P E B hB)) ⊗
            (colourPullback ((schemeDeRham k).map prod.snd)).obj (satakeValue P E D hD))
  have i' := (toSheafColours (schemePrestack
    ((graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham).objObjPreimageIso
      ((colourPullback ((schemeDeRham k).map (prod.map (graphComp ρ b c e) (𝟙 _) ≫
        graphComp ρ a b e))).obj (satakeValue P E F hF))
  have h := isModuleCrystal_triple hext i
  exact ⟨_, _, ⟨i⟩, ⟨i'⟩, h.mem_zeroCrystals hE, h.factorsFiniteSums hE,
    subsingleton_hom_triple hext i hH hρ hdec hE hloc hpull hab hbc hce
      (windowModules_member hce (Nat.le_sub_of_add_le' hA))
      (windowModules_member hbc (Nat.le_sub_of_add_le' hB))
      (windowModules_member hab (Nat.le_sub_of_add_le' hD)) i'⟩

end SatakeTheory.OneLabel

end
