import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CrystalRoofs

/-!
# Maps of products on chains of loops

Products of crystals of stable systems on chains of loops vanish off the chains of given levels if
the gaps between the levels are large.  So maps out of them are maps over these chains.

## Main results

* `SatakeTheory.OneLabel.bijective_loopPair`, `SatakeTheory.OneLabel.bijective_loopTriple`.
-/

noncomputable section

universe u v w x y

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSatake MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open LanglandsSpectral (sheafColours toSheafColours colourPullback)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)}
  (L : LatticeCrystals ρ hP) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

/-- The sheaf of a stable system on pairs of bundles. -/
@[reducible] def loopColour (A : (eventually R F P).FullSubcategory) :
    sheafColours (loopPrestack k H (Fin 2)).deRham :=
  (toSheafColours _).obj
    ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A)

/-- The sheaf of a stable system vanishes off the loops of its lowest level. -/
theorem supportedColours_loopColour (A : (eventually R F P).FullSubcategory) :
    supportedColours ρ (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 (LevelFunctors.start A)
      (loopColour L A) :=
  supportedColours_toSheafColours (mem_zeroCrystals_iff.2 ((mem_zeroCrystals_iff.1
    ((L.spread _ 0 1 _).property ⟨_, LevelFunctors.mem le_rfl⟩)).of_iso
      ((L.levelFunctors _ 0 1).compare A _ le_rfl).symm))

/-- **Maps out of products of two** are maps over the chains of given levels. -/
theorem bijective_loopPair {l : Fin 3 → ℕ} {A B : (eventually R F P).FullSubcategory}
    (hA : l 1 + LevelFunctors.start A ≤ l 0) (hB : l 2 + LevelFunctors.start B ≤ l 1)
    (X : sheafColours (loopPrestack k H (Fin 3)).deRham) :
    Function.Bijective ((colourPullback (deRhamMap (restrictPointsι (loopPrestack k H (Fin 3))
      (hasLevels ρ l) hasLevels_of_hom))).map :
        ((colourPullback (deRhamMap (bundlePair k H 0 1))).obj (loopColour L A) ⊗
          (colourPullback (deRhamMap (bundlePair k H 1 2))).obj (loopColour L B) ⟶ X) → _) :=
  bijective_colourPullback_map (cutOut_hasLevels ρ l) hasLevels_of_hom
    (zeroColours_pairProduct hA hB (supportedColours_loopColour L A)
      (supportedColours_loopColour L B)) X

/-- **Maps out of products of three** are maps over the chains of given levels. -/
theorem bijective_loopTriple {l : Fin 4 → ℕ} {A B D : (eventually R F P).FullSubcategory}
    (hA : l 1 + LevelFunctors.start A ≤ l 0) (hB : l 2 + LevelFunctors.start B ≤ l 1)
    (hD : l 3 + LevelFunctors.start D ≤ l 2)
    (X : sheafColours (loopPrestack k H (Fin 4)).deRham) :
    Function.Bijective ((colourPullback (deRhamMap (restrictPointsι (loopPrestack k H (Fin 4))
      (hasLevels ρ l) hasLevels_of_hom))).map :
        (((colourPullback (deRhamMap (bundlePair k H 0 1))).obj (loopColour L A) ⊗
          (colourPullback (deRhamMap (bundlePair k H 1 2))).obj (loopColour L B)) ⊗
            (colourPullback (deRhamMap (bundlePair k H 2 3))).obj (loopColour L D) ⟶ X) → _) :=
  bijective_colourPullback_map (cutOut_hasLevels ρ l) hasLevels_of_hom
    (zeroColours_tripleProduct hA hB hD (supportedColours_loopColour L A)
      (supportedColours_loopColour L B) (supportedColours_loopColour L D)) X

end SatakeTheory.OneLabel

end
