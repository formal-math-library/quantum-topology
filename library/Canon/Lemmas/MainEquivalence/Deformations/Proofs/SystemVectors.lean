import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Sections over tuples with one label

The tuples with one label are the points of the curve.  So a section of a sheaf on local systems
with such a tuple is a section over the curve.

## Main definitions

* `SatakeTheory.MainEquivalence.mapOnFamily`: maps to sheaves from the first factor, on a family.
* `SatakeTheory.MainEquivalence.restrictedCoefficients`: coefficients on another family.
* `SatakeTheory.MainEquivalence.systemVector`: the section over the curve.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {BG S : Prestack k}

/-- The family of local systems over the curve and over the tuples with one label. -/
theorem prodMap_restrictToTuple (σ : S ⟶ localSystems X BG)
    {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}} (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _) :
    prod.map (𝟙 S) g ≫ prod.map σ (𝟙 _) ≫
      restrictToTuple X BG PUnit.{u + 1} ≫ entryValue X BG PUnit.unit =
        prod.map σ (𝟙 _) ≫ universalMap X BG := by
  have h : prod.map (𝟙 S) g ≫ prod.map σ (𝟙 _) ≫ prod.map (𝟙 (localSystems X BG))
      (entryPoint X PUnit.unit) = prod.map σ (𝟙 _) := by
    simp only [prodMap_comp_prodMap, Category.comp_id, Category.id_comp, hg]
  exact (congrArg (fun f => prod.map (𝟙 S) g ≫ prod.map σ (𝟙 _) ≫ f)
    (restrictToTuple_entryValue X BG PUnit.unit)).trans
      (((congrArg (prod.map (𝟙 S) g ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans (congrArg (· ≫ universalMap X BG) h))

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S : Prestack k}

/-- A map to a sheaf from the first factor of a product, on a family. -/
def mapOnFamily {Y Z : Prestack k} (σ : S ⟶ Y) {E : ColoursQCoh hm (prod Y Z)}
    {T : ColoursQCoh hm Y} (γ : E ⟶ (pullbackColourMap hm (prod.fst Y Z)).obj T) :
    (pullbackColourMap hm (prod.map σ (𝟙 Z))).obj E ⟶
      (pullbackColourMap hm (prod.fst S Z)).obj ((pullbackColourMap hm σ).obj T) :=
  (pullbackColourMap hm (prod.map σ (𝟙 Z))).map γ ≫
    (pullbackSquare hm (prod.map_fst σ (𝟙 Z)).symm).hom.app T

/-- A map of coefficients on a family, restricted to another family over the same base. -/
def restrictedCoefficients {P O Y : Prestack k} {u : P ⟶ S} {σ : S ⟶ Y} {ι : P ⟶ O} {f : O ⟶ Y}
    (hu : u ≫ σ = ι ≫ f) {L : ColoursQCoh hm S} {N : ColoursQCoh hm P}
    (l : (pullbackColourMap hm u).obj L ⟶ N) {T : ColoursQCoh hm Y}
    (κ : (pullbackColourMap hm σ).obj T ⟶ L) :
    (pullbackColourMap hm f ⋙ pullbackColourMap hm ι).obj T ⟶ N :=
  (pullbackSquare hm hu).hom.app T ≫ (pullbackColourMap hm u).map κ ≫ l

/-- A section over the tuples with one label, as a section over the curve. -/
def systemVector {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
    (σ : S ⟶ localSystems X BG) {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}}
    (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _) {N : ColoursQCoh hm BG}
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _))).obj ((pullbackColourMap hm
      (restrictToTuple X BG PUnit.{u + 1} ≫ entryValue X BG PUnit.unit)).obj N)) :
    𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj N :=
  restrictVector (colourPullbacks hm) (prodMap_restrictToTuple σ hg)
    (s ≫ ((colourPullbacks hm).comp rfl).hom.app N)

end SatakeTheory.MainEquivalence

end
