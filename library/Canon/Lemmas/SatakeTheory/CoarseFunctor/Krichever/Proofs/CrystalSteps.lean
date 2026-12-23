import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleSteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalOfPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CurvePoles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleFractions

/-!
# Steps of the crystals of operators with poles

Allowing a pole of one order more at a point of a curve adds the crystal that represents vectors at
the point.

## Main result

* `SatakeTheory.CoarseFunctor.hasSteps_poleCrystals`: the steps.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat Opposite SSet Pretriangulated
open DerivedGeometry.SmoothCrystals (operatorSections)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory openDeRham)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours monoidalPreadditiveColours linearColours monoidalLinearColours
  hasShiftColours hasZeroObjectColours additiveShiftColours pretriangulatedColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
  (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)} (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)
  {σ : Γ(X.obj.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ σ s δ) (hσ : σ s = PowerSeries.X)

include hR in
/-- The crystals of operators with different bounds for the poles agree on the complement of the
point. -/
theorem isIso_pullback_poleModules {a b : ℤ} (h : a ≤ b) :
    IsIso ((pullbackColourMap hm (openDeRham W₀)).map ((colourOf hm E X).map
      ((poleModules hs.ge h₀ h₁).map (homOfLE h)))) := by
  refine isIso_openColour hR h₀ (gluedMap h₀ h₁ (polePower_mul hs.ge h)) ?_
  have := isIso_operatorSections_gluedFst h₀ h₁ (polePower hs.ge a)
  have := isIso_operatorSections_gluedFst h₀ h₁ (polePower hs.ge b)
  have e : gluedMap h₀ h₁ (polePower_mul hs.ge h) ≫ gluedFst h₀ h₁ (polePower hs.ge b) =
      gluedFst h₀ h₁ (polePower hs.ge a) :=
    (gluedMap_fst h₀ h₁ (polePower_mul hs.ge h)).trans (by rw [timesOperator_one, Category.comp_id])
  have : IsIso ((operatorSections W₀).map (gluedMap h₀ h₁ (polePower_mul hs.ge h)) ≫
      (operatorSections W₀).map (gluedFst h₀ h₁ (polePower hs.ge b))) := by
    rw [← Functor.map_comp, e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((operatorSections W₀).map (gluedFst h₀ h₁ (polePower hs.ge b)))

/-- **Raising the bound for the poles** by one adds the crystal of the point. -/
theorem hasSteps_poleCrystals (hW₀ : (W₀ : Set X.obj.left) = {ratPointImage x.hom}ᶜ)
    {t : ColoursQCoh hm (schemePrestack X.obj).deRham} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj t}
    (hu : ∀ c, Function.Bijective fun φ : t ⟶ c => u ≫ (pullbackColourMap hm z).map φ) :
    (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hσ).HasSteps u := by
  obtain ⟨_, ht⟩ := isIso_and_isZero_of_universal hz hW₀ hu
  exact fun {_ _} => PoleVectors.hasSteps_of_isZero (J := pullbackColourMap hm (openDeRham W₀)) _
    (bijective_coef_poleCrystals hR hz h₀ h₁ hW hx hs hδ hσ)
    (fun h => isIso_pullback_poleModules hR h₀ h₁ hs (neg_le_neg h))
    (fun K h h' => isZero_of_isZero_pullback hz hW₀ h h') hu ht

end SatakeTheory.CoarseFunctor

end
