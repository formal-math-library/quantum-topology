import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CrystalProducts

/-!
# Tensor products of crystals on charts

On a chart with coordinates the cohomology of the tensor product of a crystal with a family of
crystals that come from modules, projective over the functions, is the tensor product of the
cohomology with the modules, naturally in both, and derivations act by the Leibniz rule.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_chartProducts`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
open DerivedGeometry.SmoothCrystals (functionsModule)
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MonoidalCategory (tensor)

noncomputable section

namespace SatakeTheory.CoarseFunctor.Joint

open ClassicalPrestack SatakeTheory.CoarseFunctor.Frame

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (w : X.obj)
  [Algebra.Smooth k (X.p.obj w)]

/-- The map of de Rham prestacks of a chart. -/
def chartMap : (schemePrestack (smoothSpec k (X.p.obj w)).obj).deRham ⟶ X.deRham :=
  (deRhamMap (pointFunctor X (𝟙 (pointSpec w))) :)

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {J 𝒜 : Type*} [Category* J] [Category* 𝒜]
  {a : 𝒜 ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)}
  {b : J ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)}
  {P : J × 𝒜 ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)}
  (p : P ⋙ toColours hm _ ≅ CategoryTheory.Prod.swap J 𝒜 ⋙
    (a ⋙ toColours hm _).prod (b ⋙ toColours hm _) ⋙ tensor (ColoursQCoh hm _))

/-- The restrictions of tensor products are the tensor products of the restrictions. -/
def chartProductsIso : (P ⋙ hoPull (chartMap w)) ⋙ toColours hm _ ≅
    CategoryTheory.Prod.swap J 𝒜 ⋙ ((a ⋙ hoPull (chartMap w)) ⋙ toColours hm _).prod
      ((b ⋙ hoPull (chartMap w)) ⋙ toColours hm _) ⋙ tensor (ColoursQCoh hm _) :=
  productsMapIso (toColoursPull hm (chartMap w))
    (Functor.Monoidal.μNatIso (pullbackColourMap hm (chartMap w))).symm p

variable {w}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
  {κ : J ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj w))}
  (hκ : ∀ j, Module.Projective (X.p.obj w) (κ.obj j))
  {d : ℤ} (β : b ⋙ chartRestriction w ≅ κ ⋙ singleFunctor _ d ⋙ crystal k (X.p.obj w))
  {i i' : ℤ} (hi : i' + d = i)

include c hκ β p hi

/-- **The cohomology of tensor products of crystals on a chart** with a family of flat modules. -/
theorem exists_chartProducts :
    ∃ τ : ∀ (j : J) (F : 𝒜), (chartCohomology w i').obj (a.obj F) →+ κ.obj j →+
        (chartCohomology w i).obj (P.obj (j, F)),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x (y : κ.obj j),
        (chartCohomology w i).map (P.map ((f, g) : (j, F) ⟶ (j', F'))) (τ j F x y) =
          τ j' F' ((chartCohomology w i').map (a.map g) x) (κ.map f y)) ∧
      ∀ j F, IsOperatorProduct (τ j F) := by
  let a' : 𝒜 ⥤ SpecCrystals k (X.p.obj w) := a ⋙ hoPull (chartMap w)
  let b' : J ⥤ SpecCrystals k (X.p.obj w) := b ⋙ hoPull (chartMap w)
  let P' : J × 𝒜 ⥤ SpecCrystals k (X.p.obj w) := P ⋙ hoPull (chartMap w)
  let β' : b' ≅ κ ⋙ singleFunctor _ d ⋙ specCrystal k (X.p.obj w) := β
  let p' : P' ⋙ toColours hm _ ≅ CategoryTheory.Prod.swap J 𝒜 ⋙ (a' ⋙ toColours hm _).prod
    (b' ⋙ toColours hm _) ⋙ tensor (ColoursQCoh hm _) := chartProductsIso w hm p
  exact exists_crystalProducts c hm β' p' hi hκ

end SatakeTheory.CoarseFunctor.Joint

end
