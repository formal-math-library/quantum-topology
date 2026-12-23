import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Restriction of half-twisted crystals to charts

Half-twisted crystals restrict to the schemes of the points of the gerbe of square roots.  On the
scheme of a point with a smooth algebra a module over the operators is a crystal, and a point has
bounded direct images if those of injective modules, and of their torsion along the ideals that come
from the prestack, vanish in the degrees above one bound.

## Main definitions

* `SatakeTheory.MainEquivalence.onChart`: the restriction to a point.
* `SatakeTheory.MainEquivalence.IsInjectiveCrystal`: the crystals of injective modules.
* `SatakeTheory.MainEquivalence.IsInvariantIdeal`: ideals that come from the prestack.
* `SatakeTheory.MainEquivalence.IsClosedUnderAway`: families of points with their basic open subsets.
* `SatakeTheory.MainEquivalence.HasBoundedImages`: bounded direct images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry ClassicalLanglands LanglandsStatement Limits
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (pointSpec)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k}

/-- Crystals on the scheme of a point. -/
abbrev PointCrystals (w : V.obj) : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w)))

/-- The restriction of half-twisted crystals to the scheme of a point of the gerbe. -/
abbrev onChart (L : StackLine V) (w : (squareRootGerbe L).obj) :
    HoHalfTwisted L ⥤ PointCrystals w :=
  onGerbe L ⋙ chartRestriction w

/-- An ideal of functions at a point *comes from the prestack* if its inverse images along any two
maps from the point agree. -/
def IsInvariantIdeal (w : V.obj) (I : Ideal (V.p.obj w)) : Prop :=
  ∀ ⦃b : V.obj⦄ (m n : w ⟶ b), I.map (V.p.map m).hom = I.map (V.p.map n).hom

/-- A family of points is *closed under localisation* if it contains the basic open subsets of its
members. -/
def IsClosedUnderAway {Λ : Type*} (a : Λ → V.obj) : Prop :=
  ∀ (i : Λ) (f : V.p.obj (a i)), ∃ (j : Λ) (t : a i ⟶ a j),
    letI := (V.p.map t).hom.toRingHom.toAlgebra
    IsLocalization.Away f (V.p.obj (a j))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (w : V.obj) [Algebra.Smooth k (V.p.obj w)]

/-- The crystals of injective modules over the operators. -/
def IsInjectiveCrystal : ObjectProperty (PointCrystals w) := fun E =>
  ∃ J : ModuleCat.{u} (differentialOperators k (V.p.obj w)), Injective J ∧
    Nonempty (E ≅ (crystal k (V.p.obj w)).obj ((DerivedCategory.singleFunctor _ 0).obj J))

/-- A point *has direct images in degrees at most* `d` if the direct images of the torsion of
injective modules along the ideals that come from the prestack have no cohomology in degrees greater
than `d`. -/
def HasBoundedImages (d : ℤ) : Prop :=
  ∀ I : Ideal (V.p.obj w), IsInvariantIdeal w I →
    ∀ {J T : ModuleCat.{u} (differentialOperators k (V.p.obj w))} (ι : T ⟶ J), Injective J →
      Mono ι → (∀ x : J, x ∈ Set.range ι.hom ↔ ∃ n, ∀ f ∈ I ^ n,
        (mulOperator f : differentialOperators k (V.p.obj w)) • x = 0) →
      ∀ {M : StableHomotopy (isStableCategory_qcoh V.deRham)}
        (ε : (chartComplex w).obj M ⟶ (DerivedCategory.singleFunctor _ 0).obj T),
        (∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex w).map φ ≫ ε) →
        ∀ (v : V.obj) [Algebra.Smooth k (V.p.obj v)], V.HasInfinitesimalLifting v →
          ∀ i > d, IsZero ((chartCohomology v i).obj M)

end SatakeTheory.MainEquivalence

end
