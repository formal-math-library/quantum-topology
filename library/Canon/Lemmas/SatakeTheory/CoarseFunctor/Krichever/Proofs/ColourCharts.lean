import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AdjointableCharts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Charts with a generator of the differential operators

An affine open of a smooth proper scheme has an affine chart.  The crystal of differential operators
is generated over the open by one section on the chart.

## Main results

* `SatakeTheory.CoarseFunctor.exists_colourChart`: the chart.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  Functor.LaxMonoidal Functor.OplaxMonoidal
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **A chart for an affine open** of a smooth proper scheme, with a universal section of the
crystal of differential operators. -/
theorem exists_colourChart
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E) (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [IsProper X.obj.hom] {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    {P : ColoursQCoh hm (schemePrestack X.obj).deRham}
    (hP : Nonempty (P ≅ (toColours hm _).obj
      ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj))))) :
    ∃ (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (d : Y ⟶ (schemePrestack (openOver W)).deRham)
      (a : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj ((pullbackColourMap hm (openDeRham W)).obj P)),
      IsStronglyInitial y ∧ IsUniversallyLeftAdjointable d ∧ leftFibrations (Hom.points d) ∧
        (pullbackColourMap hm d).IsUniversalArrowTo a := by
  obtain ⟨p, hp, hp', hpW⟩ := exists_chart_of_isAffineOpen X hW
  have : _root_.IsReduced p.1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨U, y, d, hy, hyp, hd, hd'⟩ := exists_chartAt hpW
  obtain ⟨a, ha⟩ := hE.exists_chartArrow X hp hp' hpW hy (hyp.trans (finiteTypePoints_app p))
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm U
  obtain ⟨j⟩ := hP
  let r := (toColoursPull hm (openDeRham W)).app _ ≪≫
    (pullbackColourMap hm (openDeRham W)).mapIso j.symm
  exact ⟨U, y, d, _, hy, hd, hd', (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff r.hom _).2 (isUniversalArrowTo_hoToColours hm ha))⟩

end SatakeTheory.CoarseFunctor

end
