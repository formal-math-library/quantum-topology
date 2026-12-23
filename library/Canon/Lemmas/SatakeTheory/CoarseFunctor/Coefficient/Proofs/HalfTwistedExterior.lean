import Canon.Lemmas.InfinityCat.UniversalArrowRestriction
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.Cocontinuous
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.HalfTwistedCompact
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Compact half-twisted crystals with a tuple of points

Let `q` be a perfect cover of the prestack of tuples of points, and let a crystal `N` on the tuples
have a universal arrow to its pullback along `q` from a dualisable sheaf.  Then the exterior product
of a compact half-twisted crystal with `N` is compact among the half-twisted crystals with a tuple.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.CoarseFunctor.isCardinalCompact_halfTwistedProd`: compact among all crystals.
* `SatakeTheory.CoarseFunctor.isCardinalCompact_exterior`: exterior products.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne AlgebraicGeometry CategoryTheory.Triangulated.CompactThick
  SatakeTheory.Tori ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- A half-twisted crystal with a parameter is compact if it is compact among all crystals. -/
theorem isCardinalCompact_halfTwistedProd {B T : ClassicalPrestack k} {L : StackLine B}
    {F : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌}
    (hF : SSet.IsCardinalCompact.{u} Cardinal.aleph0 F.1) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 F := by
  have := quasicategory_qcoh ((squareRootGerbe L).prod T).deRham
  have : Quasicategory (halfTwistedProd L T : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  have h : SSet.PreservesSmallColimits.{u} (halfTwistedProd L T).ι :=
    preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L T)
      (prodNegCentre_mul_self (k := .of k) L T)
  exact isCardinalCompact_of_isHomotopyEquivalence_mapSpaceMap
    (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) F)
    (fun K hK p c _ hc => h K hK p c hc) hF

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {Y : Prestack k} {q : Y ⟶ tuplesDeRham X ι}

attribute [local instance] preadditiveColours hasCoproductsColours in
/-- **Exterior products** of compact half-twisted crystals with enough crystals on the tuples of
points are compact. -/
theorem isCardinalCompact_exterior (hq : IsPerfectCover q) {P P' : ColoursQCoh hm Y}
    [ExactPairing P P'] {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
    {θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))}
    (hθ : (pullbackColourMap hm q).IsUniversalArrowTo θ) {B : ClassicalPrestack k} {L : StackLine B}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
    {F : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌}
    (hF : sheafClass F.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) ι) (sheafClass N) *
      pullbackClass (bundlePart X (squareRootGerbe L) ι) (sheafClass A.1)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 F := by
  let w := bundlePart X (squareRootGerbe L) ι
  let p := Tori.tuplePart (X := X) (squareRootGerbe L) ι
  obtain ⟨i⟩ : Nonempty ((hoToColours hm _).obj (hoObj F.1) ≅
      (pullbackColourMap hm p).obj ((hoToColours hm _).obj (hoObj N)) ⊗
        (pullbackColourMap hm w).obj ((hoToColours hm _).obj (hoObj A.1))) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hF.trans (by
      rw [Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap hm,
        RK1.toSkeleton_pullbackColourMap hm]))
  exact isCardinalCompact_halfTwistedProd (isCardinalCompact_of_factorsFiniteSums
    ((factorsFiniteSums.{u} _).prop_of_iso i.symm (factorsFiniteSums_of_isPerfectCover (P' := P')
      hq (isIso_lift_bundlePart X _ ι)
        (factorsFiniteSums_hoToColours (isCardinalCompact_of_halfTwisted hA)) hθ)))

end SatakeTheory.CoarseFunctor

end
