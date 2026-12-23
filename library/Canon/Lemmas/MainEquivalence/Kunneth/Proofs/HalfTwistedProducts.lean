import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.HalfTwistedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.BunGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.GeneratingObjects
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits

/-!
# Exterior products of half-twisted crystals

The exterior products of half-twisted crystals on the stack of bundles with crystals on the tuples
of points of the curve satisfy the Künneth formula and generate the half-twisted crystals on bundles
with a tuple of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `MainEquivalence.isExteriorProduct_halfTwisted`, `MainEquivalence.isGeneratingProduct_halfTwisted`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor AlgebraicGeometry LanglandsStatement ClassicalLanglands SatakeTheory.Tori
  SatakeTheory.ModuleFibre
open CartesianMonoidalCategory (fst snd lift lift_fst_comp_snd_comp)
open InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero isZero_zero)
open scoped ZeroObject

noncomputable section

namespace MainEquivalence

section Base

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The exterior products of half-twisted crystals are exterior products. -/
theorem isExteriorProduct_halfTwisted {B : ClassicalPrestack k} {L : StackLine B}
    {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {m}
    (hm' : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct m)
    {b : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (hb : b ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ m) :
    IsExteriorProduct hm (bundlePart X (squareRootGerbe L) ι) (tuplePart (squareRootGerbe L) ι)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) (halfTwisted L).ι
      (halfTwistedProd L _).ι b := by
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  have e : halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι =
      (halfTwisted L).ι ≫ underlyingPullback (bundlePart X (squareRootGerbe L) ι) :=
    Subcomplex.lift_ι _ _
  rw [e] at hb
  have h : PreservesColimitsInEachVariable.{u} (b ≫ (halfTwistedProd L _).ι) := by
    rw [hb, lift_fst_comp_snd_comp]
    exact (preservesColimitsInEachVariable_qcoh_of_field hm _ hm').tensorHom_comp
      (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
        (preservesSmallColimits_underlyingPullback_field (bundlePart X (squareRootGerbe L) ι)))
  refine ⟨isIso_lift_bundlePart X (squareRootGerbe L) ι, ⟨m, hm', hb⟩,
    ⟨isCocomplete_halfTwisted L, preservesSmallColimits_halfTwisted_ι L,
      (OneLabel.full_faithful_fullSubcomplex_ι _).1, (OneLabel.full_faithful_fullSubcomplex_ι _).2⟩,
    ⟨isCocomplete_halfTwistedProd L _, preservesSmallColimits_negatedSheaves_ι
      (prodNegCentre (k := .of k) L _) (prodNegCentre_mul_self (k := .of k) L _),
      (OneLabel.full_faithful_fullSubcomplex_ι _).1, (OneLabel.full_faithful_fullSubcomplex_ι _).2⟩,
    ⟨fun y => Generation.preservesSmallColimits_of_comp_ι _ _ (h.1 y),
      fun x => Generation.preservesSmallColimits_of_comp_ι _ _ (h.2 x)⟩, fun K hK => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj y = K :=
    SSet.Truncated.HomotopyCategory.mk_surjective K
  have hy := (StableHomotopy.isCardinalCompact_iff.{u, u + 1} (hC := isStableCategory_qcoh _)
    (isCocomplete_qcoh _) y.1).1 (isCardinalCompact_of_halfTwisted
      ((StableHomotopy.isCardinalCompact_iff (hC := isStableCategory_halfTwisted L)
        (isCocomplete_halfTwisted L) y).2 hK))
  exact hy

end Base

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))} {ι : Type u} [Finite ι] [Nonempty ι]
  (hG : HopfAlgebra.IsReductive k (A := H)) {m}
  (hm' : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct m)
  {b : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X ι)}
  (hb : b ≫ (halfTwistedProd L _).ι = lift
    (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
    (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ m)

include hG hm' hb

/-- **Exterior products of half-twisted crystals detect zero objects.** -/
theorem isZero_of_halfTwistedProducts
    {F : StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X ι))}
    (hF : ∀ M K (f : ((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b).obj M).obj K ⟶ F),
        f = 0) : IsZero F := by
  obtain ⟨b', hb', h⟩ := exists_exteriorPairs hm'
  obtain rfl : b = b' := (cancel_mono (halfTwistedProd L _).ι).1 (hb.trans hb'.symm)
  choose _ _ using StableHomotopy.exists_isTriangulated_map₂_obj
    (hA := isStableCategory_qcoh (tuplesDeRham X ι)) (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L (pointsStack X ι))
    (isExteriorProduct_halfTwisted hm' hb).preservesColimits
  let P := StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L (pointsStack X ι)) b
  have : IsIso (0 : F ⟶ 0) := isIso_of_generatesUnderColimits.{u, u + 1}
    (hC := isStableCategory_halfTwistedProd L (pointsStack X ι))
    (fun x : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι)) ×
      StableHomotopy (isStableCategory_halfTwisted L) => (P.obj x.1).obj x.2)
    ((generatesUnderColimits_twistedExteriorCrystals hG L ι).mono fun x hx =>
      have ⟨N, B, ⟨e⟩⟩ := h x hx
      ⟨(hoObj N, hoObj B), ⟨e⟩⟩)
    (fun x n => ⟨(x.1, x.2⟦n⟧), ⟨((P.obj x.1).commShiftIso n).app x.2⟩⟩) (0 : F ⟶ 0)
    fun x => ⟨fun f g _ => (hF _ _ f).trans (hF _ _ g).symm,
      fun f => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : F ⟶ 0))

/-- **Exterior products of half-twisted crystals generate** the half-twisted crystals on bundles
with a tuple of points. -/
theorem isGeneratingProduct_halfTwisted (hL : IsDetLine L) :
    IsGeneratingProduct hm (bundlePart X (squareRootGerbe L) ι) (tuplePart (squareRootGerbe L) ι)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) (halfTwisted L).ι
      (halfTwistedProd L _).ι b where
  toIsExteriorProduct := isExteriorProduct_halfTwisted hm' hb
  locallySmall_sheaves := by
    obtain ⟨_, h⟩ := (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
    exact locallySmallColours_of_isPresentable hm h
  hasCompactGenerators := StableHomotopy.hasCompactGenerators.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (Joint.isCompactlyGenerated_halfTwisted hG L hL)
  locallySmall := by
    obtain ⟨_, h⟩ := exists_isPresentable_halfTwistedProd hG L ι
    exact locallySmall_hoFunctor h.2.1
  isZero F hF := isZero_of_halfTwistedProducts hG hm' hb hF

end MainEquivalence
