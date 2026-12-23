import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionFunctor
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ClosedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedMonoidal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedGenerators

/-!
# Exactness of the convolution of framed sheaves

Let `x` be a point of a proper curve.  Convolution of sheaves on the framed prestack of all finite
subsets that contain `x` is exact and preserves coproducts.  For bundles of a connected reductive
group there are compact generators, so there are internal homomorphisms, and they are exact.

## Main definitions and results

* Instances: convolution with a sheaf is triangulated and preserves coproducts, and so are internal
  homomorphisms triangulated.
* `SatakeTheory.CoarseFunctor.FramedConvolution.hasPush`: pushforwards along additions of points.
* `SatakeTheory.CoarseFunctor.FramedConvolution.hasCompactGenerators`: compact generators.
* `SatakeTheory.CoarseFunctor.FramedConvolution.monoidalClosed`: internal homomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
open LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory Limits LanglandsSpectral
open LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours isTriangulatedRightColours
  hasCoproductsColours isTriangulatedColours preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k]

section Colours

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  (Y : Prestack k)

/-- The comparison with the monoidal homotopy category commutes with shifts. -/
@[reducible] def commShiftToColours : (toColours hm Y).CommShift ℤ :=
  (chosenColours hm Y).commShift

attribute [local instance] commShiftToColours

/-- The comparison with the monoidal homotopy category is exact. -/
theorem isTriangulated_toColours : (toColours hm Y).IsTriangulated :=
  (chosenColours hm Y).isTriangulated

attribute [local instance] isTriangulated_toColours

variable {hm Y} in
/-- Compact generators of the triangulated category of sheaves. -/
theorem HasCompactGenerators.of_colours (h : HasCompactGenerators.{u} (ColoursQCoh hm Y)) :
    HasCompactGenerators.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  let F := toColours hm Y
  .of_conservative (A := PUnit) (R := fun _ => F) (fun _ => F.asEquivalence.symm.toAdjunction)
    (fun M hM => (IsZero.iff_id_eq_zero M).2 (F.map_injective ((hM ⟨⟩).eq_of_src _ _))) fun _ => h

end Colours

namespace FramedConvolution

attribute [local instance] commShiftToColours isTriangulated_toColours

variable {X : Over (Spec (CommRingCat.of k))} {x : (algebraPoints X).sections} {W E : Prestack k}
  (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

section Pullbacks

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

instance commShift_map {A B : FramedFamily x} (f : A ⟶ B) :
    ((framedPullbacks hm e he).map f).CommShift ℤ :=
  inferInstanceAs ((pullbackColourMap hm ((framedSpreads x e he).map f)).CommShift ℤ)

instance isTriangulated_map {A B : FramedFamily x} (f : A ⟶ B) :
    ((framedPullbacks hm e he).map f).IsTriangulated :=
  inferInstanceAs (pullbackColourMap hm ((framedSpreads x e he).map f)).IsTriangulated

/-- **Sheaves have pushforwards along additions of points.** -/
theorem hasPush {A : FramedFamily x} {d : A ⟶ FramedFamily.all x} (hd : IsAdjointableMap d.hom)
    (c : ColoursQCoh hm ((framedSpreads x e he).obj A)) :
    HasPush (framedPullbacks hm e he) d c (toColours hm _) :=
  let ⟨_, _, ha⟩ := exists_keepsUniversal_framedPullbacks hm e he hd c
  .of_keepsUniversal ha

/-- Sheaves over the unions of two subsets have pushforwards. -/
theorem hasPush_union [IsProper X.hom] (c) : HasPush (framedPullbacks hm e he)
    (fst (FramedFamily.all x) (FramedFamily.all x) * snd _ _) c (toColours hm _) := by
  rw [FramedFamily.fst_mul_snd_all]
  exact hasPush e he hm
    (.toKind ((FramedFamily.isAdjointable_all x).union (FramedFamily.isAdjointable_all x)) _) c

end Pullbacks

variable {e he} [IsProper X.hom]
  (M : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x))))

/-- Convolution is exact. -/
theorem exists_isTriangulated_tensorRight :
    ∃ _ : (tensorRight M).CommShift ℤ, (tensorRight M).IsTriangulated :=
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  exists_isTriangulated_convolution (framedPullbacks hm e he) (toColours hm _)
    (hasPush_union e he hm) M

instance commShift_tensorRight : (tensorRight M).CommShift ℤ :=
  (exists_isTriangulated_tensorRight M).choose

/-- **Convolution is exact.** -/
instance isTriangulated_tensorRight : (tensorRight M).IsTriangulated :=
  (exists_isTriangulated_tensorRight M).choose_spec

instance commShift_tensorLeft : (tensorLeft M).CommShift ℤ :=
  .ofIso (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ

instance isTriangulated_tensorLeft : (tensorLeft M).IsTriangulated :=
  have := Functor.CommShift.ofIso_compatibility (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
  Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight M).symm

instance preservesCoproducts_right (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorRight M) :=
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have {A B : FramedFamily x} (f : A ⟶ B) :
      PreservesColimitsOfShape (Discrete J) ((framedPullbacks hm e he).map f) :=
    Tori.preservesCoproducts_pullbackColourMap _ J
  preservesColimitsOfShape_convolution (framedPullbacks hm e he) (toColours hm _)
    (hasPush_union e he hm) M

/-- **Convolution preserves coproducts.** -/
instance preservesCoproducts_left (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorLeft M) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M).symm

section Closed

/-- **Internal homomorphisms** of sheaves, if there are compact generators. -/
@[reducible] def monoidalClosed (h : HasCompactGenerators.{u}
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x))))) :
    MonoidalClosed
      (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))
      (isCocomplete_qcoh _)
  have := h.1
  closedOfCompactGenerators h.2.choose_spec.choose_spec.1 h.2.choose_spec.choose_spec.2

variable [MonoidalClosed
  (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x))))]

instance commShift_ihom : (ihom M).CommShift ℤ :=
  (exists_isTriangulated_ihom M).choose

/-- **Internal homomorphisms are exact.** -/
instance isTriangulated_ihom : (ihom M).IsTriangulated :=
  (exists_isTriangulated_ihom M).choose_spec

end Closed

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ W.obj}

/-- **Compact generators** for bundles of a connected reductive group. -/
theorem hasCompactGenerators (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
    (hL : IsPerfectArtinStack (localSystems X W)) (hea : IsAffineMorphism (Prestack.Hom.points e)) :
    HasCompactGenerators.{u}
      (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := quasicategory_dgAlgebra k
  (hasCompactGenerators_framedSpreads_all (hm := isCoCartesianFamily_moduleFamilyProj k) x hη hH hL
    e he hea).of_colours

end FramedConvolution

end SatakeTheory.CoarseFunctor

end
