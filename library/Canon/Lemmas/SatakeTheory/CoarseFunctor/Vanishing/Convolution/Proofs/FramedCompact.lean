import Canon.Lemmas.CategoryTheory.Monoidal.CompactPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.CompactProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointColours

/-!
# Convolution of compact framed sheaves

Let `x` be a point of a complete curve.  Convolution products of compact sheaves on framed bundles
near finite subsets that contain `x` are compact.  So internal homomorphisms out of compact sheaves
preserve coproducts.  For a family of coordinates this follows for all members if the largest one is
compact.  Compact sheaves over tuples give compact framed sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.FramedConvolution.factorsFiniteSums_framedColours`
* `SatakeTheory.CoarseFunctor.FramedConvolution.factorsFiniteSums_le_keepsCompact`
* `SatakeTheory.CoarseFunctor.FramedConvolution.preservesCoproducts_ihom`,
  `SatakeTheory.CoarseFunctor.FramedConvolution.preservesCoproducts_ihom_obj`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsStatement LanglandsSpectral.RankOne LanglandsTheory MonoidalCategory
  CategoryTheory.Triangulated.CompactThick
open DerivedGeometry.Prestack (IsPerfectArtinStack algebraPoints pullbackColourMap
  isStableCategory_qcoh isCocomplete_qcoh preservesSmallColimits_underlyingPullback_field)

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedConvolution

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  hasCoproductsColours isTriangulated_pullbackColourMap isTriangulatedColours
  Tori.preservesCoproducts_pullbackColourMap commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {W E : Prestack k} {e : E ⟶ W} {he : SSet.leftFibrations (Prestack.Hom.points e)} {H : Type u}
  [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X W))
  (hea : IsAffineMorphism (Prestack.Hom.points e))

include hη hH hL hea

/-- **Framed sheaves of compact sheaves over tuples are compact.** -/
theorem factorsFiniteSums_framedColours (ι : Type u) [Finite ι] [Nonempty ι]
    {M : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W ι))}
    (hM : factorsFiniteSums.{u} _ M) :
    factorsFiniteSums.{u} _ ((framedColours (x := x) e he ι).obj M) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S, ⟨a⟩, hS⟩ : ∃ S, Nonempty (hoPull (forgetTuples (x := x) ι e he) ⊣ S) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) S :=
    ((hasCocontinuousPush_forgetPoint_tuples x ι hη hH hL e he hea (hm := hm)).comp
      (.of_iso (tuplesSpreadIso X W ι))).exists_rightAdjoint
  have (Y : Prestack k) := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh _)
  have hP {Y Z : Prestack k} (f : Y ⟶ Z) (J : Type u) :
      PreservesColimitsOfShape (Discrete J) (hoPull f) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  have : S.Additive := a.right_adjoint_additive
  exact Triangulated.factorsFiniteSums_obj (tuplesPushAdjunction e he ι)
    (Triangulated.factorsFiniteSums_obj a hM)

/-- **Convolution products of compact sheaves are compact.** -/
theorem factorsFiniteSums_le_keepsCompact :
    factorsFiniteSums.{u}
        (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) ≤
      keepsCompact.{u} _ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) (isCocomplete_qcoh _)
  let A (n : ULift.{u} ℕ) := tuples x (ULift.{u} (Fin (n.down + 1)))
  have hE (n) (c) := hasPush e he hm (d := toAll (A n))
    (.toKind ((isAdjointable_point x).union (SubsetFamily.isAdjointable_tuples X _)) _) c
  have hF {A B : FramedFamily x} (f : A ⟶ B) (J : Type u) :
      PreservesColimitsOfShape (Discrete J) ((framedPullbacks hm e he).map f) :=
    Tori.preservesCoproducts_pullbackColourMap ((framedSpreads x e he).map f) J
  refine CoarseFunctor.factorsFiniteSums_le_keepsCompact
    (L := fun n => pushFunctor (F := framedPullbacks hm e he) (hE n))
    (R := fun n => toColours hm _ ⋙ pullbackColourMap hm ((framedSpreads x e he).map (toAll (A n))))
    (fun n => pushAdjunction (F := framedPullbacks hm e he) (hE n)) (fun M hM => ?_) (fun n => ?_)
    fun n m K K' hK hK' => ?_
  · exact IsZero.of_full_of_faithful_of_isZero (toColours hm _) M
      (isZero_of_framedTuples x e he hM)
  · exact (generatesAlong_framedTuples x _ hη hH hL e he hea).hasCompactGenerators
      (hasCompactGenerators_index x _)
  · exact HasPush.factorsFiniteSums_tensor (F := framedPullbacks hm e he) (hE n K) (hE m K')
      (factorsFiniteSums_framedTuples x _ _ hη hH hL e he hea hK hK')

variable [MonoidalClosed
  (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))))]

/-- Internal homomorphisms preserve coproducts if products with compact sheaves are compact. -/
theorem preservesCoproducts_ihom_of_keepsCompact {A : StableHomotopy
      (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))} (hA : keepsCompact.{u} _ A)
    (J : Type u) : PreservesColimitsOfShape (Discrete J) (ihom A) :=
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) (isCocomplete_qcoh _)
  CoarseFunctor.preservesCoproducts_ihom_of_keepsCompact (hasCompactGenerators hη hH hL hea) hA J

/-- **Internal homomorphisms out of compact sheaves preserve coproducts.** -/
theorem preservesCoproducts_ihom {A : StableHomotopy
      (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (hA : factorsFiniteSums.{u} _ A) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (ihom A) :=
  preservesCoproducts_ihom_of_keepsCompact hη hH hL hea
    (factorsFiniteSums_le_keepsCompact hη hH hL hea _ hA) J

/-- **Internal homomorphisms out of the members of a family of coordinates** preserve coproducts if
the largest member is compact. -/
theorem preservesCoproducts_ihom_obj {ι : Type*} [DecidableEq ι] [Fintype ι] {F : CoordinateFamily
      (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) ι}
    (hF : factorsFiniteSums.{u} _ (F.obj Finset.univ)) (I : Finset ι) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (ihom (F.obj I)) :=
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) (isCocomplete_qcoh _)
  preservesCoproducts_ihom_of_keepsCompact hη hH hL hea
    (F.keepsCompact_obj (factorsFiniteSums_le_keepsCompact hη hH hL hea _ hF) I) J

end SatakeTheory.CoarseFunctor.FramedConvolution
