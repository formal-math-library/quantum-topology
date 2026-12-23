import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Thick classes and representations

The sheaves of the irreducible representations of a reductive group detect zero on its classifying
stack.  So a thick class that contains the images of the sheaves of representations under a functor
that preserves colimits contains the images of all dualisable sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_of_hasWeights`: weights detect zero.
* `SatakeTheory.CoarseFunctor.prop_map_of_dualisable`: thick classes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.Tori LanglandsSpectral.RankOne
open Limits (IsZero)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours commShiftPullback commShiftRightColours hasCoproductsColours

section Detection

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Weights detect zero** on the stack itself. -/
theorem isZero_of_hasWeights {B : Prestack k} {L : Type*} {x : L → ColoursQCoh hm B}
    (hx : HasWeights B fun l => toSkeleton (x l)) {W : ColoursQCoh hm B}
    (hW : ∀ l (n : ℤ) (f : (x l)⟦n⟧ ⟶ W), f = 0) : IsZero W := by
  have : IsIso (prod.lift (𝟙 B) (toPoint B)) := ⟨prod.fst B (point k), prod.lift_fst _ _,
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (toPoint_ext _ _)⟩
  have hid (c : SheafClasses B) : pullbackClass (𝟙 B) c = c := by
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq c
    rw [pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  refine (hx (𝟙 B) (toPoint B) (isPointwiseEquivalence_of_isIso _) x fun l =>
    (hid _).symm).isZero W fun l M => ?_
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_unitShifts (hm := hm) M
  let p := pullbackColourMap hm (toPoint B)
  let Φ : ColoursQCoh hm (point k) ⥤ ColoursQCoh hm B := p ⋙ tensorRight (x l)
  have := preservesCoproducts_pullbackColourMap (hq := hm) (toPoint B) J
  have := preservesCoproducts_tensorRight (x l) J
  have h := Limits.isColimitCofanMkObjOfIsColimit Φ _ i hi
  have e : Φ.obj (𝟙_ _) ≅ x l := whiskerRightIso (Functor.Monoidal.εIso p).symm _ ≪≫ λ_ _
  refine ⟨fun f g => h.hom_ext fun ⟨j⟩ => ?_⟩
  let e' := (Φ.commShiftIso (n j)).app (𝟙_ _) ≪≫ (shiftFunctor _ (n j)).mapIso e
  exact (cancel_epi e'.inv).1 ((hW l _ _).trans (hW l _ _).symm)

end Detection

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- **Thick classes and representations**: a thick class that contains the images of the sheaves of
representations contains those of all dualisable sheaves. -/
theorem prop_map_of_dualisable (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {C : SSet.{u + 1}} {hC : IsStableCategory C} {Φ : (QCoh B : SSet.{u + 1}) ⟶ C}
    (hΦ : SSet.PreservesSmallColimits.{u} Φ) (P : ObjectProperty (StableHomotopy hC))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h : ∀ (V : FDComod.{u, u} k H) {x : (QCoh B : SSet.{u + 1}) _⦋0⦌},
      IsRepresentationClass η (degreeZero V) (sheafClass x) → P (hoObj (Φ.app _ x)))
    {K : (QCoh B : SSet.{u + 1}) _⦋0⦌} (hK : sheafClass K ∈ dualisableClasses B) :
    P (hoObj (Φ.app _ K)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hH.1
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨L, V, x, -, hV, -, hx, hw⟩ := exists_hasWeights_of_simples hH hη
  choose y hy using fun l => exists_sheafClass_eq (toSkeleton (x l))
  have hc {K : (QCoh B : SSet.{u + 1}) _⦋0⦌} {o o' : sheafColours B}
      (p : Nonempty (ExactPairing o o')) (e : sheafClass K = toSkeleton o) :
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 K := by
    obtain ⟨_⟩ := p
    obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e
    exact isCardinalCompact_of_factorsFiniteSums (hm := hm)
      ((factorsFiniteSums.{u} _).prop_of_iso i.symm (factorsFiniteSums_of_exactPairing hB o o'))
  have := quasicategory_qcoh B
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh B)) :=
    locallySmall_hoFunctor hB.2.1.2.2.1
  obtain ⟨o, o', p, ho⟩ := hK
  refine StableHomotopy.prop_map_of_isCardinalCompact (isCocomplete_qcoh _) hΦ P
    (fun l => hc ⟨(hx l).2.choose_spec.1.some⟩ (hy l)) (fun M hM => ?_)
    (fun l => h (V l) ((hy l).symm ▸ (hV l).2)) (hc p ho.symm)
  let T := CoarseFunctor.toColours hm B
  let : T.CommShift ℤ := (chosenColours hm B).commShift
  refine .of_full_of_faithful_of_isZero T M (isZero_of_hasWeights (hm := hm) hw fun l n f => ?_)
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hy l)
  let e := (T.commShiftIso n).app (hoObj (y l)) ≪≫ (shiftFunctor _ n).mapIso i
  obtain ⟨g, hg⟩ := T.map_surjective (e.hom ≫ f)
  exact (cancel_epi e.hom).1 (hg.symm.trans (by rw [hM l n g, T.map_zero, Limits.comp_zero]))

end SatakeTheory.CoarseFunctor

end
