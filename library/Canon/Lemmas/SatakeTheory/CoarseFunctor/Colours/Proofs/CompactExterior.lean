import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.Cocontinuous
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.GeneratedAlong

/-!
# Exterior products of compact sheaves

Exterior products of compact sheaves on a product of prestacks are compact if one of the factors has
a perfect cover.  This passes to prestacks over such a product if the sheaves on them are built from
pullbacks and dualisable sheaves.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.IsPerfectCover.factorsFiniteSums_exterior`: products of prestacks.
* `SatakeTheory.CoarseFunctor.GeneratesAlong.factorsFiniteSums_exterior`: prestacks over a product.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Y₁ Y₂ Z T T₁ T₂ : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- **Exterior products of compact sheaves** are compact if one of the prestacks has a perfect
cover. -/
theorem IsPerfectCover.factorsFiniteSums_exterior {q : Y ⟶ T₂} (hq : IsPerfectCover q)
    [LocallySmall.{u} (ColoursQCoh hm T₂)] {t₁ : T ⟶ T₁} {t₂ : T ⟶ T₂}
    (hT : IsIso (prod.lift t₁ t₂)) {K₁ : ColoursQCoh hm T₁} {K₂ : ColoursQCoh hm T₂}
    (h₁ : factorsFiniteSums.{u} _ K₁) (h₂ : factorsFiniteSums.{u} _ K₂) :
    factorsFiniteSums.{u} (ColoursQCoh hm T)
      ((pullbackColourMap hm t₂).obj K₂ ⊗ (pullbackColourMap hm t₁).obj K₁) := by
  obtain ⟨L, z, hz, hzdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  choose z' hz using fun i => hz i 0
  have hz (i) : ExactPairing (z i) (z' i) :=
    have := (hz i).some
    exactPairingCongrLeft ((shiftFunctorZero _ ℤ).app (z i)).symm
  let Q := pullbackColourMap hm q
  have : Q.IsRightAdjoint := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let adj := Adjunction.ofIsRightAdjoint Q
  let F := pullbackColourMap hm t₂ ⋙ tensorRight ((pullbackColourMap hm t₁).obj K₁)
  let P := (factorsFiniteSums.{u} _).inverseImage F
  have : P.IsStableUnderRetracts := ⟨fun r hY =>
    (factorsFiniteSums.{u} _).prop_of_retract (r.map F) hY⟩
  exact prop_of_factorsFiniteSums (fun i => Q.leftAdjoint.obj (z i)) P
    (fun i => factorsFiniteSums_obj adj
      (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack (z i) (z' i)))
    (fun i => factorsFiniteSums_of_isPerfectCover hq hT h₁ (P := z i) (P' := z' i)
      (adj.isUniversalArrowTo_unit _))
    (fun M hM => isZero_of_conservative (A := PUnit.{u + 1})
      (fun _ => adj) (fun M hM => hq.isZero hm (hM PUnit.unit)) (fun _ => hzdet) fun _ => hM) h₂

/-- **Exterior products of compact sheaves are compact** over a product of prestacks. -/
theorem GeneratesAlong.factorsFiniteSums_exterior {q₁ : Y₁ ⟶ T₁} (h₁ : GeneratesAlong hm q₁)
    (hT₁ : HasCompactGenerators.{u} (ColoursQCoh hm T₁)) {q₂ : Y₂ ⟶ T₂}
    (h₂ : GeneratesAlong hm q₂) (hT₂ : HasCompactGenerators.{u} (ColoursQCoh hm T₂)) {q : Y ⟶ T}
    (hq : HasCocontinuousPush hm q) {p₁ : Y ⟶ Y₁} {p₂ : Y ⟶ Y₂} {t₁ : T ⟶ T₁} {t₂ : T ⟶ T₂}
    (w₁ : p₁ ≫ q₁ = q ≫ t₁) (w₂ : p₂ ≫ q₂ = q ≫ t₂) (hT : IsIso (prod.lift t₁ t₂))
    {c : Z ⟶ T₂} (hc : IsPerfectCover c) {K₁ : ColoursQCoh hm Y₁} {K₂ : ColoursQCoh hm Y₂}
    (hK₁ : factorsFiniteSums.{u} _ K₁) (hK₂ : factorsFiniteSums.{u} _ K₂) :
    factorsFiniteSums.{u} (ColoursQCoh hm Y)
      ((pullbackColourMap hm p₁).obj K₁ ⊗ (pullbackColourMap hm p₂).obj K₂) := by
  have := hT₂.1
  let F₁ := pullbackColourMap hm p₁ ⋙ tensorRight ((pullbackColourMap hm p₂).obj K₂)
  have : ((factorsFiniteSums.{u} _).inverseImage F₁).IsStableUnderRetracts :=
    ⟨fun r hY => (factorsFiniteSums.{u} _).prop_of_retract (r.map F₁) hY⟩
  refine h₁.prop_of_compact hT₁ ((factorsFiniteSums.{u} _).inverseImage F₁)
    (fun S₁ O₁ O₁' hS₁ ⟨_⟩ => ?_) hK₁
  let F₂ := pullbackColourMap hm p₂ ⋙ tensorLeft ((pullbackColourMap hm p₁).obj
    ((pullbackColourMap hm q₁).obj S₁ ⊗ O₁))
  have : ((factorsFiniteSums.{u} _).inverseImage F₂).IsStableUnderRetracts :=
    ⟨fun r hY => (factorsFiniteSums.{u} _).prop_of_retract (r.map F₂) hY⟩
  refine h₂.prop_of_compact hT₂ ((factorsFiniteSums.{u} _).inverseImage F₂)
    (fun S₂ O₂ O₂' hS₂ ⟨_⟩ => ?_) hK₂
  obtain ⟨S, ⟨a⟩, hS⟩ := hq
  have : S.Additive := a.right_adjoint_additive
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm p₁) O₁ O₁'
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm p₂) O₂ O₂'
  let A := (pullbackColourMap hm p₁).obj O₁ ⊗ (pullbackColourMap hm p₂).obj O₂
  let A' := (pullbackColourMap hm p₂).obj O₂' ⊗ (pullbackColourMap hm p₁).obj O₁'
  let _ : ExactPairing A A' := ExactPairing.tensor
  obtain ⟨e⟩ : Nonempty ((pullbackColourMap hm q).obj ((pullbackColourMap hm t₂).obj S₂ ⊗
      (pullbackColourMap hm t₁).obj S₁) ⊗ A ≅ (pullbackColourMap hm p₁).obj
        ((pullbackColourMap hm q₁).obj S₁ ⊗ O₁) ⊗ (pullbackColourMap hm p₂).obj
          ((pullbackColourMap hm q₂).obj S₂ ⊗ O₂)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      simp only [A, Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap hm, map_mul,
        pullbackClass_pullbackClass, w₁, w₂]
      rw [mul_comm (pullbackClass (q ≫ t₂) _), mul_mul_mul_comm])
  exact (factorsFiniteSums.{u} _).prop_of_iso e (factorsFiniteSums_obj (tensorRightAdjunction A A')
    (factorsFiniteSums_obj a (hc.factorsFiniteSums_exterior hT hS₁ hS₂)))

end SatakeTheory.CoarseFunctor
