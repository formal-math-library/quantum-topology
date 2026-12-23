import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.SpectralSums

/-!
# Sums of representations and their actions at a point

The actions of representations at a point of the curve on a half-twisted crystal are the values of
a functor on representations that preserves finite sums.

## Main results

* `SatakeTheory.MainEquivalence.exists_representationSheaves`: the sheaves of representations.
* `SatakeTheory.MainEquivalence.exists_representationValues`: their actions at a point.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsStatement LanglandsSpectral
  LanglandsTheory ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **The sheaves of representations** are the values of a functor that preserves finite sums. -/
theorem exists_representationSheaves (hη : IsClassifyingStack k H η) :
    ∃ Ψ : FDComod.{u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh Z),
      PreservesFiniteCoproducts Ψ ∧ ∀ (V : FDComod.{u, u} k H) (M : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
        IsRepresentationClass η (degreeZero V) (sheafClass M) → Nonempty (Ψ.obj V ≅ hoObj M) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  have : (toComod k H).Additive := { }
  have : PreservesFiniteCoproducts (representationClass k H (InfinityCat.underlyingMap G hG.1)) :=
    preservesFiniteCoproducts_of_small fun J =>
      preservesColimitsOfShape_representationClass i hg J
  have h := comp_preservesFiniteCoproducts (toComod k H)
    (representationClass k H (InfinityCat.underlyingMap G hG.1))
  refine ⟨toComod k H ⋙ representationClass k H (InfinityCat.underlyingMap G hG.1), h,
    fun V M hM => ?_⟩
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG V
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hM.unique hη (hc _))
  let J : hoFunctor.obj (QCoh Z : SSet.{u + 1}) ⥤ sheafColours Z := toSheafColours Z
  have : J.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  exact ⟨J.preimageIso (i ≪≫ j.symm)⟩

end Sheaves

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  (F : HoHalfTwisted L)

include hH hη hb

/-- **The actions of representations at a point** on a half-twisted crystal are the values of a
functor that preserves finite sums. -/
theorem exists_representationValues :
    ∃ Ψ : FDComod.{u, u} k Hd ⥤ HoHalfTwisted L, PreservesFiniteCoproducts Ψ ∧
      ∀ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG)
        (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌),
        IsRepresentationClass η (degreeZero V) c →
          sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) c →
            Nonempty (Ψ.obj V ≅ (hoActionAtPoint b x O).obj F) := by
  obtain ⟨f, rfl⟩ : ∃ f : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj f = F := ⟨F.as.as, rfl⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_representationSheaves hη
  let p : (QCoh BG : SSet.{u + 1}) ⟶ QCoh (spreadPrestack X BG (Labels.{u} 0)) :=
    underlyingPullback (entryValue X BG ⟨0⟩)
  let e : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⟶ halfTwisted L :=
    (lift (𝟙 _) (SSet.const f) ≫ b) ≫ atConstant L x
  have he : SSet.PreservesSmallColimits.{u} (p ≫ e) :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp ((hb.preservesColimitsInEachVariable hH).1 f)
        (preservesSmallColimits_atConstant L x))
  let K := StableHomotopy.map (isStableCategory_qcoh BG) (isStableCategory_halfTwisted L) (p ≫ e)
  have hK : PreservesFiniteCoproducts K := preservesFiniteCoproducts_of_small
    (FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh BG) he)
  refine ⟨Ψ ⋙ K, comp_preservesFiniteCoproducts _ _, fun V c O hc hO => ?_⟩
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨i⟩ := hΨ' V M hc
  rw [pullbackClass_sheafClass, sheafClass_eq_iff] at hO
  obtain ⟨j⟩ := hO
  have h : (hoFunctor.map e).toFunctor.obj (hoObj O) = (hoActionAtPoint b x O).obj (hoObj f) :=
    congrArg (fun z => hoObj ((atConstant L x).app _ (b.app _ z))) (Prod.ext
      (InfinityCat.const_app_zero O f).symm (InfinityCat.const_app_zero f O))
  let j' : (hoFunctor.map e).toFunctor.obj (hoObj (p.app _ M)) ≅
      (hoActionAtPoint b x O).obj (hoObj f) :=
    (hoFunctor.map e).toFunctor.mapIso j.symm ≪≫ eqToIso h
  have h₁ : K.obj (hoObj M) = (hoFunctor.map e).toFunctor.obj (hoObj (p.app _ M)) := rfl
  exact ⟨K.mapIso i ≪≫ eqToIso h₁ ≪≫ j'⟩

end SatakeTheory.MainEquivalence

end
