import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RepresentationFunctor
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.RepresentationScalars

/-!
# The sheaves of representations are a full functor

Maps of complexes of representations in degree zero are maps of representations, also in the
derived category.  So maps between the sheaves of two finite-dimensional representations on a
classifying stack come from maps of representations.

## Main results

* `SatakeTheory.MainEquivalence.full_repSheaves`
* `SatakeTheory.MainEquivalence.exists_full_representationFunctor`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k}

section Sheaves

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G)

/-- **The sheaves of representations** are a full functor. -/
theorem full_repSheaves (hGe : InfinityCat.IsEquivalence G) : (repSheaves (hm := hm) hG).Full := by
  have : (representationSheaf hG).Full := (fullyFaithful_representationSheaf hG hGe).1
  have : (toComod k H ⋙ representationSheaf hG).Full := inferInstance
  exact .of_iso (Functor.isoWhiskerLeft (toComod k H) (representationColoursIso hG) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight degreeZeroPointIso
      (complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)))

end Sheaves

attribute [local instance] additiveColours

/-- **The sheaves of representations** on a classifying stack are a full additive braided
functor. -/
theorem exists_full_representationFunctor {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (V : FDComod.{u, u} k H ⥤ sheafColours Z) (_ : V.Braided), V.Additive ∧ V.Full ∧
      ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  refine ⟨repSheaves (hm := hm) hG, inferInstance, ?_, full_repSheaves hG hGe, fun U =>
    isRepresentationClass_complexSheaf hs hG.1 hGR _⟩
  have : PreservesFiniteCoproducts (repSheaves (hm := hm) hG) := by
    let := preadditiveColours hm Z
    have : (repSheaves (hm := hm) hG).Additive := additive_repColours hG hGe
    infer_instance
  have : HasZeroObject (sheafColours Z) := hasZeroObjectColours hm Z
  exact additive_of_preservesFiniteCoproducts _

end SatakeTheory.MainEquivalence

end
