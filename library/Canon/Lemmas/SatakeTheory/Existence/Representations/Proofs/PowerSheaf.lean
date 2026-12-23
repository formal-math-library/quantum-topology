import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.Values
import Canon.Lemmas.SatakeTheory.Existence.Scalars.InverseScalars
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# The sheaves of representations on a classifying stack and its first power

On a classifying stack `pt/G` a symmetric monoidal functor takes complexes of representations of `G`
to sheaves with their modules at the trivial torsors.  Pulled back to the first power of the stack,
the sheaf of a representation is that of the representation.

## Main results

* `SatakeTheory.exists_representationSections`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  LanglandsTheory SatakeTheory.RepValue

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj}

/-- **Sheaves of representations on a classifying stack.**  Sections of modules over the trivial
torsors are sheaves on the stack, monoidally and with the multiplication by scalars, by an inverse
of restriction, and the sheaf of a representation pulls back to its sheaf on the first power. -/
theorem exists_representationSections (hη : IsClassifyingStack k H η) :
    ∃ (s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1}))
      (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
      (G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor W : SSet.{u + 1}))
      (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj W) G)
      (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohProj W)
        (ComoduleTuple.toSections k H ≫ G)),
      InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) ∧
        AreNaturallyEquivalentOver (sectionsProj k H)
          (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _) ∧
        KeepsScalars (a := resolutionsMap k H) (a' := dgPoints.algebra W) hG.1 ∧
          ∀ V : FDComod.{u, u} k H,
            IsRepresentationSheaf (powerClassifyingMap η 1) (PowerRepresentation.ofComodule V)
              ((underlyingPullback (ObjectProperty.homMk (powerEval W 1 0))).app _
                (sheafOfRep hg.1 V)) := by
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (isSymmetricMonoidal_qcoh W).isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  have he := (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  refine ⟨s, hs, G, hG, ⟨by rw [Category.assoc, hG.1, ComoduleTuple.toSections_proj],
    fun e he => hG.2 _ ((ComoduleTuple.isSymMonFunctor_toSections k H).2 e he)⟩, he, hGR,
    keepsScalars_inverse (a' := resolutionsMap k H) hs.1 hs.restrict_eq hG.1 he hGR, fun V => ?_⟩
  have h := areNaturallyEquivalentOver_sectionMap_inverse hs hG.1 hGR
    ((fibreMap (ComoduleTuple.toSections k H) (ComoduleTuple.toSections_proj k H)
      (NFin.pt.{u + 1} 1)).app _ (ComoduleTuple.objectVertex (degreeZero V)))
  rw [vertexModules_toSections] at h
  exact isRepresentationSheaf_powerEval hs V h

end SatakeTheory
