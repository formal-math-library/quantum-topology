import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.SectionBijective
import Canon.Lemmas.LanglandsTheory.UnitSection.NegationLoops
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Maps of negated crystals on the unit locus are maps on tuples

The unit section is the section of the trivialisation followed by the inclusion of the gerbe of
roots of the trivial line as the unit locus.  So pullback along it is bijective on the maps out of a
negated crystal supported on the unit locus to any negated crystal on the Grassmannian.

## Main results

* `SatakeTheory.gerbeToGrassmannian_map_gerbeCentre`: the signs of the roots agree.
* `SatakeTheory.bijective_hoPullback_unitSection`: maps out of negated crystals on the unit locus.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsStatement LanglandsTheory HopfAlgebra
open LanglandsTheory.Hecke (eq_markNeg_of_isNegation)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- **The sign of a root of the trivial line** is the sign of the root of its point of the
Grassmannian. -/
theorem gerbeToGrassmannian_map_gerbeCentre (P : (UnitSection.tupleRootsGerbe X n).obj) :
    (UnitSection.gerbeToGrassmannian hH).map ((gerbeCentre _).1.app P) =
      (grassmannianSign k H X n).1.app ((UnitSection.gerbeToGrassmannian hH).obj P) :=
  ObjectProperty.hom_ext _ <| RootedGrassmannianPoint.Hom.ext <|
    eq_markNeg_of_isNegation (UnitSection.isNegation_gerbePointMap hH P)
      (hasMark_of_hom_eq_id (UnitSection.gerbePoint hH P).operation_eq)

omit [IsAlgClosed k] in
/-- **Negated crystals on a gerbe of roots of a trivial line** are those on the base. -/
theorem isEquivalence_negatedCrystals_sqrtSection {Z : ClassicalPrestack k} {L : StackLine Z}
    (e : StackLine.Iso (StackLine.trivial Z) L)
    [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})] :
    ((negatedCrystals ((squareRootGerbe L).hoCentre (gerbeCentre L))).ι ⋙
      hoPullback (sqrtSection e)).IsEquivalence :=
  let _ := preadditiveCrystals (squareRootGerbe L)
  isEquivalence_ι_comp_hoFunctor_map (isEquivalence_halfTwisted_sqrtSection e)
    fun F => ClassicalPrestack.hoCentre_app_eq_neg_iff _ _ (gerbeCentre_mul_self L) F

/-- **Maps of negated crystals on the unit locus.**  Pullback along the unit section is bijective on
the maps from a negated crystal supported on the unit locus to a negated one. -/
theorem bijective_hoPullback_unitSection {M N : HoCrystals (grassmannianGerbe k H X n)}
    (hM₀ : M.as.as ∈ Kashiwara.zeroCrystals _
      (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)))
    (hM : negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n)) M)
    (hN : negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n)) N) :
    Function.Bijective
      ((hoPullback (UnitSection.unitSection (X := X) (n := n) hH)).map : (M ⟶ N) → _) := by
  have := (Prestack.isStableCategory_qcoh (UnitSection.tupleRootsGerbe X n).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (grassmannianGerbe k H X n).deRham).quasicategory
  let e := UnitSection.selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1))))
  let G := UnitSection.gerbeToGrassmannian (X := X) (n := n) hH
  have hs : hoPullback (UnitSection.unitSection hH) = hoPullback G ⋙ hoPullback (sqrtSection e) :=
    (congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
      (deRhamMap_eq_of_toFunctor_eq
        (UnitSection.sqrtSection_comp_gerbeToGrassmannian hH).symm)).trans
      (hoPullback_comp _ G).symm
  have hneg {N : HoCrystals (grassmannianGerbe k H X n)} :=
    negatedCrystals_hoPullback (M := N) G (gerbeToGrassmannian_map_gerbeCentre hH)
  have h₁ : Function.Bijective ((hoPullback G).map : (M ⟶ N) → _) :=
    (UnitLocus.cutOut_unitLocus k H X n).bijective_map_sheafPullback G
      (fun P _ => UnitSection.gerbeToGrassmannian_mem_unitLocus hH P)
      (fun P P' _ => UnitSection.bijective_map_gerbeToGrassmannian hH P P')
      (fun b hb _ =>
        let ⟨P, ⟨f⟩⟩ := UnitSection.exists_gerbePoint_hom hH b.obj hb
        ⟨P, ⟨ObjectProperty.homMk f⟩⟩) hM₀ N
  have h₂ : Function.Bijective ((hoPullback (sqrtSection e)).map :
      ((hoPullback G).obj M ⟶ (hoPullback G).obj N) → _) :=
    bijective_map_of_isEquivalence_ι_comp (isEquivalence_negatedCrystals_sqrtSection e) (hneg hM)
      (hneg hN)
  exact bijective_map_of_eq hs (h₂.comp h₁)

end SatakeTheory

end
