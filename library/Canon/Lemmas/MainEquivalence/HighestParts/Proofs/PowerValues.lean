import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TwistedPowers
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.SpectralSums
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits

/-!
# Values on sheaves on a power

A sheaf on a power of a prestack gives an object over one colour.  A map of families to the
half-twisted crystals that preserves colimits takes it to a crystal, whose restriction to the
Beilinson–Drinfeld Grassmannian is a functor of the sheaf that keeps finite sums.

## Main results

* `MainEquivalence.exists_powerValues`: the functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory SatakeTheory.LocalHecke
  SSet
open DerivedGeometry.ClassicalPrestack (dmodPullback)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

/-- **The crystals on the Grassmannian of the values** on sheaves on a power of a prestack, as a
functor that keeps finite sums. -/
theorem exists_powerValues (hH : HopfAlgebra.IsReductive k H)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (n : ℕ) :
    ∃ Φ : StableHomotopy (isStableCategory_qcoh (prestackPower BG (n + 1))) ⥤
        StableHomotopy (isStableCategory_qcoh (grassmannianGerbe k H X n).deRham),
      PreservesFiniteCoproducts Φ ∧ ∀ x hM, Nonempty (Φ.obj (hoObj x) ≅
        hoObj (grassmannianRestriction (n := n) (S.app _ (powerObject X x).1).1 hM)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have := fun Z : Prestack k => (isStableCategory_qcoh Z).quasicategory
  obtain ⟨h, -, hc⟩ := hS
  let s := nerveEquiv.symm (RanTuples.wholeObj.{u} n)
  have := quasicategory_fibre (representationFamily.proj X BG) s
  let F := fromSpreadSheaves X BG n ≫ fibreMap S h s ≫ fibreMap (automorphicFamily k H X).ι
    (show _ ≫ localProjection k H X = automorphicFamily.proj k H X from rfl) s
  let G := colourCrystal hL hH _ (alone (heckeColour.{u} n)) ≫
    dmodPullback (grassmannianChains hL n)
  have hF : SSet.PreservesSmallColimits.{u} F := PresentableObj.preservesSmallColimits_comp
    (isEquivalence_fromSpreadSheaves X BG n).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp (hc s)
      (preservesSmallColimits_automorphicFamily_ι hH s))
  have hG : SSet.PreservesSmallColimits.{u} G := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_colourCrystal hL hH _ _)
    (preservesSmallColimits_underlyingPullback_field _)
  have hFG : SSet.PreservesSmallColimits.{u} (underlyingPullback (spreadValues X BG n) ≫ F ≫ G) :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp hF hG)
  refine ⟨StableHomotopy.map _ _ (underlyingPullback (spreadValues X BG n) ≫ F ≫ G),
    preservesFiniteCoproducts_of_small (FurtherTheory.StableHomotopy.preservesCoproducts
      (isCocomplete_qcoh _) hFG), fun x hM => ?_⟩
  exact (nonempty_grassmannianRestriction_iso hL hH (F.app _
    ((underlyingPullback (spreadValues X BG n)).app _ x)) hM).map Iso.symm

end MainEquivalence

end
