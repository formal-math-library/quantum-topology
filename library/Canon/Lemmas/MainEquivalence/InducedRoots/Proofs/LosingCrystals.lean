import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.Lines.DegreeComplement
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.OpenClosedParts

/-!
# Crystals that vanish off the chains that lose a degree

The chains whose bundles differ by a given degree are an open and closed part of the chains of the
action of a colour. So maps to or from a crystal that vanishes off them are maps on these chains.

## Main results

* `MainEquivalence.bijective_hoPull_losesDegreeι`: maps out of such a crystal.
* `MainEquivalence.injective_hoPull_losesDegreeι`: maps to such a crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.ModuleFibre (rootedTuples)
open SatakeTheory.OneLabel (mem_avoiding_of_hom)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) {w : ℤ}

include hW

/-- **The other chains** are cut out, too. -/
theorem cutOut_avoiding_losesDegree : CutOut (labelsActionFibre L e)
    (avoiding _ {z | losesDegree L e W w z}) {z | losesDegree L e W w z} := by
  let p : (rootedTuples L s).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal
      (pointsStack X (ULift.{u} (Fin s))).toFinal).comp (squareRootGerbeProj L)
  exact cutOut_avoiding_degree_eq_add hW ((labelsLast L e).comp p) ((labelsFirst L e).comp p)
    fun _ => Iff.rfl

variable [CharZero k] (hP : IsSeenAtFields (labelsActionFibre L e))
  {A : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
  (hA : ∀ q ∈ pointsOff (losesDegreeι L e W w), IsField ((labelsActionFibre L e).p.obj q) →
    VanishesAt (toSkeleton ((toSheafColours _).obj A)) q)
  (Z : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham))

include hP hA

/-- **Maps out of a crystal that vanishes off the chains that lose a degree.** -/
theorem bijective_hoPull_losesDegreeι :
    Function.Bijective ((hoPull (deRhamMap (losesDegreeι L e W w))).map : (A ⟶ Z) → _) :=
  have h := cutOut_losesDegree L e hW w
  bijective_hoPull_map_of_cutOut (hO := mem_avoiding_of_hom) h (cutOut_avoiding_losesDegree hW)
    ((isZero_hoPull_of_cutOut (hO := mem_avoiding_of_hom) h hP hA).unique_to _)

/-- **Maps to a crystal that vanishes off the chains that lose a degree.** -/
theorem injective_hoPull_losesDegreeι :
    Function.Injective ((hoPull (deRhamMap (losesDegreeι L e W w))).map : (Z ⟶ A) → _) :=
  have h := cutOut_losesDegree L e hW w
  (bijective_hoPull_map_of_cutOut (hO := mem_avoiding_of_hom) h (cutOut_avoiding_losesDegree hW)
    ((isZero_hoPull_of_cutOut (hO := mem_avoiding_of_hom) h hP hA).unique_from _)).1

end MainEquivalence

end
