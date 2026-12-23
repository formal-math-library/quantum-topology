import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CompactUnit
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ModuleFamily

/-!
# Perfect stacks have compact units over every algebra

The structure sheaf of a perfect Artin stack is compact, and the base change of the stack to an
algebra is affine over it.  So sheaves push forward from the base changes of the stack.

## Main results

* `SatakeTheory.hasCompactUnits_of_isPerfectArtinStack`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves DerivedGeometry
open DerivedGeometry.Prestack (dgPoints.algebra leftFibrations_dgPointsAlgebra)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- The structure sheaf of a perfect Artin stack is compact. -/
theorem hasCompactUnit_of_isPerfectArtinStack {Y : Prestack k} (hY : Y.IsPerfectArtinStack) :
    HasCompactUnit (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra Y) := fun e he =>
  ⟨Prestack.isCardinalCompact_of_isUnitObject (isModuleFamily_moduleFamilyProj k).family hY he,
    fun d =>
    have : Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) := hY.2.1.1
    (hasSmallFillers_of_locallySmall hY.2.1.2.2.1).small_hom e d⟩

/-- **A perfect Artin stack has compact units** over every algebra. -/
theorem hasCompactUnits_of_isPerfectArtinStack {Y : Prestack k} (hY : Y.IsPerfectArtinStack) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra Y) := by
  intro U W g a f hsq hg c hc
  have := (leftFibrations_dgPointsAlgebra Y).innerFibration
  have := quasicategory_of_innerFibration (dgPoints.algebra Y)
  obtain ⟨G, adj, hG, -⟩ := (isModuleFamily_moduleFamilyProj k).exists_adjunction_affine
    (leftFibrations_dgPointsAlgebra Y) (h := hsq.w) (z := a)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hg)
    ((isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k)
      (SSet.leftHornInclusions.{u + 1}.rlp.id_mem _) (by rwa [Category.comp_id])
      (isStronglyInitial_groundSemifree k) hc).of_isPullback hsq.flip
        (leftFibrations_dgPointsAlgebra Y))
  rw [Category.comp_id]
  exact HasCompactUnit.of_adjunction adj hG (hasCompactUnit_of_isPerfectArtinStack hY)

end SatakeTheory
