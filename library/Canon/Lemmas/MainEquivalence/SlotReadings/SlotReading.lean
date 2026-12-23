import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.MainEquivalence.SlotReadings.SlotPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares

/-!
# Sheaves on spectral spaces, read on local systems with points

The sheaves on the spectral spaces of an operator of Hecke actions with `n` common labels, those at
its colours and that at its module, are read as a tuple of sheaves on the local systems with `n`
points.  Along operations they are pulled back and tensored, and so are the tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.slotReading`: the map of families.
* `SatakeTheory.MainEquivalence.relabelSlots_slotReading`: it is natural in the labels.
* `SatakeTheory.MainEquivalence.isCoCartesianEdge_slotReading`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsTheory.SpectralFibration LanglandsSpectral SatakeTheory.CoarseFunctor
open Simplicial

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) (n : ℕ)

variable (X) in
/-- The dg algebras of the local systems with `n` points. -/
abbrev systemAlgebras :
    (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      DGAlgebra k :=
  Prestack.dgPoints.algebra _

/-- **Sheaves on spectral spaces, read on local systems with points.** -/
def slotReading : pullback (nerveMap (forget.{u + 1} (Fin n))) (spectralFamily.proj X W) ⟶
    constantFamily (systemAlgebras X W n) (moduleFamilyProj k) :=
  familyReading (moduleFamilyProj k) (points x₀ W n) (points_toOperation x₀ W n)
    (points_algebra x₀ W n)

/-- Sheaves on spectral spaces over operators with labels, at other labels. -/
abbrev relabelSlots {m n : ℕ} (φ : Fin m → Fin n) :
    pullback (nerveMap (forget.{u + 1} (Fin m))) (spectralFamily.proj X W) ⟶
      pullback (nerveMap (forget.{u + 1} (Fin n))) (spectralFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (relabel φ)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable {n} in
/-- **The readings are natural in the labels.** -/
theorem relabelSlots_slotReading {m : ℕ} (φ : Fin m → Fin n) :
    relabelSlots W φ ≫ slotReading x₀ W n =
      slotReading x₀ W m ≫ constantFamily.pullback (systemAlgebras X W m) (moduleFamilyProj k)
        (relabelSystems X W φ) (Prestack.dgPointsMap_algebra _) :=
  familyReading_square _ _ (relabel φ) _ _ _ _ (relabel_points x₀ W φ)

variable {W n} in
/-- **The reading keeps coCartesian edges.** -/
theorem isCoCartesianEdge_slotReading [CharZero k]
    {e : (pullback (nerveMap (forget.{u + 1} (Fin n))) (spectralFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst _ _) e) :
    IsCoCartesianEdge (constantFamily.proj _ _) ((slotReading x₀ W n).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact isCoCartesianEdge_familyReading _ _ _ (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_localSystemPoints X W) (Prestack.leftFibrations_dgPointsAlgebra _)
    (isCoCartesianFamily_moduleFamilyProj k).1 (hasPartitionExtensions_moduleFamilyProj k) he

end SatakeTheory.MainEquivalence

end
