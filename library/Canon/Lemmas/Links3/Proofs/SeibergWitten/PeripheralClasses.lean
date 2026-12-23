/-
Meridians and parallels of link pieces.
-/
import Canon.Lemmas.Links3.Knot.PeripheralClass
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Published3.Knot.PeripheralClass

/-!
# Meridians and parallels of link pieces

The proofs of the comparison with the torsion use the classes of the meridians and the parallels of
a link in the first homology of its complement modulo torsion
(`SeibergWitten.TorsionSide.linkMeridian` and `linkParallel`). They are the images of the classes of
the types `(1, 0)` and `(0, 1)` on the tori of the tube (`Published3.peripheralClass`).

## Main results

* `Published3.Links.linkMeridian_eq_peripheralClass`
* `Published3.Links.linkParallel_eq_peripheralClass`
-/

open scoped Manifold ContDiff
open AlgebraicTopology SeibergWitten.TorsionSide FundamentalGroup

namespace Published3.Links

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (o : Manifold.Orientation (𝓡 3) M) (i : Fin n)

/-- The **meridian** of a component, modulo torsion, is the class of the curve that winds once round
the component. -/
theorem linkMeridian_eq_peripheralClass :
    linkMeridian T o i = (linkPiece T o).classMap (peripheralClass T i 1 0) := by
  rw [linkMeridian_eq_loopClass T i (Path.refl _)]
  refine congrArg _ ((Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ (Path.refl _) _).trans ?_)
  exact (cycleClass_loop _ _).symm

/-- The **parallel** of a component, modulo torsion, is the class of the curve that runs once along
the component. -/
theorem linkParallel_eq_peripheralClass :
    linkParallel T o i = (linkPiece T o).classMap (peripheralClass T i 0 1) := by
  rw [linkParallel_eq_loopClass T i (Path.refl _)]
  refine congrArg _ ((Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ (Path.refl _) _).trans ?_)
  exact (cycleClass_loop _ _).symm

end Published3.Links
