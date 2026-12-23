/-
Classes of the piece of a link complement given by their values on the meridians.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece

/-!
# Meridians and parallels of link pieces

* `SeibergWitten.TorsionSide.meridianCurve`: the meridian curve on the torus of an end.
* `SeibergWitten.TorsionSide.parallelCurve`: the parallel curve on the torus of an end.
* `SeibergWitten.TorsionSide.linkMeridian`: the class of the meridian of a component.
* `SeibergWitten.TorsionSide.linkParallel`: the class of the parallel of a component.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology FundamentalGroup AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The meridian curve on the torus of an end. -/
def meridianCurve : C(Circle, Torus) := ⟨fun z => (1, z), by fun_prop⟩

/-- The parallel curve on the torus of an end. -/
def parallelCurve : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩

/-- The class of the meridian of a component. -/
def linkMeridian (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (i : Fin n) :
    (linkPiece T o).H :=
  (linkPiece T o).classMap (integralH1.map ((linkPiece T o).torus i)
    (integralH1.map meridianCurve integralH1.circleGenerator))

/-- The class of the parallel of a component. -/
def linkParallel (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (i : Fin n) :
    (linkPiece T o).H :=
  (linkPiece T o).classMap (integralH1.map ((linkPiece T o).torus i)
    (integralH1.map parallelCurve integralH1.circleGenerator))

end SeibergWitten.TorsionSide

end
