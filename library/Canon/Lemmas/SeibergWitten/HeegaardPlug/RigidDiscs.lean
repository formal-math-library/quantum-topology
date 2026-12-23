/-
Rigid holomorphic discs of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GenericDiagram

/-!
# Rigid discs

We look at the holomorphic discs of index one, up to translation, for the complex structure of the
symmetric product.

## Main definitions

* `SeibergWitten.HeegaardPlug.RigidDisc x y n`: the discs with multiplicity `n` at the basepoint.
* `SeibergWitten.HeegaardPlug.RigidDisc.sign or q`: the sign of a disc.
-/

open FloerAnalysis HeegaardFloer Manifold
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The rigid holomorphic discs from `x` to `y` with multiplicity `n` at the basepoint, up to
translation. -/
abbrev RigidDisc (x y : E.spinGenerators s) (n : ℤ) : Type _ :=
  DiscLevels.LevelDisc E.lower E.upper E.basepoint (complexStructurePath E.SymProduct) x.1 y.1 n

/-- The sign of a rigid disc. -/
abbrev RigidDisc.sign {x y : E.spinGenerators s} {n : ℤ} (or : E.Orientations)
    (q : RigidDisc x y n) : ℤ :=
  CoherentOrientation.diskSign or (x := x.1) (y := y.1) (complexStructurePath E.SymProduct) q.1.1.1
    q.1.2.1

end SeibergWitten.HeegaardPlug
