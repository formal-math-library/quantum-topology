/-
Homology classes of the closed orbits in linear tubes.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# The classes of closed orbits

## Main definitions

* `SeibergWitten.VortexSurface.HasCoreClass`: the class of the closed orbit in a linear tube.
-/

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The class in first homology of the closed orbit in a linear tube. -/
def HasCoreClass (T : LinearTube e)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) : Prop :=
  ∃ σ : C(stdSimplex ℝ (Fin 2), Y), (∀ s, σ s = T (T.period * (s : Fin 2 → ℝ) 1, 0)) ∧
    cycleClass ℤ (singularChainComplexB ℤ Y) 1 (singularChainComplexB.ofSimplex ℤ 1 σ) = h

end SeibergWitten.VortexSurface
