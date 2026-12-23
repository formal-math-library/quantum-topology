/-
The plus Heegaard Floer homology of a three-manifold is that of a diagram with a canonical system.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.HeegaardFloer.PlusHomology

/-!
# The plus Heegaard Floer homology of a manifold and of a diagram

A module is the plus homology of `(Y, s)` exactly when, for some diagram of `Y` and some system of
orientations in the canonical class of `s`, it is isomorphic to the plus homology of the generators
of `s` on that diagram for a generic path.
-/

open scoped Manifold ContDiff Polynomial

namespace SharedLemmasB

open HeegaardFloer FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The plus homology of the pair `(Y, s)` is the plus homology of the generators of `s` on a
diagram with a canonical system of orientations, for a generic path. -/
theorem isPlusHomology_iff_plusHomology (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (V : ModuleCat ℤ[X]) :
    IsPlusHomology o s V ↔
      ∃ (D : AnalyticDiagram o) (or : D.Orientations), D.IsCanonicalOrientation or s ∧
        D.HoldsForGenericPath fun J =>
          Nonempty (plusHomology or J (D.spinGenerators s) ≃ₗ[ℤ[X]] V) :=
  Iff.rfl

end SharedLemmasB
