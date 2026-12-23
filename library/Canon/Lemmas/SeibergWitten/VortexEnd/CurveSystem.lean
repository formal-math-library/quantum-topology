/-
Systems of equations for currents, with unknowns and equations that are given by functions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Systems of equations for currents

The linearised equation of a current gets further unknowns and equations, which are given by
functions where the current is simple.

## Main definition

* `SeibergWitten.VortexEnd.IsCurveSystem`: systems that can be solved.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The linearised equation of a current, made complex linear at the times of `θ`, can be solved
with the unknowns and equations of `b` and the matrix `X`. There is one equation more than unknowns.
All are bounded by `N` and `K`. -/
structure IsCurveSystem {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
    (k m m' : ι → ℕ) (S l r d : ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (N : ℕ) (K δ : ℝ)
    (θ : ℝ → ℝ) (b : FunctionBorder Y) (X : Matrix (Fin b.n) (Fin b.m) ℝ) : Prop where
  m_le : b.m ≤ N
  n_eq : b.n = b.m + 1
  isBounded : b.IsBounded e (simpleRegion T k m m' S (2 * r) (2 / 3)) K
  abs_le (i : Fin b.n) (j : Fin b.m) : |X i j| ≤ K
  isBorderedSolvable : IsBorderedSolvable he u (fun _ => v) σ P B d foot
    (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
    (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) θ δ b.unknown
    b.equation X K

end SeibergWitten.VortexEnd
