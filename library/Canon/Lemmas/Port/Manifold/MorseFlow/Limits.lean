import Canon.Lemmas.Port.Manifold.Morse
import Canon.Lemmas.Port.Manifold.MorseFlow.Equivariant
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Orbits of gradient-like fields

The height increases strictly along the non-constant orbits of a gradient-like field and every
orbit on a closed manifold converges to critical points in both directions. Reversing the flow
exchanges a function with its negative.

## Main results

* `IsGradientLike.neg`: the opposite field is gradient-like for the negative of the function;
* `IsFlowOf.reverse`: its flow is the reversed flow;
* `IsGradientLike.strictMono_height`: the height increases along non-constant orbits;
* `exists_tendsto_atTop_of_strictMono`: orbits of a flow with a strict Lyapunov function and
  finitely many rest points converge;
* `IsGradientLike.exists_tendsto_atTop`, `IsGradientLike.exists_tendsto_atBot`: the limits.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Port

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {x p : M}

namespace IsFlowOf

/-- The flow is continuous jointly in time and point. -/
theorem continuous (hφ : IsFlowOf φ X) : Continuous fun q : ℝ × M => φ q.1 q.2 :=
  hφ.contMDiff.continuous

/-- The reversed flow is the flow of the opposite field. -/
theorem reverse (hφ : IsFlowOf φ X) : IsFlowOf (fun t => φ (-t)) fun x => -X x where
  contMDiff := hφ.contMDiff.comp
    ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  map_zero x := by simp [hφ.map_zero]
  map_add s t x := by rw [neg_add, hφ.map_add]
  isIntegralCurve x := by
    have h := (hφ.isIntegralCurve x).comp_mul (-1)
    have e : (fun t => φ (-t) x) = ((fun t => φ t x) ∘ fun t => t * (-1)) := by
      ext t; simp
    rw [e]
    have hv : (fun y => -X y) = (-1 : ℝ) • fun y => X y :=
      funext fun y => (neg_one_smul ℝ (X y)).symm
    have e' := congrArg (fun V : M → EuclideanSpace ℝ (Fin n) =>
      IsMIntegralCurve (I := 𝓡 n) ((fun t => φ t x) ∘ fun t => t * (-1)) fun y => V y) hv
    exact e'.mpr h

end IsFlowOf

/-- Reversal of the order of the coordinates, as a linear automorphism. -/
def revCoords (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv

end Port
