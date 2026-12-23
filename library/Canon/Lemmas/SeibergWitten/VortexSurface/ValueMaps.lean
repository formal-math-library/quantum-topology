/-
The linearised Seiberg-Witten equations and linear maps of the values.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules

/-!
# Linear maps of the values

Let linear maps of the values commute with the symbol of the linearised Seiberg-Witten equations.
They may depend on the time and the point.  Then they commute with the equations up to a term of
order zero.

## Main definition

* `SeibergWitten.VortexSurface.valueCommutator`: this term.

## Main result

* `SeibergWitten.VortexSurface.pathHessian_clm_apply`: the equations.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The commutator of the linearised equations at zero with the linear maps `A` of the values. -/
def valueCommutator (s : ℝ) (A : ℝ → Y → SpinorPair →L[ℝ] SpinorPair) (t : ℝ) (y : Y) :
    SpinorPair →L[ℝ] SpinorPair :=
  ∑ k, symbolBilin s (unit k) ∘L pathDeriv e A t y (unit k) +
    (sliceTerm u 0 he y ∘L A t y - A t y ∘L sliceTerm u 0 he y)

variable {he u}

/-- **Linear maps of the values** which commute with the symbol. -/
theorem pathHessian_clm_apply {A : ℝ → Y → SpinorPair →L[ℝ] SpinorPair} {V : ℝ → Y → SpinorPair}
    {s t : ℝ} {y : Y}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => A p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (h : ∀ k W, A t y (pathSymbol s (unit k) W) = pathSymbol s (unit k) (A t y W)) :
    pathHessian he u s 0 0 (fun t y => A t y (V t y)) t y =
      A t y (pathHessian he u s 0 0 V t y) + valueCommutator he u s A t y (V t y) := by
  have h1 (k : Fin 4) : pathDeriv e (fun t y => A t y (V t y)) t y (unit k) =
      pathDeriv e A t y (unit k) (V t y) + A t y (pathDeriv e V t y (unit k)) := by
    have h1 := pathDeriv_bilin (e := e) (f := A) (g := V)
      (ContinuousLinearMap.id ℝ (SpinorPair →L[ℝ] SpinorPair)) hA hV (unit k)
    exact h1
  have h0 (W : SpinorPair) : fieldTerm s (direction he u y) ((0 : ℝ → Y → ℍ[ℝ]) t y)
      ((0 : ℝ → Y → ℍ[ℝ]) t y) W = 0 := by
    simp [fieldTerm, massTerm]
  have h2 (c : ℍ[ℝ]) (W W' : SpinorPair) : pathSymbol s c (W + W') =
      pathSymbol s c W + pathSymbol s c W' := (symbolBilin s c).map_add W W'
  have h3 : valueCommutator he u s A t y (V t y) =
      ∑ k, pathSymbol s (unit k) (pathDeriv e A t y (unit k) (V t y)) +
        (sliceTerm u 0 he y (A t y (V t y)) - A t y (sliceTerm u 0 he y (V t y))) := by
    rw [valueCommutator, add_apply, sum_apply]
    rfl
  simp only [pathHessian, h1, h0, h2, h3, add_zero, map_add, map_sum, h, Finset.sum_add_distrib]
  abel

end SeibergWitten.VortexSurface
