/-
Rules for the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Rules for the linearised equations on the product

The linearised Seiberg-Witten equations are a differential operator of order one, and the connection
and the spinor at which they are linearised occur in the terms of order zero.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_smul`: the rule of Leibniz.
* `SeibergWitten.VortexSurface.pathHessian_sub`: the difference of two variations.
* `SeibergWitten.VortexSurface.pathHessian_eq_add`: another connection and another spinor.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s t : ℝ}
  {y : Y}

/-- **The rule of Leibniz.** -/
theorem pathHessian_smul {f : ℝ → Y → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) :
    pathHessian he u s A φ (fun t y => f t y • V t y) t y =
      f t y • pathHessian he u s A φ V t y + pathSymbol s (pathGradient e f t y) (V t y) := by
  have h1 (k : Fin 4) := pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) hf hV (unit k)
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  have h2 : fieldTerm s (direction he u y) (A t y) (φ t y) (f t y • V t y) =
      f t y • fieldTerm s (direction he u y) (A t y) (φ t y) (V t y) := by
    rw [fieldTerm, fieldTerm, map_smul, smul_add]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm ?_))
    change (1 / 2 : ℝ) • (_ * (f t y • (V t y).snd) * _) =
      f t y • (1 / 2 : ℝ) • (_ * (V t y).snd * _)
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  simp only [pathHessian, h1, h2, map_smul, pathGradient, ← symbolBilin_apply, map_add, map_sum,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum, sum_apply, smul_apply]
  abel

/-- The linearised equations are linear. -/
theorem pathHessian_sub {W : ℝ → Y → SpinorPair}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => W p.1 p.2)
      (t, y)) :
    pathHessian he u s A φ (fun t y => V t y - W t y) t y =
      pathHessian he u s A φ V t y - pathHessian he u s A φ W t y := by
  have h1 (k : Fin 4) : pathDeriv e (fun t y => V t y - W t y) t y (unit k) =
      pathDeriv e V t y (unit k) - pathDeriv e W t y (unit k) := by
    have h2 := pathDeriv_add (e := e) (f := fun t y => V t y - W t y) (hV.sub hW) hW (unit k)
    simp only [sub_add_cancel] at h2
    exact eq_sub_of_add_eq h2.symm
  have h2 : fieldTerm s (direction he u y) (A t y) (φ t y) (V t y - W t y) =
      fieldTerm s (direction he u y) (A t y) (φ t y) (V t y) -
        fieldTerm s (direction he u y) (A t y) (φ t y) (W t y) := by
    rw [fieldTerm, fieldTerm, fieldTerm, map_sub, add_sub_add_comm]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (sub_zero _).symm ?_))
    change (1 / 2 : ℝ) • (_ * ((V t y).snd - (W t y).snd) * _) =
      (1 / 2 : ℝ) • (_ * (V t y).snd * _) - (1 / 2 : ℝ) • (_ * (W t y).snd * _)
    rw [mul_sub, sub_mul, smul_sub]
  simp only [pathHessian, h1, h2, map_sub, ← symbolBilin_apply, Finset.sum_sub_distrib]
  abel

/-- The linearised equations at another connection and another spinor. -/
theorem pathHessian_eq_add (A φ A' φ' : ℝ → Y → ℍ[ℝ]) : pathHessian he u s A' φ' V t y =
    pathHessian he u s A φ V t y +
      fieldTerm s (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (V t y) := by
  have h (n : Fin 3 → ℝ) (a b χ ψ : ℍ[ℝ]) (W : SpinorPair) :
      fieldTerm s n b ψ W = fieldTerm s n a χ W + fieldTerm s n (b - a) (ψ - χ) W := by
    have h1 : massTerm (ψ * imQ n) W =
        massTerm (χ * imQ n) W + massTerm ((ψ - χ) * imQ n) W := by
      rw [← add_apply, ← map_add, ← add_mul, add_sub_cancel]
    have h2 : b.im - (s * b.re : ℝ) =
        a.im - (s * a.re : ℝ) + ((b - a).im - (s * (b - a).re : ℝ)) := by
      ext <;> simp
      ring
    rw [fieldTerm, fieldTerm, fieldTerm, h1, h2, add_add_add_comm]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (zero_add _).symm ?_))
    change (1 / 2 : ℝ) • ((_ + _) * W.snd * imQ n) =
      (1 / 2 : ℝ) • (_ * W.snd * imQ n) + (1 / 2 : ℝ) • (_ * W.snd * imQ n)
    rw [add_mul, add_mul, smul_add]
  rw [pathHessian, pathHessian, add_assoc _ (fieldTerm _ _ _ _ _), ← h]

end SeibergWitten.VortexSurface
