/-
Products of fields near a holomorphic curve on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.Windows

/-!
# Products on the product of the line with a three-manifold

The linearised Seiberg-Witten equations at a nearby connection and spinor differ by a product with
the variation. The slow part of its values is small: one of the factors is replaced by its fast
part.

## Main results

* `SeibergWitten.VortexSurface.fieldTerm_eq_shiftTerm`: the change of the linearised equations.
* `SeibergWitten.VortexSurface.pathMean_slowValue_le_mul`: the norm of slow values of products.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The change of the linearised equations under a variation `V`. -/
theorem fieldTerm_eq_shiftTerm (n : Fin 3 → ℝ) (V W : SpinorPair) :
    fieldTerm 1 n (-(2 * star V.fst)) V.snd W = shiftTerm n V W := by
  have h1 : (-(2 * star V.fst)).im - ((1 * (-(2 * star V.fst)).re : ℝ) : ℍ[ℝ]) =
      (2 : ℝ) • V.fst := by
    rw [two_mul, two_smul]
    ext <;> simp
  rw [fieldTerm, shiftTerm, h1, smul_mul_assoc, smul_mul_assoc, smul_smul]
  norm_num

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The slow values of products**: one of the factors is fast. -/
theorem pathMean_slowValue_le_mul {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    {V W G : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2)
    (hW' : Continuous fun p : ℝ × Y => fastVariation he u v m χ W p.1 p.2) (hV : IsCompactPath V)
    (hV' : IsCompactPath (fastVariation he u v m χ V)) {B B' C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ s, windowFour e W s ≤ B) (hB' : ∀ s, windowFour e (fastVariation he u v m χ W) s ≤ B')
    (hG : ∀ t y, ‖χ t y • slowValue (v t y) (m t y) (direction he u y) (G t y)‖ ≤
      C * (‖W t y‖ * ‖fastVariation he u v m χ V t y‖ +
        ‖fastVariation he u v m χ W t y‖ * ‖V t y‖)) :
    pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (G t y)) ≤
      C * (B * pathFour e (fastVariation he u v m χ V) + B' * pathFour e V) := by
  have h1 : IsCompactPath fun t y => ‖W t y‖ * ‖fastVariation he u v m χ V t y‖ :=
    hV'.of_eq_zero (hW.norm.mul hV'.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h2 : IsCompactPath fun t y => ‖fastVariation he u v m χ W t y‖ * ‖V t y‖ :=
    hV.of_eq_zero (hW'.norm.mul hV.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h3 := hV'.pathMean_le_of_windowFour_le he hW zero_le_one hB
    (h := fun t y => ‖W t y‖ * ‖fastVariation he u v m χ V t y‖) fun t y => by simp
  have h4 := hV.pathMean_le_of_windowFour_le he hW' zero_le_one hB'
    (h := fun t y => ‖fastVariation he u v m χ W t y‖ * ‖V t y‖) fun t y => by simp
  have h5 := (h1.norm_le_add he h2 hC hC (h := fun t y => χ t y •
    slowValue (v t y) (m t y) (direction he u y) (G t y)) fun t y => (hG t y).trans_eq (by
      simp [mul_add])).1
  linarith [mul_le_mul_of_nonneg_left h3 hC, mul_le_mul_of_nonneg_left h4 hC]

end SeibergWitten.VortexSurface
