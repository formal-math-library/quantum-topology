/-
Static pairs which agree with two pairs near an explicit pair.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum

/-!
# Pairs between two pairs near a start

Two static pairs are near the same approximate solution with thin vortices, one of them only over a
part of the manifold. There is a pair near this solution that agrees with one of them over a smaller
part, and with the other one far away.

## Main definition

* `SeibergWitten.VortexSurface.mixedPair`: the pair between two pairs.

## Main result

* `SeibergWitten.VortexSurface.IsNearbyOver.mixedPair`: it is near the approximate solution.
-/

open Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion
open private isSlowlySmall_of_norm_le from Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*}

/-- The static pair which is `y` where `χ` is one, and `x` where `χ` is zero. -/
def mixedPair (χ : Y → ℝ) (x y : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (fun q => x.1 q + χ q • (y.1 q - x.1 q), fun q => x.2 q + χ q • (y.2 q - x.2 q))

theorem mixedPair_of_eq_one {χ : Y → ℝ} {x y : MonopoleFloer.Field Y} {q : Y} (h : χ q = 1) :
    (mixedPair χ x y).1 q = y.1 q ∧ (mixedPair χ x y).2 q = y.2 q := by
  simp [mixedPair, h]

theorem mixedPair_self (χ : Y → ℝ) (x : MonopoleFloer.Field Y) : mixedPair χ x x = x := by
  simp [mixedPair]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : Y → Fin 3 → ℝ} {τ τ' ρ : ℝ} {A φ : Y → ℍ[ℝ]}
  {B : Set Y} {V W : Y → SpinorPair} {x y : MonopoleFloer.Field Y} {χ : Y → ℝ}

/-- **The pair between two pairs near a start** is near it everywhere. -/
theorem IsNearbyOver.mixedPair (hx : IsNearbyOver he u v m τ ρ A φ univ V x)
    (hy : IsNearbyOver he u v m τ ρ A φ B W y) (hn : Continuous (direction he u))
    (hv : Continuous v) (hm : Continuous m) (hρ : 0 < ρ) (hτ : 2 ≤ ρ ^ (τ' - τ))
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (h01 : ∀ q, χ q ∈ Icc 0 1) (h0 : ∀ q ∉ B, χ q = 0) :
    IsNearbyOver he u v m τ' ρ A φ univ (fun q => V q + χ q • (W q - V q)) (mixedPair χ x y) where
  contMDiff := hx.contMDiff.add (hχ.smul (hy.contMDiff.sub hx.contMDiff))
  isSlowlySmall := by
    have h1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) (q : Y) :
        ‖a + χ q • (b - a)‖ ≤ ‖a‖ + ‖b‖ := by
      have h2 : a + χ q • (b - a) = (1 - χ q) • a + χ q • b := by module
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [(h01 q).2])]
        exact mul_le_of_le_one_left (norm_nonneg a) (by linarith [(h01 q).1])
      · rw [norm_smul, Real.norm_of_nonneg (h01 q).1]
        exact mul_le_of_le_one_left (norm_nonneg b) (h01 q).2
    have h2 (t : ℝ) (q : Y) :
        fastVariation he u (fun _ => v) (fun _ => m) (fun _ _ => 1)
          (fun _ q => V q + χ q • (W q - V q)) t q =
        fastVariation he u (fun _ => v) (fun _ => m) (fun _ _ => 1) (fun _ => V) t q +
          χ q • (fastVariation he u (fun _ => v) (fun _ => m) (fun _ _ => 1) (fun _ => W) t q -
            fastVariation he u (fun _ => v) (fun _ => m) (fun _ _ => 1) (fun _ => V) t q) := by
      have h3 := isLinearMap_slowPart (v q) (m q) (direction he u q)
      simp only [fastVariation, h3.map_add, h3.map_smul, h3.map_sub]
      module
    exact isSlowlySmall_of_norm_le hn (hv.comp continuous_snd) (hm.comp continuous_snd)
      continuous_const hρ hτ (hv.comp continuous_snd) (hv.comp continuous_snd)
      (hm.comp continuous_snd) (hm.comp continuous_snd) continuous_const continuous_const
      ((hx.contMDiff.continuous.add (hχ.continuous.smul
        (hy.contMDiff.continuous.sub hx.contMDiff.continuous))).comp continuous_snd)
      (hx.contMDiff.continuous.comp continuous_snd) (hy.contMDiff.continuous.comp continuous_snd)
      hx.isSlowlySmall hy.isSlowlySmall (fun _ q => h1 _ _ q)
      fun t q => (congrArg norm (h2 t q)).trans_le (h1 _ _ q)
  form_eq q _ := by
    by_cases hq : q ∈ B
    · have h1 := hx.form_eq q (mem_univ q)
      have h2 := hy.form_eq q hq
      have h3 : imQ ((SeibergWitten.VortexSurface.mixedPair χ x y).1 q) =
          imQ (x.1 q) + χ q • (imQ (y.1 q) - imQ (x.1 q)) := by
        change imQCLM (x.1 q + χ q • (y.1 q - x.1 q)) = _
        rw [map_add, map_smul, map_sub]
        rfl
      rw [h3, ← h1, ← h2]
      change A q - 2 * star ((V q).fst + χ q • ((W q).fst - (V q).fst)) = _
      rw [star_add, Quaternion.star_smul, star_sub, mul_add, mul_smul_comm, mul_sub]
      module
    · have h1 := hx.form_eq q (mem_univ q)
      simpa [SeibergWitten.VortexSurface.mixedPair, h0 q hq] using h1
  spinor_eq q _ := by
    by_cases hq : q ∈ B
    · have h1 := hx.spinor_eq q (mem_univ q)
      have h2 := hy.spinor_eq q hq
      change φ q + ((V q).snd + χ q • ((W q).snd - (V q).snd)) = x.2 q + χ q • (y.2 q - x.2 q)
      rw [← h1, ← h2]
      module
    · have h1 := hx.spinor_eq q (mem_univ q)
      simpa [SeibergWitten.VortexSurface.mixedPair, h0 q hq] using h1

end SeibergWitten.VortexSurface
