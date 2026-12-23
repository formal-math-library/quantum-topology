/-
Monopoles are non-degenerate if the linearised equations on the product are bounded below.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath
import Canon.Lemmas.SeibergWitten.VortexSurface.NoObstruction

/-!
# Lower bounds and non-degenerate monopoles

A static solution of the linearised Seiberg-Witten equations on the product of the line with a
three-manifold is the limit of its products with functions of the time that change slowly. So there
are no such solutions if the linearised equations are bounded below on fields with compact support.
At a monopole this excludes variations in the kernel of the Hessian that are orthogonal to the gauge
orbit.

## Main results

* `SeibergWitten.VortexSurface.eq_zero_of_pathMean_le`: there are no static solutions.
* `SeibergWitten.VortexSurface.isNondegenerate_of_pathMean_le`: monopoles are non-degenerate.
-/

open FarTopology.InstantonClosed MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {C : ℝ}

include hu hu0

/-- **There are no static solutions** if the linearised equations are bounded below. -/
theorem eq_zero_of_pathMean_le {s : ℝ} (hs : s = 1 ∨ s = -1) {A φ : Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (h : ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
      pathMean e U ≤ C * pathMean e (pathHessian he u s (fun _ => A) (fun _ => φ) U))
    {V : Y → SpinorPair} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V)
    (h0 : pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0 = 0) : V = 0 := by
  obtain ⟨a, l, -, -, ha, hac, hl, -, -, h1, h2, -⟩ :=
    exists_slow_cutoff (ε := (2 * (|C| + 1))⁻¹) (by positivity)
  have h3 := pathMean_pathHessian_const_smul_le (he := he) hu hu0 hA hφ hs hV ha hac hl.le
    (by positivity) h1 h2
  have h4 := h _ (isTestField_smul hV ha hac)
  rw [h0, meanNorm_zero, zero_add] at h3
  rw [pathMean_smul he hV.continuous hl.le h1] at h4
  have hN : 0 ≤ meanNorm e V := ENNReal.toReal_nonneg
  have h5 : |C| * (2 * (|C| + 1))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h6 : l * meanNorm e V ≤ 1 / 2 * (l * meanNorm e V) :=
    calc l * meanNorm e V ≤ |C| * (l * ((2 * (|C| + 1))⁻¹ * meanNorm e V)) :=
          h4.trans (mul_le_mul (le_abs_self C) h3 (pathMean_nonneg _) (abs_nonneg C))
      _ = |C| * (2 * (|C| + 1))⁻¹ * (l * meanNorm e V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (mul_nonneg hl.le hN)
  have h7 : ‖FrameFields.mk he V hV‖ ≤ 0 := by
    rw [FrameFields.norm_eq, FrameFields.coe_mk]
    exact le_of_mul_le_mul_left (by linarith) hl
  exact congrArg DFunLike.coe (norm_le_zero_iff.1 h7)

/-- **Monopoles are non-degenerate** if the linearised equations on the product are bounded
below. -/
theorem isNondegenerate_of_pathMean_le {w : Y → Fin 3 → ℝ}
    (hw : MonopoleFloer.IsTame he u fun _ => (w, 0)) {x : MonopoleFloer.Field Y}
    (hx : FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w, 0)) x)
    (h : ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → pathMean e U ≤
      C * pathMean e (pathHessian he u (-1) (fun _ y => imQ (x.1 y)) (fun _ => x.2) U)) :
    MonopoleFloer.IsNondegenerate he u (fun _ => (w, 0)) (blowUp e x) := by
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient (q := fun _ => (w, 0)) hn hw.smooth
  have hR : IsMorseAt he u (fun _ => (w, 0)) x := by
    refine ⟨hx.toIsStationary, fun k hk h0 h1 => ?_⟩
    have hV := contMDiff_extendedSection (w := (0, k)) ⟨contMDiff_const, hk⟩
    have h2 : fieldDerivative (gradient he u fun _ => (w, 0)) ![k] x =
        fieldDerivative (gradient he u fun _ => 0) ![k] x := by
      simp only [fieldDerivative, gradient_eq_add he u fun _ => (w, 0)]
      exact Prod.ext (funext fun y => deriv_add_const _) (funext fun y => deriv_add_const _)
    have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) :=
      imQCLM.contMDiff.comp hx.smooth.1
    have h3 := eq_zero_of_pathMean_le hu hu0 (.inr rfl) hA hx.smooth.2 h hV (funext fun y => by
      rw [pathHessian_eq_pairHessian hn hx.smooth (fun _ => rfl) rfl hV, deriv_const, smul_zero,
        zero_add, LinearEquiv.symm_apply_apply, pairHessian, h0, orbitDirection_zero, add_zero,
        ← h2, h1]
      exact congrFun (map_zero extendedSection) y)
    exact congrArg Prod.snd (extendedSection.map_eq_zero_iff.1 h3)
  obtain ⟨_, h1, -⟩ := hR.exists_orbitDirection_add hu hu0 hw 0
  refine (isNondegenerate_blowUp_iff_hasGaugeKernel hu hu0 hw hx).2 fun k hk hk0 => ?_
  obtain ⟨f, v, hf, hv, hkf, hv0, -⟩ := h1 k hk
  have h2 := hg.fieldDerivative_add hx.smooth (isSmoothField_orbitDirection hf hn hx.smooth) hv
  rw [← hkf, hk0, hx.fieldDerivative_orbitDirection hu hu0 hw hf, zero_add] at h2
  exact ⟨f, hf, by rw [hkf, hR.eq_zero v hv hv0 h2.symm, add_zero]⟩

end SeibergWitten.VortexSurface
