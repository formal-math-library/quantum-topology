/-
The energy of exact solutions of the Seiberg-Witten equations near surfaces.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.SeibergWitten.VortexEnd.ExactLines

/-!
# The energy of exact solutions near surfaces

## Main result

* `SeibergWitten.VortexEnd.StillSet.AreLines.exists_integral_fieldNorm_le`: the energy is at most a
  multiple of the strength of the perturbation.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {T : ι → VortexLine.LinearTube e} {V : Set Y} {Z Z₀ : Set (ℝ × Y)}
  {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} {w : ℝ → ℝ → Y → Fin 3 → ℝ}
  {x y : ℝ → MonopoleFloer.Field Y} {z : ℝ → ℝ → MonopoleFloer.Field Y}

/-- **The energy** of the solutions is at most a multiple of `r`. -/
theorem StillSet.AreLines.exists_integral_fieldNorm_le (h : N.AreLines v T V Z Z₀ b η w x y z) :
    ∃ E, ∀ᶠ r in atTop, ∀ s t, s ≤ t →
      ∫ t in s..t, fieldNorm e 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r := by
  obtain ⟨E, hE⟩ := h.exists_hasZeroLimit
  refine ⟨4 * E, by_contra fun hn => ?_⟩
  obtain ⟨r, hr, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  have h2 := hE (fun _ _ => 0) (hasBoundedDerivs_const he contMDiff_const) (fun _ _ => rfl) r hr
  obtain ⟨i, ⟨h3, -⟩, h4⟩ := (h2.eventually_flow.and h2.eventually_integral_le).exists
  refine h1 i fun s t hst => ?_
  have hd := isSmoothFamily_timeDeriv h3 1
  have h5 (t : ℝ) : ∫ y, ‖extendedSection ((0, timeDeriv 1 (z (r i)) t) : Extended Y) y‖ ^ 2
      ∂frameVolume e = fieldInner e (timeDeriv 1 (z (r i)) t) (timeDeriv 1 (z (r i)) t) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← real_inner_self_eq_norm_sq, inner_extendedSection, Pi.zero_apply, mul_zero,
      zero_add]
  have h6 := h4 (max |s| |t|)
  simp only [h5] at h6
  have h7 : -max |s| |t| ≤ s := by linarith [neg_abs_le s, le_max_left |s| |t|]
  have h8 : t ≤ max |s| |t| := (le_abs_self t).trans (le_max_right _ _)
  have hc := (contDiff_fieldInner he hd hd).continuous
  have hf := continuous_fieldNorm_sq he hd 0
  refine (intervalIntegral.integral_mono_interval h7 hst h8 (ae_of_all _ fun _ => sq_nonneg _)
    (hf.intervalIntegrable _ _)).trans ((intervalIntegral.integral_mono_on (h7.trans (hst.trans h8))
      (hf.intervalIntegrable _ _) ((hc.const_mul 4).intervalIntegrable _ _) fun t _ =>
        fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hd t)).trans ?_)
  rw [intervalIntegral.integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h6 zero_le_four

end SeibergWitten.VortexEnd
