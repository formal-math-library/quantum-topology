/-
The values of the perturbed functional at its stationary pairs.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.NearHills
import Canon.Lemmas.MonopoleFloer.Limits.PerturbedValue

/-!
# Values at stationary pairs

If the determinant line has a flat connection, the perturbed functional is bounded on its stationary
pairs.  For perturbations near a given one there is one bound.

## Main result

* `MonopoleFloer.exists_abs_perturbedValue_le`: this bound.
-/

open scoped Manifold ContDiff
open Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q) {c : Y → Fin 3 → ℝ}
  (hc : IsTame he u fun _ => (c, 0))
include hu hu0 hq hc

/-- **The values at stationary pairs are bounded**, uniformly for perturbations with hills. -/
theorem exists_abs_perturbedValue_le (hf : HasFlatConnection he u) : ∃ C,
    ∀ᶠ q' in nearHills he u q, ∀ x, IsStationary he u ((fun _ => (c, 0)) + q') x →
      |perturbedValue he u ((fun _ => (c, 0)) + q') x| ≤ C := by
  have hqc := isTame_add hu hu0 hc hq
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded (lp (fun _ : ℕ => ℝ) 1) hqc
  obtain ⟨R, hR⟩ := exists_fieldNorm_le_of_isStationary hu hu0 hf B
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h0' := isSmoothField_gradient he (SeibergWitten.contMDiff_direction he u hu hu0) h0
  set G := fieldNorm e 0 (gradient he u (fun _ => 0) 0) + |B|
  have hG : 0 ≤ G := add_nonneg (Real.sqrt_nonneg _) (abs_nonneg B)
  obtain ⟨A, hA⟩ := exists_functional_sub_le (he := he) hu hu0 B G (max R 0)
  refine ⟨A, eventually_nearHills_iff.2 fun Q k ε δ q' h => ?_⟩
  have h1 : TendsToPerturbation Q k ((fun _ => (c, 0)) + q) ε δ fun n => (fun _ => (c, 0)) + q' n :=
    { h with eq_add := fun n => by simp only [h.eq_add, add_assoc] }
  filter_upwards [hB _ _ _ _ _ h1] with n hn x hx
  have hp := (h1.isTameFamily hu hu0 hqc).2 n
  obtain ⟨y, ⟨hy, hy0⟩, hyR, hyx⟩ := hR _ hp hn x hx
  have h2 : fieldNorm e 0 (gradient he u ((fun _ => (c, 0)) + q' n) 0) ≤ G := by
    rw [gradient_eq_add]
    refine (fieldNorm_add_le he 0 h0' (isSmoothField_apply hp.smooth h0)).trans
      (add_le_add_right ((hn 0 h0).trans ?_) _)
    simpa using le_abs_self B
  have h3 : fieldNorm e 0 (gradient he u ((fun _ => (c, 0)) + q' n) y) ≤ G := by
    rwa [hy0, fieldNorm_zero_right]
  have h4 : fieldNorm e 0 (0 : Field Y) ≤ max R 0 :=
    (fieldNorm_zero_right 0).trans_le (le_max_right _ _)
  have h5 := hyR.trans (le_max_left R 0)
  have h6 : chernSimonsDirac he u 0 = 0 := by
    rw [chernSimonsDirac_eq _ _ h0]
    simp [functionalDensity]
  have h7 := hA _ hp hn 0 y h0 hy h2 h3 h4 h5
  have h8 := hA _ hp hn y 0 hy h0 h3 h2 h5 h4
  rw [h6, hyx] at h7 h8
  rw [perturbedValue_eq hp.exists_gradient.choose_spec.2 hp.smooth hx.smooth, abs_le]
  constructor <;> linarith

end MonopoleFloer
