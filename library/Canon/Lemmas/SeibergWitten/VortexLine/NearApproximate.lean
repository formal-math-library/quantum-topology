/-
Approximate solutions are near vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# Approximate solutions are near vortices

## Main results

* `SeibergWitten.VortexLine.exists_norm_sub_vortex_le`: the difference is bounded in the tubes.
* `SeibergWitten.VortexLine.exists_isNear_of_isApproximate`: approximate solutions are near.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The coefficients of the flow along a closed orbit are bounded. -/
theorem LinearTube.exists_norm_flow_le (T : LinearTube e) :
    ∃ M : ℝ, ∀ t z, |T.rotation t| ≤ M ∧ ‖flow (T.rotation t) (T.shear t) z‖ ≤ M * ‖z‖ := by
  obtain ⟨a, ha⟩ := (Function.Periodic.isBounded_of_continuous (f := T.rotation) T.rotation_add
    T.period_pos.ne' T.contDiff_rotation.continuous).exists_norm_le
  obtain ⟨c, hc⟩ := (Function.Periodic.isBounded_of_continuous (f := T.shear) T.shear_add
    T.period_pos.ne' T.contDiff_shear.continuous).exists_norm_le
  have ha' (t : ℝ) : |T.rotation t| ≤ a := ha _ (Set.mem_range_self t)
  have hc' (t : ℝ) : ‖T.shear t‖ ≤ c := hc _ (Set.mem_range_self t)
  refine ⟨a + c, fun t z => ⟨(ha' t).trans (by linarith [(norm_nonneg _).trans (hc' t)]), ?_⟩⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Complex.norm_conj, ← add_mul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (add_le_add (ha' t) (hc' t)) (norm_nonneg z)

variable {ι : Type*} [Finite ι] {T : ι → LinearTube e} {κ : ℝ} {d : ι → ℕ} {q α : ι → ℂ → ℂ}
  {x : MonopoleFloer.Field Y} {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- Approximate solutions differ from vortices by bounded fields in the tubes. -/
theorem exists_norm_sub_vortex_le (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    (hη : ∀ i, IsDecaying (η i)) (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ w,
      IsApproximate T κ q α x η C ρ w → ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 3 →
        ‖extendedSection (0, w) (T i p) -
          pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0‖ ≤ K := by
  have h1 (i : ι) : ∃ B : ℝ, ∀ t z, ∀ ρ : ℝ, 0 < ρ →
      ‖vortexSection κ (q i) (α i) ρ ((T i).rotation t) ((T i).shear t) z +
        √(2 * κ) • pairValue 0 (η i t (ρ * z)) -
          pairValue !₂[ρ * q i (ρ * z), ρ * √(2 * κ) * α i (ρ * z)] 0‖ ≤ B := by
    obtain ⟨M, hM⟩ := (T i).exists_norm_flow_le
    obtain ⟨K, hK⟩ := (h i).exists_norm_mul_le
    obtain ⟨c, hc, hB⟩ := (hη i).2
    obtain ⟨B, hB⟩ := hB 0
    refine ⟨K * M + M / 2 + √(2 * κ) * |B|, fun t z ρ hρ => ?_⟩
    set r : ℝ := (conj (ρ * q i (ρ * z)) * flow ((T i).rotation t) ((T i).shear t) z).re +
      (T i).rotation t / 2 with hr
    have e1 : vortexSection κ (q i) (α i) ρ ((T i).rotation t) ((T i).shear t) z +
        √(2 * κ) • pairValue 0 (η i t (ρ * z)) -
          pairValue !₂[ρ * q i (ρ * z), ρ * √(2 * κ) * α i (ρ * z)] 0 =
        pairValue 0 (!₂[I * r, 0] + √(2 * κ) • η i t (ρ * z)) := by
      have e2 (a b : EuclideanSpace ℂ (Fin 2)) : pairValue a b = pairEquiv (a, b) := rfl
      rw [vortexSection, e2, e2, e2, e2, ← map_smul, ← map_add, ← map_sub]
      congr 1
      simp [hr]
    have e3 (b : EuclideanSpace ℂ (Fin 2)) : ‖pairValue 0 b‖ = ‖b‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pairValue_sq, norm_zero]
      ring
    have e4 : ‖(!₂[I * r, 0] : EuclideanSpace ℂ (Fin 2))‖ = |r| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq_eq_abs]
    have e5 : |r| ≤ K * M + M / 2 := by
      have h2 := (hK (ρ * z)).1
      have h3 := (hM t z).2
      have h4 : |(conj (ρ * q i (ρ * z)) * flow ((T i).rotation t) ((T i).shear t) z).re| ≤
          K * M := by
        refine (abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at h2
        calc _ ≤ ρ * ‖q i (ρ * z)‖ * (M * ‖z‖) := by gcongr
          _ = ‖q i (ρ * z)‖ * (ρ * ‖z‖) * M := by ring
          _ ≤ K * M := mul_le_mul_of_nonneg_right h2 ((abs_nonneg _).trans (hM t z).1)
      have h5 : |(T i).rotation t / 2| ≤ M / 2 := by
        rw [abs_div, abs_two]
        linarith [(hM t z).1]
      exact (abs_add_le _ _).trans (add_le_add h4 h5)
    have e6 : ‖η i t (ρ * z)‖ ≤ |B| := by
      have h2 := hB (t, ρ * z)
      rw [norm_iteratedFDeriv_zero] at h2
      refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg B) (Real.exp_le_one_iff.2 (by
        nlinarith [norm_nonneg (ρ * z)]))
    rw [e1, e3]
    refine (norm_add_le _ _).trans (add_le_add (e4.trans_le e5) ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left e6 (Real.sqrt_nonneg _)
  choose B hB using h1
  obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
  refine ⟨|C| + |B₀|, by positivity, fun ρ hρ w hw i p hp => ?_⟩
  have h2 := hw.norm_sub_le i p hp
  have h3 := hB i p.1 p.2 ρ (one_pos.trans_le hρ)
  have h4 : ‖extendedSection (0, w) (T i p) -
      vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))‖ ≤ |C| :=
    (le_mul_of_one_le_right (norm_nonneg _) hρ).trans (h2.trans (le_abs_self C))
  have h5 := norm_add_le _ _ |>.trans (add_le_add h4 (h3.trans ((hB₀ ⟨i, rfl⟩).trans
    (le_abs_self B₀))))
  refine le_trans (le_of_eq (congrArg norm ?_)) h5
  abel

/-- **Approximate solutions are near vortices.** -/
theorem exists_isNear_of_isApproximate (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    (hη : ∀ i, IsDecaying (η i)) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      IsApproximate T κ q α x η C ρ w → IsNear T κ q α x δ ρ w := by
  obtain ⟨K, hK, hB⟩ := exists_norm_sub_vortex_le (T := T) (x := x) h hη C
  refine ⟨max 1 ((|C| + K) / δ), fun ρ hρ w hw => ?_⟩
  have hρδ : |C| + K ≤ δ * ρ := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hρ)
  refine ⟨hw.smooth, fun i p hp => (hB ρ ((le_max_left _ _).trans hρ) w hw i p hp).trans
    (by linarith [abs_nonneg C]), fun y hy => ?_⟩
  have h2 := hw.norm_vacuum_le y hy
  exact ⟨h2.1.trans ((le_abs_self C).trans (by linarith)),
    h2.2.trans ((le_abs_self C).trans (by linarith))⟩

end SeibergWitten.VortexLine
