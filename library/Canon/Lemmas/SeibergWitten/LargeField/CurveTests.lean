/-
Properties that are tested along smooth curves.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SmoothCurve

/-!
# Tests along smooth curves

A function on a normed space is continuous if it is continuous along each smooth curve. Likewise a
property of points and large numbers holds on a compact set if it holds along each smooth curve.

## Main results

* `SeibergWitten.LargeField.eventually_forall_mem_of_forall_contDiff`: large numbers.
* `SeibergWitten.LargeField.continuous_of_forall_contDiff`: continuity.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.LargeField

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Properties for large numbers** hold on compact sets if they hold along smooth curves. -/
theorem eventually_forall_mem_of_forall_contDiff {M : Set W} (hM : IsCompact M) {p : W → ℝ → Prop}
    (h : ∀ c : ℝ → W, ContDiff ℝ ∞ c → (∀ t, c t ∈ convexHull ℝ M) →
      ∀ᶠ r in atTop, ∀ t ∈ Icc (0 : ℝ) 1, p (c t) r) : ∀ᶠ r in atTop, ∀ w ∈ M, p w r := by
  obtain ⟨n, hn⟩ := exists_forall_mem_of_forall_contDiff hM (p := fun w n => ∀ r : ℝ, n ≤ r → p w r)
    (fun w k l hkl h r hr => h r ((Nat.cast_le.2 hkl).trans hr)) fun c hc hcM => by
      obtain ⟨R, hR⟩ := eventually_atTop.1 (h c hc hcM)
      exact ⟨⌈R⌉₊, fun t ht r hr => hR r ((Nat.le_ceil R).trans hr) t ht⟩
  exact (eventually_ge_atTop (n : ℝ)).mono fun r hr w hw => hn w hw r hr

/-- **Continuity along smooth curves** is continuity. -/
theorem continuous_of_forall_contDiff {X : Type*} [TopologicalSpace X] {f : W → X}
    (h : ∀ c : ℝ → W, ContDiff ℝ ∞ c → ContinuousOn (f ∘ c) (Icc 0 1)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a U hU => ?_
  by_contra hU'
  have h1 (n : ℕ) : ∃ w, ‖w - a‖ ≤ 1 / n.factorial ∧ f w ∉ U := by
    by_contra! h1
    exact hU' (mem_map.2 (mem_of_superset (Metric.closedBall_mem_nhds a
      (by positivity : 0 < 1 / (n.factorial : ℝ))) fun w hw => h1 w (mem_closedBall_iff_norm.1 hw)))
  choose w hwa hw using h1
  obtain ⟨c, hc, hc0, h2, -⟩ := exists_contDiff_pieces (J := Unit) (g := fun _ _ => 1)
    (fun _ => contDiff_const) (b := fun n _ => w n - a) fun _ j =>
      (Real.summable_pow_div_factorial (2 ^ j)).of_nonneg_of_le (fun n => by positivity) fun n =>
        (mul_le_mul_of_nonneg_left (hwa n) (by positivity)).trans_eq (mul_one_div _ _)
  have h3 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two), .of_forall fun n =>
        ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩⟩
  have h4 := (h (fun t => a + c t) (contDiff_const.add hc) 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h3
  simp only [Function.comp_apply, hc0, add_zero] at h4
  obtain ⟨n, hn⟩ := (h4.eventually_mem hU).exists
  have h5 := h2 n 0 (by norm_num)
  simp only [zero_div, add_zero, mul_one, Finset.univ_unique, Finset.sum_singleton, one_smul] at h5
  exact hw n (by simpa [h5] using hn)

end SeibergWitten.LargeField
