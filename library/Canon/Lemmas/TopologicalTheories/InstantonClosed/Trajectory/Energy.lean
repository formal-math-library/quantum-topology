/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# The energy of solutions of the flow equation

For a solution of the flow equation, with no assumption at the ends, the energy `∫ |∂A|²` of an
interval of time is `2π²` times the drop of the perturbed functional.  If the functional is bounded
on a half line and the second derivative in time is bounded, the energy density tends to zero.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_perturbedChernSimons_of_solution`: the energy identity.
* `FarTopology.InstantonClosed.integral_Icc_energy`: the energy of an interval.
* `FarTopology.InstantonClosed.tendsto_energy_atTop`, `..._atBot`: the density tends to zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- **A density that the drop of a bounded function measures tends to zero.**  If `F' = -(c h)`
with `0 < c`, `0 ≤ h` of derivative at most `L`, and `F` is bounded below on a half line, then
`h → 0`. -/
theorem tendsto_zero_of_deriv_eq_neg_mul {F h h' : ℝ → ℝ} {a c L m : ℝ} (hc : 0 < c)
    (hF : ∀ t ≥ a, HasDerivAt F (-(c * h t)) t) (hh : ∀ t ≥ a, HasDerivAt h (h' t) t)
    (h0 : ∀ t ≥ a, 0 ≤ h t) (hL : ∀ t ≥ a, |h' t| ≤ L) (hm : ∀ t ≥ a, m ≤ F t) :
    Tendsto h atTop (𝓝 0) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL a le_rfl)
  have hanti : AntitoneOn F (Ici a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(c * h t)) (convex_Ici a)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => neg_nonpos.2 (mul_nonneg hc.le (h0 t (interior_subset ht)))
  set l := sInf (F '' Ici a)
  have hbdd : BddBelow (F '' Ici a) := ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm t ht⟩
  refine (tendsto_order.2 ⟨fun b hb => ?_, fun ε hε => ?_⟩)
  · filter_upwards [eventually_ge_atTop a] with t ht using hb.trans_le (h0 t ht)
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ > 0, L * δ < ε / 2 :=
    ⟨ε / (2 * (L + 1)), by positivity, by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hTl⟩ := exists_lt_of_csInf_lt (nonempty_Ici.image F)
    (show l < l + c * δ * (ε / 2) by
      have : 0 < c * δ * (ε / 2) := by positivity
      linarith)
  filter_upwards [eventually_ge_atTop T] with t ht
  have hta : a ≤ t := le_trans hT ht
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope F (fun s => -(c * h s))
    (show t < t + δ by linarith)
    (fun s hs => (hF s (hta.trans hs.1)).continuousAt.continuousWithinAt)
    fun s hs => hF s (hta.trans hs.1.le)
  have h1 : F t < l + c * δ * (ε / 2) := (hanti hT hta ht).trans_lt hTl
  have h2 : l ≤ F (t + δ) :=
    csInf_le hbdd ⟨t + δ, show a ≤ t + δ by linarith, rfl⟩
  have h3 : h ξ < ε / 2 := by
    rw [add_sub_cancel_left, eq_div_iff hδ.ne'] at hξ'
    nlinarith [mul_pos hc hδ]
  have h4 : h t - h ξ ≤ L * δ := by
    have hb := (convex_Icc t ξ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h')
      (fun s hs => (hh s (hta.trans hs.1)).hasDerivWithinAt)
      (fun s hs => (Real.norm_eq_abs _).trans_le (hL s (hta.trans hs.1)))
      (right_mem_Icc.2 hξ.1.le) (left_mem_Icc.2 hξ.1.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t ξ,
      abs_of_nonneg (show (0 : ℝ) ≤ ξ - t by linarith [hξ.1])] at hb
    refine (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left ?_ hL0))
    linarith [hξ.2]
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {A : ℝ → Form M}

/-- **The energy identity** for a solution of the flow equation. -/
theorem hasDerivAt_perturbedChernSimons_of_solution (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {t : ℝ}
    (hflow : formVelocity A t = vectorField P π (A t)) :
    HasDerivAt (fun s => perturbedChernSimons P π (A s))
      (-(1 / (2 * Real.pi ^ 2) * l2Inner e (formVelocity A t) (formVelocity A t))) t := by
  simpa only [← hflow, neg_mul] using hasDerivAt_perturbedChernSimons (P := P) (π := π) hA hA' t

/-- The energy density of a smooth path is continuous. -/
theorem continuous_energy (e : OrientedFrame o) (hA : IsSmoothPath A) :
    Continuous fun t => l2Inner e (formVelocity A t) (formVelocity A t) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_l2Inner e (isSmoothPath_formVelocity hA)
    (isSmoothPath_formVelocity hA) t).continuousAt

/-- **The energy of an interval of time** is `2π²` times the drop of the perturbed functional. -/
theorem integral_Icc_energy (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {a b : ℝ}
    (hab : a ≤ b) (hflow : ∀ t ∈ Icc a b, formVelocity A t = vectorField P π (A t)) :
    ∫ t in Icc a b, l2Inner e (formVelocity A t) (formVelocity A t) =
      2 * Real.pi ^ 2 * (perturbedChernSimons P π (A a) - perturbedChernSimons P π (A b)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -(2 * Real.pi ^ 2) * perturbedChernSimons P π (A s))
    (f' := fun s => l2Inner e (formVelocity A s) (formVelocity A s)) (a := a) (b := b)
    (fun t ht => ?_) ((continuous_energy e hA).intervalIntegrable a b)
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h
    rw [h]
    ring
  · rw [uIcc_of_le hab] at ht
    refine ((hasDerivAt_perturbedChernSimons_of_solution hA hA' (hflow t ht)).const_mul
      (-(2 * Real.pi ^ 2))).congr_deriv ?_
    field_simp

/-- A bound for the derivative of the energy density. -/
theorem exists_abs_deriv_energy_le (hA : IsSmoothPath A) {L : ℝ} :
    ∃ K : ℝ, ∀ t, (∀ i x, ‖formVelocity A t i x‖ ≤ L) →
      (∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L) →
        |deriv (fun s => l2Inner e (formVelocity A s) (formVelocity A s)) t| ≤ K := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨2 * (3 * max L 0 * max L 0 * (Manifold.frameVolume e.toFun).real univ),
    fun t h1 h2 => ?_⟩
  rw [(hasDerivAt_l2Inner e (isSmoothPath_formVelocity hA) (isSmoothPath_formVelocity hA) t).deriv,
    two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_l2Inner_le (le_max_right _ _) (fun i x => (h2 i x).trans (le_max_left _ _))
      fun i x => (h1 i x).trans (le_max_left _ _))
    (abs_l2Inner_le (le_max_right _ _) (fun i x => (h1 i x).trans (le_max_left _ _))
      fun i x => (h2 i x).trans (le_max_left _ _)))

/-- **The density of the energy tends to zero at `+∞`** when the functional is bounded below and
the first two derivatives in time are bounded. -/
theorem tendsto_energy_atTop (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {a L m : ℝ}
    (hflow : ∀ t ≥ a, formVelocity A t = vectorField P π (A t))
    (hv : ∀ t ≥ a, ∀ i x, ‖formVelocity A t i x‖ ≤ L)
    (hv' : ∀ t ≥ a, ∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L)
    (hm : ∀ t ≥ a, m ≤ perturbedChernSimons P π (A t)) :
    Tendsto (fun t => l2Inner e (formVelocity A t) (formVelocity A t)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_energy_le (e := e) (L := L) hA
  exact tendsto_zero_of_deriv_eq_neg_mul (by positivity)
    (fun t ht => hasDerivAt_perturbedChernSimons_of_solution hA hA' (hflow t ht))
    (fun t _ => (hasDerivAt_l2Inner e (isSmoothPath_formVelocity hA)
      (isSmoothPath_formVelocity hA) t).differentiableAt.hasDerivAt)
    (fun t _ => l2Inner_self_nonneg _) (fun t ht => hK t (hv t ht) (hv' t ht)) hm

/-- **The density of the energy tends to zero at `-∞`** when the functional is bounded above and
the first two derivatives in time are bounded. -/
theorem tendsto_energy_atBot (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {b L m : ℝ}
    (hflow : ∀ t ≤ b, formVelocity A t = vectorField P π (A t))
    (hv : ∀ t ≤ b, ∀ i x, ‖formVelocity A t i x‖ ≤ L)
    (hv' : ∀ t ≤ b, ∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L)
    (hm : ∀ t ≤ b, perturbedChernSimons P π (A t) ≤ m) :
    Tendsto (fun t => l2Inner e (formVelocity A t) (formVelocity A t)) atBot (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_energy_le (e := e) (L := L) hA
  have hle : ∀ {t : ℝ}, -b ≤ t → -t ≤ b := fun h => by linarith
  set h := fun t => l2Inner e (formVelocity A t) (formVelocity A t)
  have key : Tendsto (fun t => h (-t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_eq_neg_mul (F := fun t => -perturbedChernSimons P π (A (-t)))
      (h' := fun t => -deriv h (-t)) (a := -b) (m := -m) (L := K) (c := 1 / (2 * Real.pi ^ 2))
      (by positivity) (fun t ht => ?_) (fun t _ => ?_) (fun t _ => l2Inner_self_nonneg _)
      (fun t ht => ?_) fun t ht => neg_le_neg (hm _ (hle ht))
    · refine ((hasDerivAt_perturbedChernSimons_of_solution hA hA' (hflow _ (hle ht))).comp t
        (hasDerivAt_neg t)).neg.congr_deriv ?_
      ring
    · refine ((hasDerivAt_l2Inner e (isSmoothPath_formVelocity hA)
        (isSmoothPath_formVelocity hA) (-t)).differentiableAt.hasDerivAt.comp t
          (hasDerivAt_neg t)).congr_deriv ?_
      ring
    · rw [abs_neg]
      exact hK _ (hv _ (hle ht)) (hv' _ (hle ht))
  simpa [Function.comp_def] using key.comp tendsto_neg_atBot_atTop

end FarTopology.InstantonClosed
