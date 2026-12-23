import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.Compact

/-!
# The cutoff of a swap

Over a narrow band a cutoff takes a value `u`, measured from a gap value, to `(1 - ρ) u`. Where
this is a given positive amount the slope of the cutoff outweighs any bounded slope that `u` has
away from that amount.

## Main results

* `Canon.Sutured.exists_swap_cutoff`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Sutured

/-- A cutoff over a band `[-δ, 0]` of any small width, strictly increasing inside, such that
`(1 - ρ) u` decreases wherever it is a positive amount `w ≥ d`, if `u ≤ B` has slope at most `M`,
and none unless it exceeds `w` by `η`. -/
theorem exists_swap_cutoff {δ₀ η d : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) (hd : 0 < d) (M B : ℝ) :
    ∃ δ ∈ Ioc 0 δ₀, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Monotone ρ ∧ (∀ s, ρ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ -δ → ρ s = 0) ∧ (∀ s, 0 ≤ s → ρ s = 1) ∧ (∀ s, -δ < s → 0 < ρ s) ∧
      (∀ s, 0 < ρ s → ρ s < 1 → 0 < deriv ρ s) ∧
      ∀ s u w D : ℝ, 0 < ρ s → (1 - ρ s) * u = w → d ≤ w → u ≤ B → |D| ≤ M →
        (D ≠ 0 → η ≤ u - w) → (1 - ρ s) * D - deriv ρ s * u < 0 := by
  set b := |B| + 1
  have hb : 0 < b := by positivity
  set K : Set ℝ := Icc 0 1 ∩ smoothTransition ⁻¹' Icc (η / b) (1 - d / b)
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage smoothTransition.continuous)
  have hσ : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hmid : ∀ x, 0 < smoothTransition x → smoothTransition x < 1 → x ∈ Ioo (0 : ℝ) 1 :=
    fun x h0 h1 => ⟨lt_of_not_ge fun h => by simp [smoothTransition.zero_of_nonpos h] at h0,
      lt_of_not_ge fun h => by simp [smoothTransition.one_of_one_le h] at h1⟩
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) hσ.continuousOn fun x hx => by
    obtain ⟨h0, h1⟩ := hmid x (lt_of_lt_of_le (div_pos hη hb) hx.2.1)
      (hx.2.2.trans_lt (by linarith [div_pos hd hb]))
    exact deriv_smoothTransition_pos h0 h1
  set δ := min δ₀ (m * d / (|M| + 1))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδM : δ * |M| < m * d := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < |M| + 1)).1
      (min_le_right δ₀ (m * d / (|M| + 1)) : δ ≤ _)
    linarith
  set ρ : ℝ → ℝ := fun s => smoothTransition (s / δ + 1)
  have hρ : ∀ s, HasDerivAt ρ (deriv smoothTransition (s / δ + 1) * (1 / δ)) s := fun s =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt.comp
      s (((hasDerivAt_id' s).div_const δ).add_const 1)
  refine ⟨δ, ⟨hδ, min_le_left _ _⟩, ρ, smoothTransition.contDiff.comp (by fun_prop),
    smoothTransition.monotone.comp fun s s' h => by gcongr, fun s =>
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s h0 h1 => ?_, fun s u w D h0 hw hdw huB hD hfar => ?_⟩
  · refine smoothTransition.zero_of_nonpos ?_
    have := (div_le_iff₀ hδ).2 (by linarith : s ≤ -1 * δ)
    linarith
  · exact smoothTransition.one_of_one_le (by linarith [div_nonneg hs hδ.le])
  · refine smoothTransition.pos_of_pos ?_
    have := (lt_div_iff₀ hδ).2 (by linarith : -1 * δ < s)
    linarith
  · obtain ⟨hx0, hx1⟩ := hmid _ h0 h1
    rw [(hρ s).deriv]
    exact mul_pos (deriv_smoothTransition_pos hx0 hx1) (by positivity)
  have hle : ρ s ≤ 1 := smoothTransition.le_one _
  have h1 : 0 < 1 - ρ s := lt_of_le_of_ne (by linarith) fun h => by
    rw [← h, zero_mul] at hw
    linarith
  have hu : 0 < u := pos_of_mul_pos_right (hw ▸ hd.trans_le hdw) h1.le
  obtain ⟨hx0, hx1⟩ := hmid _ h0 (by linarith)
  rw [(hρ s).deriv]
  rcases eq_or_ne D 0 with rfl | hne
  · rw [mul_zero, zero_sub]
    exact neg_neg_of_pos
      (mul_pos (mul_pos (deriv_smoothTransition_pos hx0 hx1) (by positivity)) hu)
  have hub : u ≤ b := huB.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have hm' : m ≤ deriv smoothTransition (s / δ + 1) := by
    refine hmK _ ⟨⟨hx0.le, hx1.le⟩, (div_le_iff₀ hb).2 ?_, le_sub_comm.1 ((div_le_iff₀ hb).2 ?_)⟩
    · have h := mul_le_mul_of_nonneg_left hub h0.le
      show η ≤ ρ s * b
      nlinarith [hfar hne]
    · show d ≤ (1 - ρ s) * b
      nlinarith [mul_le_mul_of_nonneg_left hub h1.le]
  have hDM : (1 - ρ s) * D ≤ |M| :=
    le_trans (le_abs_self _) <| by
      rw [abs_mul, abs_of_pos h1]
      nlinarith [le_abs_self M, abs_nonneg D]
  have hsl : m * d / δ ≤ deriv smoothTransition (s / δ + 1) * (1 / δ) * u := by
    have h' : d ≤ u := by nlinarith
    have h'' := hm.le.trans hm'
    calc m * d / δ = m * (1 / δ) * d := by ring
      _ ≤ deriv smoothTransition (s / δ + 1) * (1 / δ) * u := by gcongr
  linarith [(lt_div_iff₀ hδ).2 (mul_comm δ |M| ▸ hδM)]

end Canon.Sutured
