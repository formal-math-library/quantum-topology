/-
Sections whose zeros are near an axis have nearly the same length.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.MomentLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLength

/-!
# The length near an axis

Near a simple sheet whose zeros are near the axis a section has nearly the length of the radial
vortex. So two such sections have nearly the same length.

## Main result

* `SeibergWitten.VortexPosition.exists_abs_norm_sub_norm_le`
-/

open Complex Filter Metric Set
open scoped Topology

namespace SeibergWitten.VortexPosition

/-- The least length of vectors with a given second coordinate. -/
private theorem exists_isLeast {K : ℝ} {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ x, ‖x‖ ≤ K * ‖L x‖) (c : ℂ) :
    ∃ d, 0 ≤ d ∧ IsLeast {s | ∃ x : ℂ × ℂ, (L x).2 = c ∧ s = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (d ^ 2) := by
  have h1 : Function.Injective L := (injective_iff_map_eq_zero _).2 fun x hx => by
    simpa [hx] using hL x
  obtain ⟨x₀, hx₀⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) h1 (0, c)
  have h2 : IsClosed {x | (L x).2 = c} := isClosed_eq (by fun_prop) continuous_const
  have h3 : Continuous fun x : ℂ × ℂ => ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by fun_prop
  have h4 : Tendsto (fun x : ℂ × ℂ => ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) (cocompact _) atTop := by
    refine tendsto_atTop_mono (fun x => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ × ℂ)))
    rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> simp [Prod.norm_def, h]
  obtain ⟨x, hx, hxm⟩ := h3.continuousOn.exists_isMinOn' h2 (x₀ := x₀) (congrArg Prod.snd hx₀)
    ((h4.eventually_ge_atTop _).filter_mono inf_le_left)
  refine ⟨√(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2), Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨⟨x, hx, rfl⟩, fun s ⟨y, hy, hs⟩ => hs ▸ hxm hy⟩

/-- **Two sections whose zeros are near the axis** have nearly the same length. -/
theorem exists_abs_norm_sub_norm_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r δ : ℝ) (w : Fin 2 → ℂ × ℂ → ℂ)
      (A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ), C ≤ r → C * δ ≤ 1 → 1 ≤ K * δ * √r → IsAlongAxis J K →
      (∀ ζ x, ‖ζ‖ < 2 → L (ζ, 0) (I • x) = I • L (ζ, 0) x) →
      (∀ j, IsNearAxis J K r δ (w j) (A j) ∧ HasVortexTrace L K r (ball 0 2) (w j) (A j) ∧
        ∀ p ∈ ball (0 : ℂ × ℂ) 1, w j p = 0 → C * √r * ‖p.2‖ ≤ 1) →
      ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2), |‖w 0 p‖ - ‖w 1 p‖| ≤ ε := by
  obtain ⟨C₀, hC₀, hzero⟩ := exists_exists_eq_zero K
  obtain ⟨f, hf⟩ := VortexLine.exists_isProfile one_half_pos
  by_contra! H
  choose J L r δ w A hr hδ hδr hJ hL h p hp hpε using fun n : ℕ =>
    H (C₀ + n + 1) (by positivity)
  have hn : Tendsto (fun n : ℕ => C₀ + n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hr1 : Tendsto (fun n => √(r n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono hr hn)
  have hr0 (n : ℕ) : 0 < r n := lt_of_lt_of_le (by positivity) (hr n)
  have hrr (n : ℕ) : 2 * (1 / 2) * √(r n) ^ 2 = r n := by
    rw [Real.sq_sqrt (hr0 n).le]
    ring
  have hδ0 (n : ℕ) : 0 ≤ δ n := (pos_of_mul_pos_right (pos_of_mul_pos_left
    (one_pos.trans_le (hδr n)) (Real.sqrt_nonneg _))
      ((h n 0).1.isVortexSection.nonneg (hr0 n) (mem_ball_self two_pos))).le
  have hδ' : Tendsto δ atTop (𝓝 0) := squeeze_zero hδ0
    (fun n => (le_div_iff₀' (by positivity)).2 (hδ n)) (hn.const_div_atTop 1)
  have hp' (n : ℕ) : ‖(p n).1‖ < 1 / 2 ∧ ‖(p n).2‖ < 1 / 2 := by
    simpa [Prod.norm_def] using hp n
  choose d hd using fun n => exists_isLeast (fun x => ((h n 0).2.1 ((p n).1, 0) (by
    simp; linarith [(hp' n).1])).1 x |>.1) (√(r n) * (p n).2)
  have key (j : Fin 2) := tendsto_norm_sub_of_zeros (κ := 1 / 2) one_half_pos hr1 hJ hL
    (fun n => by rw [hrr]; exact (h n j).1) (fun n => by rw [hrr]; exact (h n j).2.1) hδ' hδr hf
    (ζ := fun n => (p n).1) (z := fun n => (p n).2)
    (fun n => ⟨(hp' n).1.le, (hp' n).2.le.trans one_half_lt_one.le⟩)
    (fun η hη => by
      filter_upwards [(hn.const_div_atTop 1).eventually_le_const hη] with n h1
      have hC : C₀ ≤ C₀ + n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      obtain ⟨x, hx, hwx⟩ := hzero (J n) (r n) (δ n) (w n j) (A n j) (hC.trans (hr n))
        ((mul_le_mul_of_nonneg_right hC (hδ0 n)).trans (hδ n)) (hJ n) (h n j).1 (p n).1
        (mem_ball_zero_iff.2 ((hp' n).1.trans one_half_lt_one))
      refine ⟨x, hwx, le_trans ?_ h1⟩
      rw [le_div_iff₀' (by positivity), ← mul_assoc]
      exact (h n j).2.2 (_, x) (mem_ball_zero_iff.2 (max_lt ((hp' n).1.trans one_half_lt_one)
        (mem_ball_zero_iff.1 hx))) hwx) hd
  have h1 := ((key 0).sub (key 1)).abs
  simp only [sub_sub_sub_cancel_right, sub_zero, abs_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
  exact hn.not_gt (hpε n)

end SeibergWitten.VortexPosition
