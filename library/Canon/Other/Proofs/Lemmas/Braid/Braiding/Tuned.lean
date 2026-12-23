import Canon.Other.Proofs.Lemmas.Braid.Braiding.Margins
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Tuned parameters

The fades are short against the margins, the lifts are high, and the fades are sharp against the
lifts; the formulas for the profiles on the two halves of a window.
-/

noncomputable section

open scoped Topology
open Set Function Filter

namespace Canon.Braiding

namespace Cutting

variable {L : Link} {ι : Type} {C : Cutting L ι} {e ℓ K ρ c R : ℝ}

/-- The least height of a lift that the margins allow. -/
def minHeight (C : Cutting L ι) (ρ c R : ℝ) : ℝ :=
  1 + 6 * R * C.w + 18 * R ^ 2 / c + 18 * R ^ 3 / (c * ρ) + 12 * R ^ 2 * C.w / (c * ρ) +
    (24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) + 12 * R ^ 2) / c

/-- Parameters fit for the margins. -/
structure Tuned (C : Cutting L ι) [Fintype ι] (ρ c R e ℓ K : ℝ) : Prop
    extends C.Admissible e ℓ where
  margins : C.Margins ρ c R
  ℓ_small : 28 * ℓ * R ^ 4 < c ^ 2
  e_small : 144 * (Fintype.card ι + 1) * e * R ^ 4 < c ^ 2
  e_height : ∀ k, 4 * (Fintype.card ι + 1) * e * |C.height K k| < c
  K_large : C.minHeight ρ c R < K

/-- Margins can be tuned. -/
theorem Margins.exists_tuned [Fintype ι] (h : C.Margins ρ c R) : ∃ e ℓ K, C.Tuned ρ c R e ℓ K := by
  have hc := h.c_pos; have hR := h.one_le; have hw := C.w_pos
  set n : ℝ := Fintype.card ι + 1
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ2⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ C.w / 4 ∧ 28 * ℓ * R ^ 4 < c ^ 2 :=
    ⟨min (C.w / 4) (c ^ 2 / (56 * R ^ 4)), lt_min (by positivity) (by positivity),
      min_le_left _ _, by
        calc 28 * min (C.w / 4) (c ^ 2 / (56 * R ^ 4)) * R ^ 4
            ≤ 28 * (c ^ 2 / (56 * R ^ 4)) * R ^ 4 := by gcongr; exact min_le_right _ _
          _ < c ^ 2 := by field_simp; nlinarith⟩
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ 1 / 24 ∧ 144 * n * e * R ^ 4 < c ^ 2 ∧
      ∀ k, 4 * n * e * |C.height (C.minHeight ρ c R + 1) k| < c := by
    have hlim : ∀ a : ℝ, Tendsto (fun e => a * e) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun a => by
      simpa using ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)) (f := fun e => a * e)
    refine (eventually_mem_nhdsWithin.mono fun e he => he).and
      ((Eventually.mono (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 24)) fun e he => he.2).and
      (((hlim (144 * n * R ^ 4)).eventually (gt_mem_nhds (sq_pos_of_pos hc)) |>.mono fun e he =>
        by linarith).and
      (eventually_all.2 fun k => (hlim (4 * n * |C.height (C.minHeight ρ c R + 1) k|)).eventually
        (gt_mem_nhds hc) |>.mono fun e he => by linarith)))
  obtain ⟨e, he0, he1, he2, he3⟩ := hev.exists
  exact ⟨e, ℓ, C.minHeight ρ c R + 1, ⟨he0, he1, hℓ0, hℓ1⟩, h, hℓ2, he2, he3, by linarith⟩

theorem minHeight_pos (h : C.Margins ρ c R) : 1 ≤ C.minHeight ρ c R := by
  have := h.c_pos; have := h.one_le; have := h.ρ_pos; have := C.w_pos
  simp only [minHeight, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem eventuallyEq_profile {k : ι} {t : ℝ} {m : ℤ}
    (h : C.Admissible e ℓ) (ht : t - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) :
    C.profile e ℓ k =ᶠ[𝓝 t] fun x => C.bump e ℓ k (x - m) := by
  have := C.w_pos
  refine periodize_eventuallyEq (d := C.w / 4) (by linarith) (fun x hx => ?_) (fun x hx => ?_)
    ⟨ht.1, by linarith [ht.2, C.short k]⟩
  · rw [bump, h.rise_eq_zero (by linarith), zero_mul]
  · rw [bump, h.fall_eq_zero (by linarith [C.short k, C.long k]), mul_zero]

section Profiles

variable (h : C.Admissible e ℓ) {k : ι} {t : ℝ} {m : ℤ}
include h

theorem Admissible.eventuallyEq_rise (ht : t - m ∈ Ico (C.lo k - C.w) (C.hi k - C.w / 2)) :
    C.profile e ℓ k =ᶠ[𝓝 t] fun x => C.rise e ℓ k (x - m) := by
  filter_upwards [eventuallyEq_profile h (k := k) (t := t) (m := m)
    ⟨ht.1, by linarith [ht.2, C.w_pos]⟩, Iio_mem_nhds (show t < C.hi k - C.w / 2 + m by
      linarith [ht.2])] with x hx hx'
  rw [hx, h.bump_eq_rise (by linarith [Set.mem_Iio.1 hx'])]

theorem Admissible.eventuallyEq_fall (ht : t - m ∈ Ioc (C.lo k + C.w / 2) (C.hi k + C.w)) :
    C.profile e ℓ k =ᶠ[𝓝 t] fun x => C.fall e ℓ k (x - m) := by
  filter_upwards [eventuallyEq_profile h (k := k) (t := t) (m := m)
    ⟨by linarith [ht.1, C.w_pos], ht.2⟩, Ioi_mem_nhds (show C.lo k + C.w / 2 + m < t by
      linarith [ht.1])] with x hx hx'
  rw [hx, h.bump_eq_fall (by linarith [Set.mem_Ioi.1 hx'])]

theorem Admissible.hasDerivAt_profile_rise
    (ht : t - m ∈ Ico (C.lo k - C.w) (C.hi k - C.w / 2)) :
    HasDerivAt (C.profile e ℓ k)
      (stepSlope e ((t - m - C.lo k) / C.lenLo ℓ k + C.shiftLo k) / C.lenLo ℓ k) t := by
  have := (hasDerivAt_step h.e_pos.ne' _).comp t
    (((((hasDerivAt_id t).sub_const (m : ℝ)).sub_const (C.lo k)).div_const
      (C.lenLo ℓ k)).add_const (C.shiftLo k))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (h.eventuallyEq_rise ht)
  simpa [rise, Function.comp_def, div_eq_mul_inv] using! this

theorem Admissible.hasDerivAt_profile_fall
    (ht : t - m ∈ Ioc (C.lo k + C.w / 2) (C.hi k + C.w)) :
    HasDerivAt (C.profile e ℓ k)
      (-(stepSlope e ((C.hi k - (t - m)) / C.lenHi ℓ k + C.shiftHi k) / C.lenHi ℓ k)) t := by
  have := (hasDerivAt_step h.e_pos.ne' _).comp t
    (((((hasDerivAt_id t).sub_const (m : ℝ)).const_sub (C.hi k)).div_const
      (C.lenHi ℓ k)).add_const (C.shiftHi k))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (h.eventuallyEq_fall ht)
  simpa [fall, Function.comp_def, div_eq_mul_inv, neg_mul] using! this

theorem Admissible.monotone_rise (k : ι) : Monotone (C.rise e ℓ k) := fun x y hxy =>
  monotone_step h.e_pos (by
    have := h.lenLo_pos k
    gcongr)

theorem Admissible.antitone_fall (k : ι) : Antitone (C.fall e ℓ k) := fun x y hxy =>
  monotone_step h.e_pos (by
    have := h.lenHi_pos k
    gcongr)

end Profiles

namespace Tuned

variable [Fintype ι] (h : C.Tuned ρ c R e ℓ K) {j k : ι}
include h

theorem one_lt : 1 < K := (minHeight_pos h.margins).trans_lt h.K_large

theorem abs_height (k : ι) : |C.height K k| = K ^ (C.rank k + 1) := by
  rw [height, abs_mul, abs_side, one_mul, abs_of_pos (pow_pos (by linarith [h.one_lt]) _)]

theorem le_abs_height (k : ι) : K ≤ |C.height K k| := by
  rw [h.abs_height]
  exact le_self_pow₀ h.one_lt.le (Nat.succ_ne_zero _)

theorem mul_abs_height_le (hr : C.rank j < C.rank k) :
    K * |C.height K j| ≤ |C.height K k| := by
  rw [h.abs_height, h.abs_height, ← pow_succ']
  exact pow_le_pow_right₀ h.one_lt.le (by omega)

theorem side_mul_height (k : ι) : C.side k * C.height K k = |C.height K k| := by
  rw [h.abs_height, height, ← mul_assoc]
  cases hv : C.over k <;> simp [side, hv]

theorem K_bounds : 6 * R * C.w < K ∧ 18 * R ^ 2 < c * K ∧ 18 * R ^ 3 < c * ρ * K ∧
    12 * R ^ 2 * C.w < c * ρ * K ∧
    24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) + 12 * R ^ 2 < c * K := by
  have hK := h.K_large
  have := h.margins.c_pos; have := h.margins.one_le; have := h.margins.ρ_pos; have := C.w_pos
  have hcρ : 0 < c * ρ := by positivity
  simp only [minHeight] at hK
  have t1 : 0 ≤ 6 * R * C.w := by positivity
  have t2 : 0 ≤ 18 * R ^ 2 / c := by positivity
  have t3 : 0 ≤ 18 * R ^ 3 / (c * ρ) := by positivity
  have t4 : 0 ≤ 12 * R ^ 2 * C.w / (c * ρ) := by positivity
  have t5 : 0 ≤ (24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) + 12 * R ^ 2) / c := by
    positivity
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩ <;>
    rw [← div_lt_iff₀' (by assumption)] <;> linarith

theorem e_bounds (hcR : c ≤ R) : 24 * e * R ^ 2 < c ∧ 12 * (Fintype.card ι + 1) * e * R < c := by
  have hc := h.margins.c_pos; have hR := h.margins.one_le; have he := h.e_pos
  have hn : (1 : ℝ) ≤ Fintype.card ι + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h1 : 144 * (Fintype.card ι + 1) * e * R ^ 4 < c * R :=
    h.e_small.trans_le (by rw [sq]; exact mul_le_mul_of_nonneg_left hcR hc.le)
  have h2 : 144 * (Fintype.card ι + 1) * e * R ^ 3 < c := by
    refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ h1) (zero_le_one.trans hR)
    ring
  have h3 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h4 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  constructor
  · refine lt_of_le_of_lt ?_ h2
    calc 24 * e * R ^ 2 ≤ 144 * e * R ^ 3 := by gcongr; norm_num
      _ ≤ 144 * (Fintype.card ι + 1) * e * R ^ 3 := by gcongr; linarith
  · refine lt_of_le_of_lt ?_ h2
    gcongr
    norm_num

end Tuned

end Cutting

end Canon.Braiding
