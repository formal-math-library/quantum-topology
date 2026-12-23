/-
A change of the values of a function with critical values zero, one, two and three.
-/
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside

/-!
# Clocks

A self-indexing function on a three-manifold has the critical values zero, one, two and three. An
increasing function of the line makes it as steep as wanted near the saddles. The critical values
are then `-1`, one, two and four.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsClock κ ρ`: such a change of the values.
* `SeibergWitten.HeegaardPlug.exists_isClock`: it exists.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- An increasing function of the line, symmetric about `3 / 2`. It has slope one near zero and
slope `κ⁻¹` near one. -/
structure IsClock (κ : ℝ) (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  deriv_pos (s : ℝ) : 0 < deriv ρ s
  apply_sub (s : ℝ) : ρ (3 - s) = 3 - ρ s
  apply_of_le (s : ℝ) (hs : s ≤ 1 / 8) : ρ s = s - 1
  apply_of_mem (s : ℝ) (hs : s ∈ Icc (-(1 / 2)) (1 / 4)) : ρ (1 + κ * s) = 1 + s

namespace IsClock

variable {κ : ℝ} {ρ : ℝ → ℝ} (h : IsClock κ ρ)
include h

/-- A clock is increasing. -/
theorem strictMono : StrictMono ρ := strictMono_of_deriv_pos h.deriv_pos

/-- The least critical value. -/
theorem apply_zero : ρ 0 = -1 := by rw [h.apply_of_le 0 (by norm_num), zero_sub]

/-- The value at the lower saddles. -/
theorem apply_one : ρ 1 = 1 := by simpa using h.apply_of_mem 0 (by norm_num)

/-- The value at the upper saddles. -/
theorem apply_two : ρ 2 = 2 := by
  have := h.apply_sub 1
  rw [h.apply_one] at this
  norm_num at this
  exact this

/-- The greatest critical value. -/
theorem apply_three : ρ 3 = 4 := by
  have := h.apply_sub 0
  rw [h.apply_zero] at this
  norm_num at this
  exact this

/-- The value in the middle. -/
theorem apply_middle : ρ (3 / 2) = 3 / 2 := by
  have := h.apply_sub (3 / 2)
  norm_num at this
  linarith

end IsClock

/-- There are clocks with any slope from one on. -/
theorem exists_isClock {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) : ∃ ρ, IsClock κ ρ := by
  have hd : ∀ a x : ℝ, deriv (fun s : ℝ => s + a) x = 1 := fun a x => by simp
  have hl : ∀ x : ℝ, deriv (fun s : ℝ => 1 + (s - 1) / κ) x = κ⁻¹ := fun x => by
    simp [div_eq_mul_inv]
  obtain ⟨f, hf, hf', hfl, hfr⟩ := Canon.exists_increasing_join (a := 1 / 8) (b := 1 - κ / 2)
    (by linarith) (f := fun s => s + -1) (g := fun s => 1 + (s - 1) / κ) (by fun_prop)
    (by fun_prop) (fun x => by rw [hd]; norm_num) (fun x => by rw [hl]; positivity) (by
      rw [show 1 - κ / 2 - 1 = -(1 / 2) * κ by ring, mul_div_cancel_right₀ _ h0.ne']
      norm_num)
  have hf1 : f (1 + κ / 4) = 5 / 4 := by
    rw [hfr _ (by linarith)]
    field_simp
    ring
  obtain ⟨F, hF, hF', hFl, hFr⟩ := Canon.exists_increasing_join (a := 1 + κ / 4) (b := 11 / 8)
    (by linarith) (g := fun s => s + 0) hf (by fun_prop) hf' (fun x => by rw [hd]; norm_num)
    (by rw [hf1]; norm_num)
  have hFr' : ∀ x, 11 / 8 ≤ x → F x = x := fun x hx => by rw [hFr x hx, add_zero]
  have hm : StrictMono F := strictMono_of_deriv_pos hF'
  have hlo : ∀ s ≤ 13 / 8, F (3 - F (3 - s)) = F s := fun s hs => by
    rw [hFr' (3 - s) (by linarith), sub_sub_cancel]
  have hhi : ∀ s, 11 / 8 ≤ s → F (3 - F (3 - s)) = 3 - F (3 - s) := fun s hs => by
    refine hFr' _ ?_
    have := hm.monotone (show 3 - s ≤ 13 / 8 by linarith)
    rw [hFr' (13 / 8) (by norm_num)] at this
    linarith
  refine ⟨fun s => F (3 - F (3 - s)), by fun_prop, fun s => ?_, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · have h1 : HasDerivAt (fun s => F (3 - s)) (deriv F (3 - s) * -1) s :=
      ((hF.differentiable (by simp) _).hasDerivAt).comp s ((hasDerivAt_id s).const_sub 3)
    have h2 := ((hF.differentiable (by simp) (3 - F (3 - s))).hasDerivAt).comp s
      (h1.const_sub 3)
    refine h2.deriv.symm ▸ mul_pos (hF' _) ?_
    simpa using hF' (3 - s)
  · rcases le_total s (3 / 2) with hs | hs
    · rw [hhi (3 - s) (by linarith), hlo s (by linarith), sub_sub_cancel]
    · rw [hlo (3 - s) (by linarith), hhi s (by linarith), sub_sub_cancel]
  · rw [hlo s (by linarith), hFl s (by linarith), hfl s hs]
    ring
  · have h2 := mul_le_mul_of_nonneg_left hs.1 h0.le
    have h3 := mul_le_mul_of_nonneg_left hs.2 h0.le
    rw [hlo _ (by linarith), hFl _ (by linarith), hfr _ (by linarith)]
    field_simp
    ring

end SeibergWitten.HeegaardPlug
