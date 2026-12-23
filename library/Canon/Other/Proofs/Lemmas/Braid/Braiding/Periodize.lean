import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith

/-!
# Periodic extension of a smooth function supported inside one period
-/

open scoped ContDiff
open Filter Topology Set

namespace Canon.Braiding

/-- The extension of period one of the restriction of `f` to `[a, a + 1)`. -/
noncomputable def periodize (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (a + Int.fract (t - a))

variable {a d : ℝ} {f : ℝ → ℝ}

theorem periodic_periodize (a : ℝ) (f : ℝ → ℝ) : Function.Periodic (periodize a f) 1 := fun t => by
  simp [periodize, add_sub_right_comm]

theorem periodize_eq {t : ℝ} {m : ℤ} (h : t - m ∈ Ico a (a + 1)) :
    periodize a f t = f (t - m) := by
  have : ⌊t - a⌋ = m := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [periodize, Int.fract, this]
  congr 1
  ring

theorem exists_mem_period (a t : ℝ) : ∃ m : ℤ, t - m ∈ Ico a (a + 1) :=
  ⟨⌊t - a⌋, by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩

theorem periodize_eventuallyEq (hd : 0 < d) (h₀ : ∀ x ≤ a + d, f x = 0)
    (h₁ : ∀ x, a + 1 - d ≤ x → f x = 0) {t : ℝ} {m : ℤ} (h : t - m ∈ Ico a (a + 1)) :
    periodize a f =ᶠ[𝓝 t] fun x => f (x - m) := by
  rcases h.1.eq_or_lt with he | hlt
  · have hm : Ioo (m + a - min d (1 / 2)) (m + a + min d (1 / 2)) ∈ 𝓝 t := by
      have := lt_min hd (by norm_num : (0 : ℝ) < 1 / 2)
      exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hm] with x hx
    have hd1 := min_le_left d (1 / 2)
    have hd2 := min_le_right d (1 / 2)
    rcases lt_or_ge (x - m) a with hx' | hx'
    · rw [periodize_eq (m := m - 1) ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩,
        h₁ _ (by push_cast; linarith [hx.1]), h₀ _ (by linarith)]
    · exact periodize_eq ⟨hx', by linarith [hx.2]⟩
  · filter_upwards [Ioo_mem_nhds (show (m : ℝ) + a < t by linarith)
      (show t < m + a + 1 by linarith [h.2])] with x hx
    exact periodize_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem contDiff_periodize (hd : 0 < d) (h₀ : ∀ x ≤ a + d, f x = 0)
    (h₁ : ∀ x, a + 1 - d ≤ x → f x = 0) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (periodize a f) :=
  contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨m, hm⟩ := exists_mem_period a t
    exact ((hf.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (periodize_eventuallyEq hd h₀ h₁ hm)

end Canon.Braiding
