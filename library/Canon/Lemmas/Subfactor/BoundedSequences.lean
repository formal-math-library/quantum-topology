import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Bounded sequences acting on the square-summable ones

The multiplication of square-summable sequences by bounded ones, and the vector of the powers of one
half. Its multiples are dense, but the sequence of the powers of three quarters is none of them.

## Main results

* `Subfactor.BoundedSequences.mul`: the multiplication.
* `Subfactor.BoundedSequences.span_ne_top`: the multiples of the powers of one half are not all
  square-summable sequences.
-/

noncomputable section

open scoped ENNReal

namespace Subfactor.BoundedSequences

/-- The bounded sequences. -/
abbrev Bounded : Type := lp (fun _ : ℕ => ℂ) ∞

/-- The square-summable sequences. -/
abbrev Square : Type := lp (fun _ : ℕ => ℂ) 2

/-- A bounded sequence acts on the square-summable ones by multiplication. -/
def mul : Bounded →ₐ[ℂ] (Square →L[ℂ] Square) :=
  AlgHom.ofLinearMap
    (lp.holderL (p := ∞) (q := 2) 2 (fun _ => ContinuousLinearMap.mul ℂ ℂ) (K := 1)
      fun _ => by simp).toLinearMap
    (by ext v n; exact one_mul (v n)) (fun a b => by ext v n; exact mul_assoc (a n) (b n) (v n))

/-- The powers of a number between `0` and `1` are summable to every positive power. -/
theorem memℓp_pow {p : ℝ≥0∞} (hp : 0 < p.toReal) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Memℓp (fun n : ℕ => (r : ℂ) ^ n) p := by
  refine memℓp_gen ?_
  have h (n : ℕ) : ‖(r : ℂ) ^ n‖ ^ p.toReal = (r ^ p.toReal) ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h0, ← Real.rpow_natCast,
      ← Real.rpow_mul h0, ← Real.rpow_natCast, ← Real.rpow_mul h0, mul_comm]
  simp_rw [h]
  exact summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one h0 h1 hp)

/-- The sequence of the powers of one half. -/
def halves : Square := ⟨_, memℓp_pow (r := 1 / 2) (by simp) (by norm_num) (by norm_num)⟩

/-- The sum of the values, weighted by the powers of one quarter. -/
def weighted : Bounded →ₗ[ℂ] ℂ :=
  ((lp.dualPairing ∞ 1 (fun _ => ContinuousLinearMap.mul ℂ ℂ) (K := 1) fun _ => by simp).flip
    ⟨_, memℓp_pow (r := 1 / 4) (by simp) (by norm_num) (by norm_num)⟩).toLinearMap

/-- The products of the bounded sequences with the powers of one half are not all square-summable
sequences. -/
theorem span_ne_top : Submodule.span ℂ {v | ∃ _ : ℕ, ∃ a, v = mul a halves} ≠ ⊤ := by
  intro h
  have hv (v : Square) : ∃ a : Bounded, ∀ n, v n = a n * ((1 / 2 : ℝ) : ℂ) ^ n := by
    have hv := h ▸ Submodule.mem_top (x := v)
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨-, a, rfl⟩ := hx
      exact ⟨a, fun n => rfl⟩
    | zero => exact ⟨0, fun n => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun n => by simp [ha, hb, add_mul]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, fun n => by simp [ha, mul_assoc]⟩
  obtain ⟨a, ha⟩ := hv ⟨_, memℓp_pow (r := 3 / 4) (by simp) (by norm_num) (by norm_num)⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ (show (1 : ℝ) < 3 / 2 by norm_num)
  have h1 : ((3 / 4 : ℝ) : ℂ) ^ n = a n * ((1 / 2 : ℝ) : ℂ) ^ n := ha n
  rw [show ((3 / 4 : ℝ) : ℂ) = 3 / 2 * ((1 / 2 : ℝ) : ℂ) by norm_num, mul_pow] at h1
  have h2 := lp.norm_apply_le_norm (p := ∞) (by simp) a n
  rw [← mul_right_cancel₀ (by simp) h1, norm_pow,
    show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num] at h2
  exact hn.not_ge h2

end Subfactor.BoundedSequences
