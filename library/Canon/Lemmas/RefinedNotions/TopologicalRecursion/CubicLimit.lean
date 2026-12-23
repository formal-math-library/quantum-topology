/-
Limits and growth of cubic polynomials.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cubic polynomials with one large part

The first coefficient of the kernels of Borot and Eynard is a cubic polynomial in the integrals over
a short path, which are large, and the integrals over the cycles, which are not.

## Main results

* `RefinedNotions.TopologicalRecursion.tendsto_cubic`: only the large part matters.
* `RefinedNotions.TopologicalRecursion.exists_cubic_le`: the growth in the other variables.
-/

noncomputable section

open Filter
open scoped Topology Real

namespace RefinedNotions.TopologicalRecursion

variable {l : Filter ℝ} {A x y : ℝ → ℂ} {L : ℂ}

/-- A cube tends to zero only if its root does. -/
theorem tendsto_zero_of_pow_three {f : ℝ → ℂ} (h : Tendsto (fun s => f s ^ 3) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  have h1 := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp h
  rw [Real.zero_rpow (by norm_num)] at h1
  refine h1.congr fun s => ?_
  rw [Function.comp_apply, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- The cube of a sum, one of whose parts is small. -/
theorem tendsto_mul_add_pow_three (hx : Tendsto (fun s => A s * x s ^ 3) l (𝓝 L))
    (hy : Tendsto (fun s => A s * y s ^ 3) l (𝓝 0)) :
    Tendsto (fun s => A s * (x s + y s) ^ 3) l (𝓝 L) := by
  have h1 : Tendsto (fun s => A s * (x s ^ 2 * y s)) l (𝓝 0) := tendsto_zero_of_pow_three (by
    have h := (hx.pow 2).mul hy
    rw [mul_zero] at h
    exact h.congr fun s => by ring)
  have h2 : Tendsto (fun s => A s * (x s * y s ^ 2)) l (𝓝 0) := tendsto_zero_of_pow_three (by
    have h := hx.mul (hy.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h
    exact h.congr fun s => by ring)
  have h3 := ((hx.add (h1.const_mul 3)).add (h2.const_mul 3)).add hy
  simp only [mul_zero, add_zero] at h3
  exact h3.congr fun s => by ring

/-- A cubic polynomial, whose leading part alone does not become small. -/
theorem tendsto_cubic {α ι : Type*} [Fintype ι] (R : Finset α) {I : ℝ → ℂ} {x : α → ℝ → ℂ}
    {k L : α → ℂ} {L' : ℂ} (b : α → ι → ℂ) (m : ι → ℂ) (hA : Tendsto A l (𝓝 0))
    (hx : ∀ a ∈ R, Tendsto (fun s => A s * x a s ^ 3) l (𝓝 (L a)))
    (hI : Tendsto (fun s => A s * I s) l (𝓝 L')) (q : ι → ℂ) :
    Tendsto (fun s => A s * ((∑ a ∈ R, k a * (x a s + ∑ i, q i * b a i) ^ 3) / 6 +
      (I s + ∑ i, q i * m i))) l (𝓝 ((∑ a ∈ R, k a * L a) / 6 + L')) := by
  have h1 : Tendsto (fun s => ∑ a ∈ R, k a * (A s * (x a s + ∑ i, q i * b a i) ^ 3)) l
      (𝓝 (∑ a ∈ R, k a * L a)) := tendsto_finsetSum _ fun a ha =>
    (tendsto_mul_add_pow_three (y := fun _ => ∑ i, q i * b a i) (hx a ha) (by
      simpa using hA.mul_const ((∑ i, q i * b a i) ^ 3))).const_mul (k a)
  have h2 := (h1.div_const 6).add (hI.add (hA.mul_const (∑ i, q i * m i)))
  rw [zero_mul, add_zero] at h2
  refine h2.congr fun s => ?_
  have h3 : ∑ a ∈ R, k a * (A s * (x a s + ∑ i, q i * b a i) ^ 3) =
      A s * ∑ a ∈ R, k a * (x a s + ∑ i, q i * b a i) ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h3]
  ring

/-- It does not grow faster than an exponential function. -/
theorem exists_cubic_le {α ι : Type*} [Fintype ι] (R : Finset α) {I : ℝ → ℂ} {x : α → ℝ → ℂ}
    (k : α → ℂ) {L : α → ℂ} {L' : ℂ} (b : α → ι → ℂ) (m : ι → ℂ) (hA : Tendsto A l (𝓝 0))
    (hx : ∀ a ∈ R, Tendsto (fun s => A s * x a s ^ 3) l (𝓝 (L a)))
    (hI : Tendsto (fun s => A s * I s) l (𝓝 L')) :
    ∃ C : ℝ, ∀ᶠ s in l, ∀ q : ι → ℂ, ‖A s * ((∑ a ∈ R, k a * (x a s + ∑ i, q i * b a i) ^ 3) / 6 +
      (I s + ∑ i, q i * m i))‖ ≤ C * Real.exp (2 * π * ∑ i, ‖q i‖) := by
  have hsum : ∀ (q c : ι → ℂ), ‖∑ i, q i * c i‖ ≤ (∑ i, ‖c i‖) * ∑ i, ‖q i‖ := fun q c => by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖c i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
  refine ⟨(∑ a ∈ R, ‖k a‖ * (4 * ((‖L a‖ + 1) + 6 * (∑ i, ‖b a i‖) ^ 3))) / 6 +
    ((‖L'‖ + 1) + ∑ i, ‖m i‖), ?_⟩
  have h1 : ∀ᶠ s in l, ∀ a ∈ R, ‖A s * x a s ^ 3‖ ≤ ‖L a‖ + 1 :=
    (Finset.eventually_all R).2 fun a ha => (hx a ha).norm.eventually_le_const (lt_add_one _)
  have h2 : ∀ᶠ s in l, ‖A s‖ ≤ 1 := by
    have := hA.norm
    rw [norm_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [h1, h2, hI.norm.eventually_le_const (lt_add_one _)] with s h3 h4 h5 q
  set N := ∑ i, ‖q i‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hM : ∀ a, 0 ≤ ∑ i, ‖b a i‖ := fun a => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hNE : N ≤ 2 * π * N := by nlinarith [Real.two_le_pi]
  set E := Real.exp (2 * π * N)
  have hE1 : 1 ≤ E := Real.one_le_exp (hN0.trans hNE)
  have hE2 : N ≤ E := hNE.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hE3 : N ^ 3 ≤ 6 * E := by
    have h6 := Real.pow_div_factorial_le_exp _ (hN0.trans hNE) 3
    have h7 : N ^ 3 ≤ (2 * π * N) ^ 3 := pow_le_pow_left₀ hN0 hNE 3
    rw [div_le_iff₀ (by positivity)] at h6
    have h8 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h8] at h6
    linarith
  have h6 : ∀ a ∈ R, ‖A s * (k a * (x a s + ∑ i, q i * b a i) ^ 3)‖ ≤
      ‖k a‖ * (4 * ((‖L a‖ + 1) + 6 * (∑ i, ‖b a i‖) ^ 3)) * E := fun a ha => by
    have h7 : ‖x a s + ∑ i, q i * b a i‖ ^ 3 ≤
        4 * (‖x a s‖ ^ 3 + ((∑ i, ‖b a i‖) * N) ^ 3) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
        (add_le_add_right (hsum q (b a)) _)) 3).trans ?_
      have h8 := add_pow_le (norm_nonneg (x a s)) (mul_nonneg (hM a) hN0) 3
      norm_num at h8
      exact h8
    have h8 := h3 a ha
    rw [norm_mul, norm_pow] at h8
    have h9 : 0 ≤ (∑ i, ‖b a i‖) ^ 3 := pow_nonneg (hM a) 3
    have h10 : ‖A s‖ * ((∑ i, ‖b a i‖) * N) ^ 3 ≤ 6 * (∑ i, ‖b a i‖) ^ 3 * E := by
      refine (mul_le_of_le_one_left (by positivity) h4).trans ?_
      rw [mul_pow]
      nlinarith
    have h11 : ‖L a‖ + 1 ≤ (‖L a‖ + 1) * E := le_mul_of_one_le_right (by positivity) hE1
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖A s‖ * (‖k a‖ * ‖x a s + ∑ i, q i * b a i‖ ^ 3)
        ≤ ‖A s‖ * (‖k a‖ * (4 * (‖x a s‖ ^ 3 + ((∑ i, ‖b a i‖) * N) ^ 3))) := by gcongr
      _ = ‖k a‖ * (4 * (‖A s‖ * ‖x a s‖ ^ 3 + ‖A s‖ * ((∑ i, ‖b a i‖) * N) ^ 3)) := by ring
      _ ≤ ‖k a‖ * (4 * ((‖L a‖ + 1) * E + 6 * (∑ i, ‖b a i‖) ^ 3 * E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (h8.trans h11) h10)
          (by norm_num)) (norm_nonneg _)
      _ = _ := by ring
  have h7 : A s * ((∑ a ∈ R, k a * (x a s + ∑ i, q i * b a i) ^ 3) / 6 + (I s + ∑ i, q i * m i)) =
      (∑ a ∈ R, A s * (k a * (x a s + ∑ i, q i * b a i) ^ 3)) / 6 +
        (A s * I s + A s * ∑ i, q i * m i) := by
    rw [← Finset.mul_sum]
    ring
  rw [h7, add_mul, add_mul, div_mul_eq_mul_div, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num]
    gcongr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum h6)
  · exact h5.trans (le_mul_of_one_le_right (by positivity) hE1)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) h4).trans ((hsum q m).trans ?_)
    exact mul_le_mul_of_nonneg_left hE2 (Finset.sum_nonneg fun i _ => norm_nonneg _)

end RefinedNotions.TopologicalRecursion

end
